use super::*;
use sema::artifact_store::StoreManifest;

fn manifests(root: &Path) -> Vec<(PathBuf, StoreManifest)> {
    let mut records = Vec::new();
    for directory in fs::read_dir(root).unwrap().flatten() {
        for file in fs::read_dir(directory.path()).unwrap().flatten() {
            let path = file.path();
            if path.extension().is_some_and(|ext| ext == "manifest") {
                let bytes = fs::read(&path).unwrap();
                records.push((
                    path,
                    sema::artifact_store::deserialize(&bytes[40..]).unwrap(),
                ));
            }
        }
    }
    records
}

fn copy_tree(source: &Path, destination: &Path) {
    fs::create_dir_all(destination).unwrap();
    for entry in fs::read_dir(source).unwrap().flatten() {
        let dest = destination.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy_tree(&entry.path(), &dest);
        } else {
            fs::copy(entry.path(), dest).unwrap();
        }
    }
}

#[test]
fn interrupted_focus_publishes_generic_dependencies_for_a_second_process() {
    use std::os::unix::fs::OpenOptionsExt;

    let fixture = FixtureDirectory::new();
    fixture.write("A/ref.toml", "[package]\nname='A'\n");
    fixture.write(
        "A/src/root.ref",
        r"\module Types; \module Outer; \module Sibling; \module Unchecked;",
    );
    fixture.write(
        "A/src/Types.ref",
        r"\inductive Two: \Set := | a: Two | b: Two;",
    );
    let outer = r"\import \root.Types[] \as T;
        \module Family(x: T.Two) {
            \definition a: T.Two := T.Two::a;
            \definition captured: T.Two := x;
            \module Inner(y: T.Two);
        }";
    fixture.write(
        "A/src/Outer/Family/Inner.ref",
        r"\definition chosen: T.Two := captured;",
    );
    fixture.write("A/src/Outer.ref", outer);
    fixture.write(
        "A/src/Sibling.ref",
        r"\definition id[P: \Prop][p: P]: P := p;",
    );
    fixture.write(
        "A/src/Unchecked.ref",
        r"\definition invalid: \Prop := \Set;",
    );
    for (package, alias, actual) in [("B", "First", "a"), ("D", "Second", "b")] {
        fixture.write(
            &format!("{package}/ref.toml"),
            &format!("[package]\nname='{package}'\n[dependencies]\nA={{path='../A'}}\n"),
        );
        fixture.write(
            &format!("{package}/src/root.ref"),
            r"\module Prelude; \module Proof;",
        );
        fixture.write(
            &format!("{package}/src/Prelude.ref"),
            r"\import A.Sibling[] \as S; \definition pass[P: \Prop][p: P]: P := S.id P p;",
        );
        fixture.write(
            &format!("{package}/src/Proof.ref"),
            &format!(
                r"\import A.Types[] \as T;
            \import A.Outer[].Family[x := T.Two::{actual}].Inner[y := T.Two::a] \as {alias};
            \import \root.Prelude[] \as P;
            \definition law: {alias}.chosen = T.Two::{actual} := \refl(T.Two::{actual});
            \infer law;"
            ),
        );
    }

    let run = |package: &str, cache: &str| {
        fixture.check_with_report(
            &fixture.0.join(package),
            &[
                "--module",
                &format!("{package}.Proof"),
                "--module-only",
                "--diagnostics",
                "compact",
                "--cache-dir",
                fixture.0.join(cache).to_str().unwrap(),
            ],
        )
    };
    let (cold, cold_report) = run("B", "reference");
    assert!(cold.status.success(), "{}", output_details(&cold));
    let store = Path::new("typed-units-v2/artifacts");
    let reference = fixture.0.join("reference").join(store);
    let records = manifests(&reference);
    let relative = records
        .iter()
        .find(|(_, record)| record.coverage.iter().any(|p| p == &["B", "Prelude"]))
        .expect("consumer dependency projection has a lookup")
        .0
        .strip_prefix(&reference)
        .unwrap();
    let barrier = fixture.0.join("resume").join(store).join(relative);
    fs::create_dir_all(barrier.parent().unwrap()).unwrap();
    assert!(
        Command::new("mkfifo")
            .arg(&barrier)
            .status()
            .unwrap()
            .success()
    );
    let mut parent = Command::new(env!("CARGO_BIN_EXE_cli"))
        .arg(fixture.0.join("B"))
        .args([
            "--module",
            "B.Proof",
            "--module-only",
            "--no-progress",
            "--cache-dir",
        ])
        .arg(fixture.0.join("resume"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let start = Instant::now();
    let writer = loop {
        match fs::OpenOptions::new()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(&barrier)
        {
            Ok(file) => break file,
            Err(e)
                if e.raw_os_error() == Some(libc::ENXIO)
                    && start.elapsed() < PROCESS_TIMEOUT
                    && parent.try_wait().unwrap().is_none() =>
            {
                thread::sleep(Duration::from_millis(5))
            }
            Err(e) => {
                let _ = unsafe { libc::kill(parent.id() as i32, libc::SIGINT) };
                let _ = parent.wait();
                panic!("worker did not reach consumer lookup: {e}");
            }
        }
    };
    assert_eq!(unsafe { libc::kill(parent.id() as i32, libc::SIGINT) }, 0);
    assert!(!parent.wait().unwrap().success());
    drop(writer);
    fs::remove_file(barrier).unwrap();

    let saved = manifests(&fixture.0.join("resume").join(store));
    assert!(
        saved
            .iter()
            .all(|(_, r)| r.coverage.iter().all(|p| p[0] == "A"))
    );
    assert!(saved.iter().any(|(_, r)| {
        r.coverage
            .iter()
            .any(|p| p == &["A", "Outer", "Family", "Inner"])
    }));

    let (warm, report) = run("B", "resume");
    assert!(warm.status.success(), "{}", output_details(&warm));
    assert_eq!(warm.stdout, cold.stdout);
    assert_eq!(report["verified_modules"], cold_report["verified_modules"]);
    let assert_generic_import = |r: &serde_json::Value| {
        assert!(r["checking"]["scope_hits"].as_u64().unwrap() >= 2, "{r}");
        assert!(r["storage"]["environment_read_bytes"].as_u64().unwrap() > 0);
        assert_eq!(r["checking"]["scope_fallbacks"], 0);
        assert_eq!(r["checking"]["package_hits"], 0);
        assert_eq!(r["checking"]["package_writes"], 0);
        assert!(
            r["checked_modules"]
                .as_array()
                .unwrap()
                .iter()
                .all(|p| p[0] != "A"),
            "{r}"
        );
    };
    assert_generic_import(&report);
    let (second, second_report) = run("D", "resume");
    let (second_cold, fresh_report) = run("D", "second-cold");
    assert!(second.status.success(), "{}", output_details(&second));
    assert_eq!(second.stdout, second_cold.stdout);
    assert_eq!(
        second_report["verified_modules"],
        fresh_report["verified_modules"]
    );
    assert_generic_import(&second_report);

    let orphan = fixture.0.join("orphan/typed-units-v2");
    let original = fixture.0.join("reference/typed-units-v2");
    copy_tree(&original.join("objects"), &orphan.join("objects"));
    for (path, _) in &records {
        let pending = orphan
            .join(path.strip_prefix(&original).unwrap())
            .with_extension("tmp");
        fs::create_dir_all(pending.parent().unwrap()).unwrap();
        fs::copy(path, pending).unwrap();
    }
    let (repaired, orphan_report) = run("B", "orphan");
    assert_eq!(repaired.stdout, cold.stdout);
    assert_eq!(orphan_report["checking"]["scope_hits"], 0);
    assert_eq!(
        orphan_report["checked_modules"],
        cold_report["checked_modules"]
    );
    assert_eq!(
        orphan_report["checking"]["checked_steps"],
        cold_report["checking"]["checked_steps"]
    );

    fixture.write("A/src/Outer.ref", &outer.replace(":= x;", ":= a;"));
    let (rejected, changed) = run("D", "resume");
    let (expected, changed_cold) = run("D", "invalid-cold");
    assert!(!rejected.status.success());
    assert_eq!(rejected.status.code(), expected.status.code());
    assert_eq!(rejected.stderr, expected.stderr);
    assert_eq!(
        changed["verified_modules"],
        changed_cold["verified_modules"]
    );
    assert!(
        changed["checked_modules"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(["A", "Outer", "Family", "Inner"]))
    );
    assert!(
        !changed["checked_modules"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(["A", "Sibling"]))
    );
    let (package, report) = fixture.check_with_report(
        &fixture.0.join("A"),
        &["--cache-dir", fixture.0.join("resume").to_str().unwrap()],
    );
    assert!(!package.status.success());
    assert_eq!(report["checking"]["package_writes"], 0);
}
