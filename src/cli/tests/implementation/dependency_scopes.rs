use super::*;
use sema::artifact_store::{StoreManifest, UnitRole};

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
fn interrupted_provider_build_recovers_modules_before_certifying_consumers() {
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
    let outer = r"\import { @Types[] \as T };
        \module Family(x: @T.Two) {
            \definition a: @T.Two := @T.Two::a;
            \definition captured: @T.Two := x;
            \module Inner(y: @T.Two);
        }";
    fixture.write(
        "A/src/Outer/Family/Inner.ref",
        r"\definition chosen: @T.Two := captured;",
    );
    fixture.write("A/src/Outer.ref", outer);
    fixture.write(
        "A/src/Sibling.ref",
        r"\definition id[P: \Prop][p: P]: P := p;",
    );
    let valid = r"\definition id[P: \Prop][p: P]: P := p;";
    let invalid = r"\definition invalid: \Prop := \Set;";
    fixture.write("A/src/Unchecked.ref", valid);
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
            r"\import { A.Sibling[] \as S }; \definition pass[P: \Prop][p: P]: P := @S.id P p;",
        );
        fixture.write(
            &format!("{package}/src/Proof.ref"),
            &format!(
                r"\import {{ A.Types[] \as T, A.Outer[].Family[x := @T.Two::{actual}].Inner[y := @T.Two::a] \as {alias}, @Prelude[] \as P }};
            \definition law: @{alias}.chosen = @T.Two::{actual} := \refl(@T.Two::{actual});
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
    let store = Path::new("typed-units-v5/artifacts");
    let reference = fixture.0.join("reference").join(store);
    let records = manifests(&reference);
    let relative = records
        .iter()
        .find(|(_, record)| {
            record.role == UnitRole::CheckedScope
                && record.coverage.iter().any(|p| p == &["A", "Unchecked"])
        })
        .expect("the final provider scope has a lookup")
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
                panic!("worker did not reach provider scope lookup: {e}");
            }
        }
    };
    assert_eq!(unsafe { libc::kill(parent.id() as i32, libc::SIGINT) }, 0);
    assert!(!parent.wait().unwrap().success());
    drop(writer);
    fs::remove_file(barrier).unwrap();

    let saved = manifests(&fixture.0.join("resume").join(store));
    assert!(
        saved.iter().all(
            |(_, r)| r.role == UnitRole::CheckedScope && r.coverage.iter().all(|p| p[0] == "A")
        )
    );
    assert!(
        saved
            .iter()
            .any(|(_, r)| r.coverage.iter().any(|p| p == &["A", "Sibling"]))
    );
    let assert_blocked = |cache: &str| {
        let (rejected, report) = run("B", cache);
        assert!(!rejected.status.success(), "{}", output_details(&rejected));
        assert!(
            report["checked_modules"]
                .as_array()
                .unwrap()
                .iter()
                .all(|p| p[0] != "B")
        );
        assert_eq!(report["checking"]["package_writes"], 0);
        assert_eq!(report["checking"]["package_hits"], 0);
        rejected.stderr
    };
    fixture.write("A/src/Unchecked.ref", invalid);
    let failure = assert_blocked("broken-cold");
    assert_eq!(assert_blocked("resume"), failure);
    assert_eq!(assert_blocked("reference"), failure);
    fixture.write("A/src/Unchecked.ref", r"\definition syntax_error := ;");
    assert_eq!(assert_blocked("reference"), assert_blocked("syntax-cold"));
    fixture.write("A/src/Unchecked.ref", valid);

    let (warm, report) = run("B", "resume");
    assert!(warm.status.success(), "{}", output_details(&warm));
    assert_eq!(warm.stdout, cold.stdout);
    assert_eq!(report["verified_modules"], cold_report["verified_modules"]);
    assert_eq!(report["checking"]["package_writes"], 1);
    assert!(report["checking"]["scope_hits"].as_u64().unwrap() > 0);
    assert!(
        !report["checked_modules"]
            .as_array()
            .unwrap()
            .contains(&serde_json::json!(["A", "Sibling"]))
    );
    let certificates: Vec<_> = manifests(&fixture.0.join("resume").join(store))
        .into_iter()
        .filter(|(_, r)| r.role == UnitRole::Package)
        .collect();
    assert_eq!(certificates.len(), 1);
    assert!(
        certificates[0]
            .1
            .coverage
            .contains(&vec!["A".into(), "Unchecked".into()])
    );
    let (second, second_report) = run("D", "resume");
    let (second_cold, fresh_report) = run("D", "second-cold");
    assert!(second.status.success(), "{}", output_details(&second));
    assert_eq!(second.stdout, second_cold.stdout);
    assert_eq!(
        second_report["verified_modules"],
        fresh_report["verified_modules"]
    );
    assert_eq!(second_report["checking"]["package_hits"], 1);
    assert_eq!(second_report["checking"]["package_writes"], 0);
    assert!(
        second_report["checked_modules"]
            .as_array()
            .unwrap()
            .iter()
            .all(|p| p[0] != "A")
    );

    let orphan = fixture.0.join("orphan/typed-units-v5");
    let original = fixture.0.join("reference/typed-units-v5");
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
    assert!(package.status.success(), "{}", output_details(&package));
    assert_eq!(report["checking"]["package_hits"], 1);
}

#[test]
fn edits_to_an_external_childs_declaration_scope_match_focused_and_whole_checks() {
    let fixture = FixtureDirectory::new();
    fixture.write("values/ref.toml", "[package]\nname='values'");
    fixture.write(
        "values/src/root.ref",
        r"\module Types { \inductive Two: \Set := | a: Two | b: Two; }
        \module Fixed(A: \Set, x: A) { \definition chosen: A := x; }",
    );
    fixture.write(
        "app/ref.toml",
        "[package]\nname='app'\n[dependencies]\nvalues={path='../values'}",
    );
    fixture.write("app/src/root.ref", r"\module Parent;");
    let parent = r"\import { values.Types[] \as T, values.Fixed[A := @T.Two, x := @T.Two::a] \as F };
        \definition captured: @T.Two := @F.chosen;
        \macro selected() := captured;
        \module Proof;";
    fixture.write("app/src/Parent.ref", parent);
    fixture.write(
        "app/src/Parent/Proof.ref",
        r"\definition law: selected!{} = @T.Two::a := \refl(@T.Two::a); \infer law;",
    );
    let run = |focused: bool, cache: &str| {
        let mut args = vec!["--diagnostics", "compact", "--cache-dir", cache];
        if focused {
            args.extend(["--module", "app.Parent.Proof", "--module-only"]);
        }
        fixture.check_with_report(&fixture.0.join("app"), &args)
    };
    let (focused, _) = run(true, "focus-cache");
    let (whole, _) = run(false, "whole-cache");
    assert!(focused.status.success(), "{}", output_details(&focused));
    assert!(whole.status.success(), "{}", output_details(&whole));
    assert_eq!(focused.stdout, whole.stdout);
    for (case, edit) in [
        (
            "argument",
            parent.replace("x := @T.Two::a", "x := @T.Two::b"),
        ),
        ("binding", parent.replace(":= @F.chosen;", ":= @T.Two::b;")),
        ("macro", parent.replace(":= captured;", ":= @T.Two::b;")),
    ] {
        fixture.write("app/src/Parent.ref", &edit);
        let (warm, report) = run(true, "focus-cache");
        let (cold, reference) = run(true, &format!("fresh-{case}"));
        let (build, _) = run(false, "whole-cache");
        assert!(!cold.status.success(), "{case}: {}", output_details(&cold));
        assert_eq!(warm.status.code(), cold.status.code(), "{case}");
        assert_eq!(build.status.code(), cold.status.code(), "{case}");
        assert_eq!(warm.stderr, cold.stderr, "{case}");
        let build_error = std::str::from_utf8(&build.stderr).unwrap();
        let focused_error = std::str::from_utf8(&cold.stderr).unwrap();
        assert_eq!(
            build_error
                .strip_suffix("Checking failed: project (exit status: 1)\n")
                .unwrap(),
            focused_error
                .strip_suffix("Checking failed: app.Parent.Proof (exit status: 1)\n")
                .unwrap(),
            "{case}"
        );
        assert_eq!(
            report["verified_modules"], reference["verified_modules"],
            "{case}"
        );
        assert_eq!(report["checking"]["package_writes"], 0);
        assert!(
            report["checking"]["package_hits"].as_u64().unwrap() > 0,
            "{case}: {report}"
        );
        assert!(
            report["checked_modules"]
                .as_array()
                .unwrap()
                .iter()
                .all(|p| p[0] != "values"),
            "{case}: {report}"
        );
    }
}

#[test]
fn restored_dependency_projection_rebinds_unchecked_child_imports() {
    let fixture = FixtureDirectory::new();
    fixture.write("app/ref.toml", "[package]\nname='app'");
    fixture.write(
        "app/src/root.ref",
        r"\module Values { \inductive Two: \Set := | a: Two | b: Two; }
        \module Families {
            \import { @Values[] \as T };
            \module Fixed(x: @T.Two) { \module Inner { \definition chosen: @T.Two := x; } }
        }
        \module Proof;",
    );
    let proof = r"\import { @Values[] \as T,
        @Families[].Fixed[x := @T.Two::a] \as F,
        @Families[].Fixed[x := @T.Two::b] \as G,
        @F.Inner[] \as X };
        \definition law: @X.chosen = @T.Two::a := \refl(@T.Two::a); \infer law;";
    let run = |cache: &str| {
        fixture.check_with_report(
            &fixture.0.join("app"),
            &[
                "--module",
                "app.Proof",
                "--module-only",
                "--diagnostics",
                "compact",
                "--cache-dir",
                cache,
            ],
        )
    };
    fixture.write("app/src/Proof.ref", proof);
    let (seed, _) = run("warm");
    assert!(seed.status.success(), "{}", output_details(&seed));
    fixture.write("app/src/Proof.ref", &proof.replace("@F.Inner", "@G.Inner"));
    let (warm, reused) = run("warm");
    let (cold, fresh) = run("cold");
    assert!(!cold.status.success(), "{}", output_details(&cold));
    assert_eq!(warm.status.code(), cold.status.code());
    assert_eq!(warm.stderr, cold.stderr);
    assert!(
        std::str::from_utf8(&cold.stderr)
            .unwrap()
            .contains("types are not convertible")
    );
    assert_eq!(reused["verified_modules"], fresh["verified_modules"]);
    assert!(reused["storage"]["environment_imports"].as_u64().unwrap() > 0);
}

#[test]
fn prerequisite_queries_and_failure_diagnostics_follow_the_requested_scope() {
    let fixture = FixtureDirectory::new();
    fixture.write("A/ref.toml", "[package]\nname='A'");
    fixture.write(
        "B/ref.toml",
        "[package]\nname='B'\n[dependencies]\nA={path='../A'}",
    );
    fixture.write(
        "A/src/root.ref",
        r"\module Before {} \module Zed; \module Middle; \module Alpha;",
    );
    fixture.write("A/src/Zed.ref", r"\infer \Set;");
    fixture.write(
        "A/src/Middle.ref",
        r"\definition id[P: \Prop][p: P]: P := p; \infer id;",
    );
    fixture.write("A/src/Alpha.ref", r"\infer \Set;");
    fixture.write(
        "B/src/root.ref",
        r"\module Proof { \import { A.Middle[] \as M }; \infer @M.id; }",
    );
    let run = |uncached| {
        let mut args = vec![
            "--module",
            "B.Proof",
            "--module-only",
            "--checkpoint-seconds",
            "0",
            "--diagnostics",
            "compact",
        ];
        if uncached {
            args.push("--no-cache");
        }
        fixture.check_with_report(&fixture.0.join("B"), &args)
    };
    let (cold, accepted) = run(false);
    assert!(cold.status.success(), "{}", output_details(&cold));
    assert_eq!(accepted["verified_modules"].as_array().unwrap().len(), 7);
    assert_eq!(
        String::from_utf8(cold.stdout.clone())
            .unwrap()
            .lines()
            .count(),
        2
    );
    for uncached in [false, true] {
        let (out, report) = run(uncached);
        assert!(out.status.success(), "{}", output_details(&out));
        assert_eq!(out.stdout, cold.stdout);
        assert_eq!(report["verified_modules"], accepted["verified_modules"]);
    }
    let blocked = fixture.write("unavailable-cache", "regular file");
    for args in [vec![], vec!["--no-cache"]] {
        let mut options = vec![
            "--module",
            "B.Proof",
            "--module-only",
            "--cache-dir",
            blocked.to_str().unwrap(),
        ];
        options.extend(&args);
        let (out, report) = fixture.check_with_report(&fixture.0.join("B"), &options);
        assert!(out.status.success(), "{}", output_details(&out));
        assert_eq!(out.stdout, cold.stdout);
        assert_eq!(report["verified_modules"], accepted["verified_modules"]);
        assert_eq!(report["checking"]["package_writes"], 0);
        assert_eq!(
            report["storage"]["save_failures"].as_u64().unwrap() > 0,
            args.is_empty()
        );
    }
    fixture.write("A/src/Zed.ref", r"\definition zed: \Prop := \Prop;");
    fixture.write("A/src/Alpha.ref", r"\definition alpha: \Set := \Set(1);");
    let (rejected, first) = run(false);
    assert_eq!(rejected.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("Zed.ref"));
    assert_eq!(first["checking"]["package_writes"], 0);
    for uncached in [false, true] {
        let (out, report) = run(uncached);
        assert_eq!(out.status.code(), Some(1));
        assert_eq!(out.stderr, rejected.stderr);
        assert_eq!(report["verified_modules"], first["verified_modules"]);
        assert_eq!(report["checking"]["checkpoint_hits"], u64::from(!uncached));
        assert_eq!(report["checking"]["package_writes"], 0);
    }
}

#[test]
fn dependent_guards_keep_the_provider_instance_across_layouts_and_caches() {
    let fixture = FixtureDirectory::new();
    fixture.write("base/ref.toml", "[package]\nname='base'\n");
    fixture.write("app/ref.toml", "[package]\nname='app'\n[dependencies]\nbase={path='../base'}\n");
    fixture.write(
        "base/src/root.ref",
        r"\module Types; \module Provider(R: \Set, ring: R);",
    );
    fixture.write(
        "base/src/Types.ref",
        r"\inductive Space[R: \Set, ring: R, X: \Set]: \Set := | tag: X -> Space;
        \structure Bundle[R: \Set, ring: R] := { Carrier: \Set, space: Space[R, ring, Carrier] };
        \structure Family[R: \Set, ring: R, I: \Set] := {
          Carrier: I -> \Set, space: \forall (x: I) -> Space[R, ring, Carrier x]
        };",
    );
    let provider = r"\import { @Types[] \as T };
        \definition bundle[A: @T.Bundle[R, ring]]: @T.Bundle[R, ring] :=
          @T.Bundle[R, ring] { Carrier := A.Carrier, space := A.space };
        \definition carrier[A: @T.Bundle[R, ring]]: \Set := A.Carrier;
        \definition keep[A: @T.Bundle[R, ring]][x: carrier A]: carrier A := x;";
    let terms = r"\definition law[A: @T.Bundle[R, ring]][x: carrier (bundle A)]:
        keep (bundle A) x = x := \refl(x);";
    fixture.write(
        "base/src/Provider.ref",
        &format!("{provider}\n\\module Terms;"),
    );
    fixture.write("base/src/Provider/Terms.ref", terms);
    fixture.write(
        "app/src/root.ref",
        r"\import { base.Types[] \as T };
        \module Consumer(R: \Set, ring, other: R, I: \Set, family: @T.Family[R, ring, I]);
        \module Unchecked;",
    );
    let consumer = |ring: &str, argument_index: &str| {
        format!(
            r"\import {{
                base.Provider[R := R, ring := {ring}] \as Parent,
                @Parent.Terms[] \as Terms,
              }};
              \definition bundle[x: I]: @T.Bundle[R, ring] :=
                @T.Bundle[R, ring] {{ Carrier := family.Carrier x, space := family.space x }};
              \definition useLaw[x, y: I][a: family.Carrier x]: a = a :=
                @Terms.law (bundle {argument_index}) a;
              \infer useLaw;"
        )
    };
    let proof = "app/src/Consumer.ref";
    let sibling = "app/src/Unchecked.ref";
    let valid = r"\definition id[P: \Prop][p: P]: P := p;";
    let invalid = r"\definition invalid: \Prop := \Set;";
    fixture.write(proof, &consumer("ring", "x"));
    fixture.write(sibling, valid);
    let run = |package: &str, cache: &str, scoped: bool| {
        let mut args = vec!["--cache-dir", cache, "--diagnostics", "compact"];
        if scoped {
            args.extend(["--module", "app.Consumer", "--module-only"]);
        }
        fixture.check_with_report(&fixture.0.join(package), &args)
    };
    let (cold, cold_report) = run("app", "cold", true);
    assert!(cold.status.success(), "{}", output_details(&cold));
    let (provider_seed, _) = run("base", "provider-seed", false);
    assert!(provider_seed.status.success(), "{}", output_details(&provider_seed));
    fixture.write(sibling, invalid);
    let (warm, warm_report) = run("app", "provider-seed", true);
    assert!(warm.status.success(), "{}", output_details(&warm));
    assert_eq!(warm.stdout, cold.stdout);
    assert_eq!(warm_report["verified_modules"], cold_report["verified_modules"]);
    assert_eq!(warm_report["checking"]["package_hits"], 1);
    assert_eq!(
        warm_report["checked_modules"],
        serde_json::json!([["app"], ["app", "Consumer"]])
    );
    assert!(!run("app", "provider-seed", false).0.status.success());
    for (case, ring, index) in [("ring", "other", "x"), ("index", "ring", "y")] {
        fixture.write(proof, &consumer(ring, index));
        let (warm, warm_report) = run("app", "provider-seed", true);
        let (cold, cold_report) = run("app", &format!("cold-{case}"), true);
        assert!(!warm.status.success() && !cold.status.success());
        assert_eq!(warm.stderr, cold.stderr);
        assert_eq!(warm_report["verified_modules"], cold_report["verified_modules"]);
    }
    fixture.write(proof, &consumer("ring", "x"));
    fixture.write(sibling, valid);
    fixture.write(
        "base/src/Provider.ref",
        &format!("{provider}\n\\module Terms {{ {terms} }}"),
    );
    let (inline, inline_report) = run("app", "inline", true);
    assert!(inline.status.success(), "{}", output_details(&inline));
    assert_eq!(inline.stdout, cold.stdout);
    assert_eq!(inline_report["verified_modules"], cold_report["verified_modules"]);
}
