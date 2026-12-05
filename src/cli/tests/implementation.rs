//! Tests of supervisor batching, snapshots and child process cleanup.
use std::{
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Output},
    thread,
    time::{Duration, Instant},
};

const PROCESS_TIMEOUT: Duration = Duration::from_secs(20);

fn run_ref_file(workspace: &Path, path: &Path) -> Result<Output, String> {
    run_ref_file_with_args(workspace, path, &[])
}

fn run_ref_file_with_args(workspace: &Path, path: &Path, args: &[&str]) -> Result<Output, String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_cli"))
        .arg(path)
        .args(args)
        .env_remove("RUST_LOG")
        .env_remove("REF_TYPE_COMPACT_DIAGNOSTICS")
        .current_dir(workspace)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .map_err(|error| format!("failed to run {}: {error}", path.display()))?;
    // Drain both pipes while the child runs: waiting first can deadlock on a full pipe.
    let mut stdout = child.stdout.take().expect("stdout is piped");
    let mut stderr = child.stderr.take().expect("stderr is piped");
    let stdout_reader = thread::spawn(move || {
        let mut bytes = Vec::new();
        stdout.read_to_end(&mut bytes).map(|_| bytes)
    });
    let stderr_reader = thread::spawn(move || {
        let mut bytes = Vec::new();
        stderr.read_to_end(&mut bytes).map(|_| bytes)
    });
    let started = Instant::now();
    loop {
        if let Some(status) = child
            .try_wait()
            .map_err(|error| format!("failed to wait for {}: {error}", path.display()))?
        {
            let stdout = stdout_reader
                .join()
                .map_err(|_| "stdout reader panicked")?
                .map_err(|error| error.to_string())?;
            let stderr = stderr_reader
                .join()
                .map_err(|_| "stderr reader panicked")?
                .map_err(|error| error.to_string())?;
            return Ok(Output {
                status,
                stdout,
                stderr,
            });
        }
        if started.elapsed() >= PROCESS_TIMEOUT {
            let _ = child.kill();
            let _ = child.wait();
            let _ = stdout_reader.join();
            let _ = stderr_reader.join();
            return Err(format!(
                "{} did not finish within {} seconds",
                path.display(),
                PROCESS_TIMEOUT.as_secs()
            ));
        }
        thread::sleep(Duration::from_millis(10));
    }
}

fn output_details(output: &Output) -> String {
    format!(
        "status: {}\nstdout:\n{}\nstderr:\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

struct FixtureDirectory(PathBuf);

impl FixtureDirectory {
    fn new() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let path = std::env::temp_dir().join(format!(
                "ref-type-test-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("cannot create fixture directory: {error}"),
            }
        }
    }

    fn write(&self, name: &str, source: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, source).unwrap();
        path
    }

    #[cfg(target_os = "linux")]
    fn check_with_report(&self, entry: &Path, args: &[&str]) -> (Output, serde_json::Value) {
        let report = self.0.join("report.json");
        if report.exists() {
            fs::remove_file(&report).unwrap();
        }
        let mut parameters = vec!["--no-progress", "--report-json", report.to_str().unwrap()];
        parameters.extend_from_slice(args);
        let output = run_ref_file_with_args(&self.0, entry, &parameters).unwrap();
        let report = fs::read(&report).unwrap_or_else(|error| {
            panic!(
                "cannot read checker report: {error}\n{}",
                output_details(&output)
            )
        });
        (output, serde_json::from_slice(&report).unwrap())
    }
}

impl Drop for FixtureDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn progress_lines(output: &Output) -> Vec<String> {
    String::from_utf8_lossy(&output.stderr)
        .lines()
        .filter(|line| line.starts_with("check ") || line.starts_with("skip "))
        .map(str::to_owned)
        .collect()
}

#[test]
fn standalone_timings_follow_module_completion_order() {
    let fixture = FixtureDirectory::new();
    let root = fixture.write(
        "root.ref",
        r"\module Provider { \definition id[T: \Prop][t: T]: T := t; }
        \module Consumer {
            \import { @Provider[] \as P };
            \definition id[T: \Prop][t: T]: T := @P.id T t;
        }",
    );
    let output = run_ref_file_with_args(&fixture.0, &root, &["--no-cache"]).unwrap();
    assert!(output.status.success(), "{}", output_details(&output));
    let lines = progress_lines(&output);
    let actions: Vec<_> = lines
        .iter()
        .map(|line| line.split_once(" (").unwrap().0)
        .collect();
    assert_eq!(actions, ["check Provider", "check Consumer"]);
}

#[test]
fn source_inspection_leaves_existing_semantic_cache_untouched() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = \"inspection\"\n");
    fixture.write(
        "src/root.ref",
        "\\module Values { \\definition value: \\Prop := \\forall (P: \\Prop) -> P -> P; }\n",
    );
    let cache = fixture.0.join("refcache");
    fs::create_dir(&cache).unwrap();
    for mode in ["--parse-only", "--list-modules"] {
        let output = run_ref_file_with_args(&fixture.0, &fixture.0, &[mode]).unwrap();
        assert!(output.status.success(), "{}", output_details(&output));
        assert!(
            fs::read_dir(&cache).unwrap().next().is_none(),
            "source inspection created semantic cache files"
        );
    }
}

#[cfg(target_os = "linux")]
fn child_process(parent: u32) -> Option<u32> {
    // The per-task `children` file requires an optional kernel configuration.
    fs::read_dir("/proc")
        .unwrap()
        .filter_map(Result::ok)
        .find_map(|entry| {
            let pid = entry.file_name().to_str()?.parse().ok()?;
            let status = fs::read_to_string(entry.path().join("status")).ok()?;
            let ppid = status
                .lines()
                .find_map(|line| line.strip_prefix("PPid:"))?
                .trim()
                .parse::<u32>()
                .ok()?;
            (ppid == parent).then_some(pid)
        })
}

#[cfg(unix)]
#[test]
fn uncached_check_preserves_non_utf8_source_identities() {
    use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
    let fixture = FixtureDirectory::new();
    let path = fixture.0.join(OsStr::from_bytes(b"source_\xff.ref"));
    fs::write(
        &path,
        r"\module M { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }",
    )
    .unwrap();
    let output =
        run_ref_file_with_args(&fixture.0, &path, &["--no-cache", "--no-progress"]).unwrap();
    assert!(output.status.success(), "{}", output_details(&output));
}

#[cfg(target_os = "linux")]
#[test]
fn checkpoint_save_failures_are_reported_without_progress_and_can_be_repaired() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = 'storage'\n");
    fixture.write(
        "src/root.ref",
        r"\module Main { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }",
    );
    let blocked = fixture.write(
        "refcache/typed-units-v5/artifacts",
        "blocked artifact directory",
    );
    let (output, report) = fixture.check_with_report(&fixture.0, &["--checkpoint-seconds", "0"]);
    assert_eq!(output.status.code(), Some(2), "{}", output_details(&output));
    assert_eq!(report["outcome"], "storage-failure");
    assert!(report["storage"]["save_failures"].as_u64().unwrap() > 0);
    assert!(
        !report["storage"]["last_save_error"]
            .as_str()
            .unwrap()
            .is_empty()
    );
    assert!(String::from_utf8_lossy(&output.stderr).contains("Failed to save checking results"));
    fs::remove_file(blocked).unwrap();
    let (output, report) =
        fixture.check_with_report(&fixture.0, &["--full-check", "--checkpoint-seconds", "0"]);
    assert!(output.status.success(), "{}", output_details(&output));
    assert_eq!(report["outcome"], "accepted");
    assert_eq!(report["storage"]["save_failures"], 0);
}

#[cfg(target_os = "linux")]
fn checkpoint_fixture() -> FixtureDirectory {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = 'recovery'\n");
    let source: String = (0..160)
        .map(|index| {
            format!("\\module M{index} {{ \\definition P: \\Prop := \\forall (P: \\Prop) -> P -> P; }}\n")
        })
        .collect();
    fixture.write("src/root.ref", &source);
    fixture
}

#[cfg(target_os = "linux")]
enum CheckpointSignal {
    InterruptSupervisor,
    KillWorker,
}

#[cfg(target_os = "linux")]
fn signal_after_checkpoint(
    fixture: &FixtureDirectory,
    args: &[&str],
    signal: CheckpointSignal,
) -> (std::process::ExitStatus, serde_json::Value) {
    struct ProcessGuard(std::process::Child);
    impl Drop for ProcessGuard {
        fn drop(&mut self) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }

    let log = fixture.0.join("recovery.log");
    let report = fixture.0.join("report.json");
    let mut parent = ProcessGuard(
        Command::new(env!("CARGO_BIN_EXE_cli"))
            .arg(&fixture.0)
            .args(["--no-progress", "--checkpoint-seconds", "0"])
            .args(args)
            .arg("--report-json")
            .arg(&report)
            .env("REF_TYPE_PROFILE_PROGRESS", "1")
            .stdout(std::process::Stdio::null())
            .stderr(fs::File::create(&log).unwrap())
            .spawn()
            .unwrap(),
    );
    let started = Instant::now();
    let mut signalled = false;
    let status = loop {
        let logs = fs::read_to_string(&log).unwrap();
        if let Some(status) = parent.0.try_wait().unwrap() {
            break status;
        }
        assert!(started.elapsed() < Duration::from_secs(60), "{logs}");
        if !signalled && logs.contains("event=checkpoint-saved") {
            let target = match signal {
                CheckpointSignal::InterruptSupervisor => Some((parent.0.id(), libc::SIGINT)),
                CheckpointSignal::KillWorker => {
                    child_process(parent.0.id()).map(|pid| (pid, libc::SIGKILL))
                }
            };
            if let Some((pid, signal)) = target {
                signalled = unsafe { libc::kill(pid as i32, signal) } == 0;
            }
        }
        thread::sleep(Duration::from_millis(5));
    };
    assert!(
        signalled,
        "checker exited before interruption was exercised"
    );
    let report = fs::read(report).unwrap_or_else(|error| {
        panic!(
            "cannot read interrupted report: {error}\n{}",
            fs::read_to_string(log).unwrap()
        )
    });
    (status, serde_json::from_slice(&report).unwrap())
}

#[cfg(target_os = "linux")]
#[test]
fn worker_termination_recovers_from_the_published_checkpoint() {
    let fixture = checkpoint_fixture();
    let (status, report) =
        signal_after_checkpoint(&fixture, &["--full-check"], CheckpointSignal::KillWorker);
    assert!(status.success(), "{report}");
    assert_eq!(report["outcome"], "accepted");
    let execution = &report["execution"];
    assert!(execution["recoveries"].as_u64().unwrap() >= 1);
    assert!(
        execution["replayed_source_steps"].as_u64().unwrap()
            <= execution["lost_steps"].as_u64().unwrap()
    );
}

#[cfg(target_os = "linux")]
#[test]
fn interrupted_check_resumes_its_checkpoint_and_reuses_completed_results() {
    let fixture = checkpoint_fixture();
    let (status, report) =
        signal_after_checkpoint(&fixture, &[], CheckpointSignal::InterruptSupervisor);
    assert_eq!(status.code(), Some(130), "{report}");
    assert_eq!(report["outcome"], "interrupted");
    let (output, report) = fixture.check_with_report(&fixture.0, &["--checkpoint-seconds", "0"]);
    assert!(output.status.success(), "{}", output_details(&output));
    assert_eq!(report["outcome"], "accepted");
    assert!(report["checking"]["checkpoint_hits"].as_u64().unwrap() > 0);
    let (output, report) = fixture.check_with_report(&fixture.0, &[]);
    assert!(output.status.success(), "{}", output_details(&output));
    assert_eq!(report["cache"]["verification_reused"], true);
}

#[cfg(target_os = "linux")]
#[test]
fn native_session_rechecks_with_a_fresh_cache_and_preserves_parent_errors() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = \"batch\"\n");
    let source = "\\module Root { \\definition root: \\Prop := \\forall (P: \\Prop) -> P -> P;\n\\module A { \\definition a: \\Prop := \\forall (P: \\Prop) -> P -> P; }\n\\module B { \\definition b: \\Prop := \\forall (P: \\Prop) -> P -> P; } }\n";
    let root = fixture.write("src/root.ref", source);
    let cache = fixture.0.join("refcache");
    fs::create_dir_all(&cache).unwrap();
    for args in [vec![], vec![], vec!["--full-check"]] {
        let output = run_ref_file_with_args(&fixture.0, &fixture.0, &args).unwrap();
        assert!(output.status.success(), "{}", output_details(&output));
        assert!(fs::read_dir(&cache).unwrap().all(|entry| {
            !entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".check-")
        }));
    }
    let retuned =
        run_ref_file_with_args(&fixture.0, &fixture.0, &["--time-limit-seconds", "60"]).unwrap();
    assert!(retuned.status.success(), "{}", output_details(&retuned));
    fs::write(
        root,
        source.replace(
            "root: \\Prop := \\forall (P: \\Prop) -> P -> P",
            "root: \\Prop := \\Set",
        ),
    )
    .unwrap();
    let output = run_ref_file(&fixture.0, &fixture.0).unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", output_details(&output));
}

#[cfg(target_os = "linux")]
#[test]
fn native_check_detects_source_changes_after_starting_its_snapshot() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = \"editing\"\n");
    let declarations: String = (0..2000)
        .map(|n| format!("\\definition value{n}: \\Prop := \\forall (P: \\Prop) -> P -> P;\n"))
        .collect();
    let root = fixture.write(
        "src/root.ref",
        &format!("\\module Work {{\n{declarations}}}\n"),
    );
    let mut parent = Command::new(env!("CARGO_BIN_EXE_cli"))
        .arg(&fixture.0)
        .args(["--full-check", "--no-progress"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    loop {
        if child_process(parent.id()).is_some() {
            break;
        }
        if started.elapsed() > Duration::from_secs(10) || parent.try_wait().unwrap().is_some() {
            let _ = parent.kill();
            let _ = parent.wait();
            panic!("native checker did not capture the snapshot");
        }
        thread::sleep(Duration::from_millis(5));
    }
    fs::write(root, "\\module Changed {}\n").unwrap();
    let output = parent.wait_with_output().unwrap();
    assert!(!output.status.success(), "{}", output_details(&output));
}

#[cfg(target_os = "linux")]
#[test]
fn cancelling_native_check_reaps_the_worker_and_removes_its_workspace() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = \"cancel\"\n");
    let declarations: String = (0..2_000)
        .map(|n| format!("\\definition value{n}: \\Prop := \\forall (P: \\Prop) -> P -> P;\n"))
        .collect();
    fixture.write(
        "src/root.ref",
        &format!("\\module Slow {{\n{declarations}}}\n"),
    );
    let mut parent = Command::new(env!("CARGO_BIN_EXE_cli"))
        .arg(&fixture.0)
        .args(["--full-check", "--no-progress"])
        .arg("--report-json")
        .arg(fixture.0.join("report.json"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .spawn()
        .unwrap();
    let started = Instant::now();
    let worker = loop {
        if let Some(pid) = child_process(parent.id()) {
            break pid;
        }
        if started.elapsed() > Duration::from_secs(10) || parent.try_wait().unwrap().is_some() {
            let _ = parent.kill();
            let _ = parent.wait();
            panic!("native check did not start its worker");
        }
        thread::sleep(Duration::from_millis(5));
    };
    // SAFETY: send SIGINT to the subprocess owned by this test.
    assert_eq!(unsafe { libc::kill(parent.id() as i32, libc::SIGINT) }, 0);
    let interrupted = Instant::now();
    loop {
        if let Some(status) = parent.try_wait().unwrap() {
            assert_eq!(status.code(), Some(130));
            break;
        }
        if interrupted.elapsed() > Duration::from_secs(2) {
            let _ = parent.kill();
            let _ = parent.wait();
            panic!("Ctrl+C did not stop the checker within two seconds");
        }
        thread::sleep(Duration::from_millis(5));
    }
    assert!(
        !Path::new(&format!("/proc/{worker}")).exists(),
        "worker was not reaped"
    );
    let report: serde_json::Value =
        serde_json::from_slice(&fs::read(fixture.0.join("report.json")).unwrap()).unwrap();
    assert_eq!(report["outcome"], "interrupted");
    assert_eq!(report["execution"]["workers"], 1);
    assert!(
        fs::read_dir(fixture.0.join("refcache"))
            .unwrap()
            .all(|entry| !entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with(".check-"))
    );
}

#[test]
fn captured_sources_keep_cache_identity_and_check_their_own_text() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = 'captured'\n");
    let root = fixture.write(
        "src/root.ref",
        r"\module M { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }",
    );
    let first = fixture.0.join("first.json");
    let second = fixture.0.join("second.json");
    let export = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &[
            "--parse-only",
            "--save-source-snapshot",
            first.to_str().unwrap(),
        ],
    )
    .unwrap();
    assert!(export.status.success(), "{}", output_details(&export));
    assert!(
        !fixture.0.join("refcache").exists(),
        "capture created semantic cache"
    );
    let snapshot: serde_json::Value = serde_json::from_slice(&fs::read(&first).unwrap()).unwrap();
    assert_eq!(snapshot["entry"].as_str(), fixture.0.to_str());
    assert!(snapshot["files"].get(root.to_str().unwrap()).is_some());
    fs::copy(&first, &second).unwrap();
    fs::write(&root, r"\module M { \definition P: \Prop := \Set; }").unwrap();
    for (path, action) in [
        (&first, "check captured.M ("),
        (&second, "skip captured.M ("),
    ] {
        let output = run_ref_file_with_args(
            &fixture.0,
            &fixture.0,
            &["--source-snapshot", path.to_str().unwrap()],
        )
        .unwrap();
        assert!(output.status.success(), "{}", output_details(&output));
        assert!(
            progress_lines(&output)
                .iter()
                .any(|line| line.starts_with(action)),
            "{}",
            output_details(&output)
        );
    }
    let changed = fixture.0.join("changed.json");
    let export = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &[
            "--parse-only",
            "--save-source-snapshot",
            changed.to_str().unwrap(),
        ],
    )
    .unwrap();
    assert!(export.status.success(), "{}", output_details(&export));
    let output = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &["--source-snapshot", changed.to_str().unwrap()],
    )
    .unwrap();
    assert!(!output.status.success(), "{}", output_details(&output));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("root.ref:1:"),
        "{}",
        output_details(&output)
    );
}

#[test]
fn captured_sources_reject_entry_mismatch_and_unreadable_input() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = 'entry'\n");
    fixture.write("src/root.ref", r"\module M {}");
    let snapshot = fixture.0.join("source.json");
    let output = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &[
            "--parse-only",
            "--save-source-snapshot",
            snapshot.to_str().unwrap(),
        ],
    )
    .unwrap();
    assert!(output.status.success(), "{}", output_details(&output));
    let other = FixtureDirectory::new();
    other.write("ref.toml", "[package]\nname = 'other'\n");
    other.write("src/root.ref", r"\module Other {}");
    let output = run_ref_file_with_args(
        &other.0,
        &other.0,
        &["--source-snapshot", snapshot.to_str().unwrap()],
    )
    .unwrap();
    assert!(!output.status.success(), "{}", output_details(&output));
    assert!(String::from_utf8_lossy(&output.stderr).contains("does not match requested path"));
    fs::write(&snapshot, "invalid JSON").unwrap();
    let output = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &[
            "--parse-only",
            "--source-snapshot",
            snapshot.to_str().unwrap(),
        ],
    )
    .unwrap();
    assert!(!output.status.success(), "{}", output_details(&output));
    assert!(String::from_utf8_lossy(&output.stderr).contains("decode source snapshot"));
}

#[cfg(target_os = "linux")]
#[test]
fn native_check_detects_captured_input_changes_after_starting() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[package]\nname = 'captured_edit'\n");
    let declarations: String = (0..2000)
        .map(|n| format!("\\definition value{n}: \\Prop := \\forall (P: \\Prop) -> P -> P;\n"))
        .collect();
    fixture.write(
        "src/root.ref",
        &format!("\\module Work {{\n{declarations}}}\n"),
    );
    let snapshot = fixture.0.join("source.json");
    let output = run_ref_file_with_args(
        &fixture.0,
        &fixture.0,
        &[
            "--parse-only",
            "--save-source-snapshot",
            snapshot.to_str().unwrap(),
        ],
    )
    .unwrap();
    assert!(output.status.success(), "{}", output_details(&output));
    let mut parent = Command::new(env!("CARGO_BIN_EXE_cli"))
        .arg(&fixture.0)
        .arg("--source-snapshot")
        .arg(&snapshot)
        .args(["--full-check", "--no-progress"])
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    loop {
        if child_process(parent.id()).is_some() {
            break;
        }
        if started.elapsed() > Duration::from_secs(10) || parent.try_wait().unwrap().is_some() {
            let _ = parent.kill();
            let _ = parent.wait();
            panic!("native checker did not capture the input");
        }
        thread::sleep(Duration::from_millis(5));
    }
    let mut changed: serde_json::Value =
        serde_json::from_slice(&fs::read(&snapshot).unwrap()).unwrap();
    for source in changed["files"].as_object_mut().unwrap().values_mut() {
        if source.as_str().is_some_and(|s| s.contains("value0")) {
            *source = serde_json::Value::String("\\module Changed {}\n".into());
        }
    }
    fs::write(snapshot, serde_json::to_vec(&changed).unwrap()).unwrap();
    let output = parent.wait_with_output().unwrap();
    assert!(!output.status.success(), "{}", output_details(&output));
    assert!(
        String::from_utf8_lossy(&output.stderr)
            .contains("The input snapshot changed during checking"),
        "{}",
        output_details(&output)
    );
}

#[test]
#[cfg(target_os = "linux")]
fn workspace_edit_rechecks_the_importer_and_preserves_its_independent_sibling() {
    let fixture = FixtureDirectory::new();
    fixture.write("ref.toml", "[workspace]\npackages=['app']");
    fixture.write(
        "app/ref.toml",
        "[package]\nname='app'\n[dependencies]\nbase={path='../base'}",
    );
    fixture.write("base/ref.toml", "[package]\nname='base'");
    fixture.write(
        "base/src/root.ref",
        r"\module Core { \definition True: \Prop := \forall (P: \Prop) -> P -> P; }",
    );
    fixture.write(
        "app/src/root.ref",
        r"\module Left; \module Right; \module User; \module Consumer;",
    );
    fixture.write(
        "app/src/Right.ref",
        r"\import { base.Core[] \as B }; \definition id[x: @B.True]: @B.True := x;",
    );
    fixture.write(
        "app/src/User.ref",
        r"\import { @Left[] \as L }; \definition id[x: @L.P]: @L.P := x;",
    );
    fixture.write(
        "app/src/Consumer.ref",
        r"\import { @User[] \as U }; \infer @U.id;",
    );
    let left = "app/src/Left.ref";
    fixture.write(
        left,
        r"\import { base.Core[] \as B }; \definition P: \Prop := @B.True;",
    );
    let check = |cache: &str| {
        fixture.check_with_report(
            &fixture.0,
            &["--cache-dir", cache, "--diagnostics", "compact"],
        )
    };
    let (cold, report) = check("cache");
    assert!(cold.status.success(), "{}", output_details(&cold));
    let paths = |value: &serde_json::Value| {
        let mut paths: Vec<Vec<String>> = serde_json::from_value(value.clone()).unwrap();
        paths.sort();
        paths
    };
    let verified = paths(&report["verified_modules"]);
    assert_eq!(
        verified,
        paths(&serde_json::json!([
            ["app"],
            ["app", "Consumer"],
            ["app", "Left"],
            ["app", "Right"],
            ["app", "User"],
            ["base"],
            ["base", "Core"]
        ]))
    );
    let (_, warm) = check("cache");
    assert_eq!(warm["checked_modules"], serde_json::json!([]));
    fixture.write(
        left,
        r"\import { base.Core[] \as B }; \definition P: \Prop := \forall (A: \Prop) -> A;",
    );
    let (edited, report) = check("cache");
    assert!(edited.status.success(), "{}", output_details(&edited));
    assert_eq!(
        paths(&report["checked_modules"]),
        paths(&serde_json::json!([
            ["app", "Left"],
            ["app", "User"],
            ["app", "Consumer"]
        ]))
    );
    assert_eq!(paths(&report["verified_modules"]), verified);
    let (empty_edit, cold_report) = check("empty-edit");
    assert_eq!(edited.stdout, empty_edit.stdout);
    assert_eq!(paths(&cold_report["verified_modules"]), verified);
    fixture.write(
        left,
        r"\import { base.Core[] \as B }; \definition P: \Prop := @B.True;",
    );
    fixture.write(
        "app/src/User.ref",
        r"\import { @Left[] \as L }; \definition id: @L.P := \fun (A: \Prop)(a: A) => a;",
    );
    assert!(check("cache").0.status.success());
    fixture.write(
        left,
        r"\import { base.Core[] \as B }; \definition P: \Prop := \forall (A: \Prop) -> A;",
    );
    let (warm, report) = check("cache");
    let (empty, clean) = check("empty");
    assert!(!warm.status.success() && !empty.status.success());
    assert_eq!(report["outcome"], "rejected");
    assert_eq!(clean["outcome"], "rejected");
    assert_eq!(warm.stderr, empty.stderr);
    assert_eq!(
        paths(&report["verified_modules"]),
        paths(&clean["verified_modules"])
    );
}

#[test]
fn standalone_checked_units_survive_a_new_process_and_keep_partial_scope() {
    let fixture = FixtureDirectory::new();
    fixture.write("root.ref", r"\module Base; \module User; \module Other;");
    fixture.write(
        "Base.ref",
        r"\inductive Unit: \Set := | unit: Unit; \module Identity(A: \Set) { \definition id[x: A]: A := x; }",
    );
    fixture.write(
        "Other.ref",
        r"\definition Truth: \Prop := \forall (P: \Prop) -> P -> P;",
    );
    let user = r"\import { @Base[] \as B, @B.Identity[A := @B.Unit] \as I }; \infer @I.id;";
    fixture.write("User.ref", user);
    let check = |cache: &str, selected: bool| {
        let mut args = vec!["--cache-dir", cache, "--diagnostics", "compact"];
        if selected {
            args.extend(["--module", "User", "--module-only"]);
        }
        fixture.check_with_report(&fixture.0.join("root.ref"), &args)
    };
    let (seed, _) = check("cache", false);
    assert!(seed.status.success(), "{}", output_details(&seed));
    fixture.write("User.ref", &format!("{user} \\infer @I.id;"));
    let (warm, report) = check("cache", false);
    let (cold, empty) = check("fresh", false);
    assert!(warm.status.success() && cold.status.success());
    assert_eq!(warm.stdout, cold.stdout);
    assert_eq!(report["verified_modules"], empty["verified_modules"]);
    assert_eq!(report["checking"]["checked_modules"], 1);
    assert_eq!(report["checking"]["restored_modules"], 3);
    assert!(
        report["checking"]["checked_steps"].as_u64().unwrap()
            < empty["checking"]["checked_steps"].as_u64().unwrap()
    );
    assert!(
        report["storage"]["environment_read_bytes"]
            .as_u64()
            .unwrap()
            > 0
    );
    fixture.write("Other.ref", r"\definition invalid: \Prop := \Set;");
    assert!(check("partial", true).0.status.success());
    let (warm, report) = check("partial", false);
    let (cold, empty) = check("fresh-error", false);
    assert!(!warm.status.success() && !cold.status.success());
    assert_eq!(warm.stderr, cold.stderr);
    assert_eq!(report["verified_modules"], empty["verified_modules"]);
}

#[cfg(target_os = "linux")]
#[path = "implementation/dependency_scopes.rs"]
mod dependency_scopes;
