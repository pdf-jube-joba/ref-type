use sema::{CheckOptions, Database, SourceSnapshot};
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

struct Cache(PathBuf);
impl Cache {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self(std::env::temp_dir().join(format!(
            "ref-packages-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        )))
    }
}
impl Drop for Cache {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cache_files(cache: &Cache, category: &str) -> Vec<PathBuf> {
    let mut pending = vec![cache.0.join("typed-units-v5").join(category)];
    let mut files = Vec::new();
    while let Some(directory) = pending.pop() {
        let Ok(entries) = fs::read_dir(directory) else {
            continue;
        };
        for entry in entries {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else {
                files.push(path);
            }
        }
    }
    files
}

fn project(name: &str) -> SourceSnapshot {
    let mut snapshot = SourceSnapshot::new(format!("/virtual/{name}"));
    snapshot.insert(
        format!("/virtual/{name}/ref.toml"),
        format!("[package]\nname = '{name}'\n[dependencies]\nbase = {{path = '../base'}}\n"),
    );
    snapshot.insert(
        format!("/virtual/{name}/src/root.ref"),
        r"\module Main { \import { base.Core[] \as B }; \definition p: \Prop := @B.P; }",
    );
    snapshot.insert("/virtual/base/ref.toml", "[package]\nname = 'base'\n");
    snapshot.insert(
        "/virtual/base/src/root.ref",
        r"\module Core {
        \definition P: \Prop := \forall (P: \Prop) -> P -> P;
        \module Identity(A: \Set) { \definition id[x: A]: A := x; }
        \inductive Unit: \Set := | unit: Unit;
    }",
    );
    snapshot
}

fn clean(snapshot: &SourceSnapshot) -> std::sync::Arc<sema::SemanticResult> {
    Database::new().check_with_options(
        snapshot,
        &CheckOptions {
            collect_statistics: true,
            ..Default::default()
        },
    )
}

#[test]
fn workspace_checks_and_forces_all_members_while_reusing_external_dependencies() {
    let cache = Cache::new();
    let mut snapshot = project("app");
    snapshot.insert(
        "/virtual/ref.toml",
        "[workspace]\npackages = ['app', 'other']\n",
    );
    snapshot.insert(
        "/virtual/other/ref.toml",
        "[package]\nname = 'other'\n[dependencies]\nbase = {path = '../base'}\n",
    );
    snapshot.insert(
        "/virtual/other/src/root.ref",
        r"\module Main { \import { base.Core[] \as B }; \definition p: \Prop := @B.P; }",
    );
    let mut workspace = SourceSnapshot::new("/virtual");
    for (path, source) in snapshot.files() {
        workspace.insert(path, source.text.clone());
    }
    let result = Database::with_cache(&cache.0).check(&workspace);
    assert!(result.is_success(), "{result:?}");
    assert_eq!(result, clean(&workspace));
    assert!(
        result
            .modules
            .iter()
            .any(|module| module.path == ["other", "Main"])
    );
    let mut warm = Database::with_cache(&cache.0);
    assert_eq!(warm.check(&workspace), result);
    assert_eq!(warm.stats().checked_modules, 0);
    let mut forced = Database::with_cache(&cache.0);
    assert_eq!(
        forced.check_with_options(
            &workspace,
            &CheckOptions {
                force_local: true,
                ..Default::default()
            }
        ),
        result
    );
    assert_eq!(forced.stats().package_hits, 1);
    assert_eq!(forced.stats().checked_modules, 4);
    let broken = workspace.with_file(
        "/virtual/other/src/root.ref",
        r"\module Main { \definition bad: \Prop := \Set; }",
    );
    assert!(!Database::with_cache(&cache.0).check(&broken).is_success());
    let selected = Database::new().module(&broken, &["app".into()]);
    assert!(selected.is_success(), "{selected:?}");
}

thread_local! {
    static INTERRUPT_MODULE: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
    static READY_TO_INTERRUPT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn interrupt_checkpoint(event: &sema::ProgressEvent) {
    match event {
        sema::ProgressEvent::ModuleFinished { path, .. }
            if INTERRUPT_MODULE
                .with_borrow(|target| target.as_deref() == Some(&path.join("."))) =>
        {
            READY_TO_INTERRUPT.set(true);
        }
        sema::ProgressEvent::CheckpointSaved { .. } if READY_TO_INTERRUPT.replace(false) => {
            panic!("simulate termination after a durable checkpoint");
        }
        _ => {}
    }
}

fn interrupted(cache: &Cache, snapshot: &SourceSnapshot, module: &str) {
    INTERRUPT_MODULE.with_borrow_mut(|target| *target = Some(module.into()));
    READY_TO_INTERRUPT.set(false);
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        Database::with_cache(&cache.0).check_with_options(
            snapshot,
            &CheckOptions {
                checkpoint_interval: Some(std::time::Duration::ZERO),
                progress_events: Some(interrupt_checkpoint),
                ..Default::default()
            },
        )
    }));
    INTERRUPT_MODULE.with_borrow_mut(|target| *target = None);
    assert!(
        outcome.is_err(),
        "expected a saved checkpoint after {module}"
    );
}

fn resumable_project() -> SourceSnapshot {
    project("app").with_file(
        "/virtual/app/src/root.ref",
        r"
        \module First {
            \import { base.Core[] \as B };
            \definition p: \Prop := @B.P;
            \infer p;
            \module Child(A: \Set) { \definition id[x: A]: A := x; }
            \definition q[x: @B.Unit]: @B.Unit := x;
            \infer q;
        }
        \module Last {
            \import { @First[] \as F, base.Core[] \as B, @F.Child[A := @B.Unit] \as I };
            \definition value: @B.Unit := @I.id @B.Unit::unit;
            \infer value;
        }",
    )
}

#[test]
fn module_checkpoint_resumes_an_unfinished_package_with_outputs_and_children() {
    let cache = Cache::new();
    let snapshot = resumable_project();
    // A child finishes while its parent still has later checking steps.
    interrupted(&cache, &snapshot, "app.First.Child");
    interrupted(&cache, &snapshot, "app.First");
    let mut resumed = Database::with_cache(&cache.0);
    let result = resumed.check(&snapshot);
    assert_eq!(result, clean(&snapshot));
    assert!(result.is_success());
    assert_eq!(resumed.stats().checkpoint_hits, 1, "{:?}", resumed.stats());
    assert_eq!(resumed.stats().package_hits, 1);
    assert!(resumed.stats().reused_modules > 3);
    assert!(resumed.stats().checked_modules < 4);
    assert!(cache_files(&cache, "checkpoints").is_empty());
    let mut warm = Database::with_cache(&cache.0);
    assert_eq!(warm.check(&snapshot), result);
    assert_eq!(warm.stats().checked_modules, 0);
}

#[test]
fn module_checkpoints_invalidate_on_edits_settings_force_and_damage() {
    for mode in [
        "source",
        "dependency",
        "settings",
        "force",
        "force_local",
        "corrupt",
        "partial_query",
    ] {
        let cache = Cache::new();
        let mut snapshot = resumable_project();
        interrupted(&cache, &snapshot, "app.First.Child");
        let mut options = CheckOptions::default();
        match mode {
            "source" => {
                snapshot = snapshot.with_file(
                    "/virtual/app/src/Extra.ref",
                    r"\definition p: \Prop := \forall (P: \Prop) -> P -> P;",
                )
            }
            "dependency" => {
                let path = "/virtual/base/src/root.ref";
                snapshot = snapshot.with_file(
                    path,
                    snapshot.source(path).unwrap().text.replace(
                        r"\forall (P: \Prop) -> P -> P",
                        r"\forall (Q: \Prop) -> Q -> Q",
                    ),
                );
            }
            "settings" => options.configuration = "changed".into(),
            "force" => options.force = true,
            "force_local" => options.force_local = true,
            "corrupt" => {
                for path in cache_files(&cache, "artifacts") {
                    fs::write(path, b"truncated").unwrap();
                }
            }
            _ => {}
        }
        let mut resumed = Database::with_cache(&cache.0);
        let result = if mode == "partial_query" {
            resumed.module_with_options(&snapshot, &["app".into(), "First".into()], &options)
        } else {
            resumed.check_with_options(&snapshot, &options)
        };
        assert!(result.is_success(), "{mode}: {result:?}");
        if mode != "partial_query" {
            assert_eq!(result, clean(&snapshot), "{mode}");
        }
        assert_eq!(
            resumed.stats().checkpoint_hits,
            usize::from(mode == "source"),
            "{mode}"
        );
    }
}

#[test]
fn resumed_package_still_checks_errors_after_the_checkpoint() {
    let cache = Cache::new();
    let snapshot = resumable_project();
    let root = std::path::Path::new("/virtual/app/src/root.ref");
    let source = snapshot
        .source(root)
        .unwrap()
        .text
        .replace(r"\infer value;", r"\definition bad: @B.Unit := \Set;");
    let snapshot = snapshot.with_file(root, source);
    interrupted(&cache, &snapshot, "app.First.Child");
    let mut resumed = Database::with_cache(&cache.0);
    let result = resumed.check(&snapshot);
    assert!(!result.is_success());
    assert_eq!(result, clean(&snapshot));
    assert_eq!(resumed.stats().checkpoint_hits, 1);
}

#[test]
fn package_environment_survives_a_different_caller_and_added_modules() {
    let cache = Cache::new();
    let first = project("app");
    let mut database = Database::with_cache(&cache.0);
    let result = database.check(&first);
    assert!(result.is_success(), "{result:?}");
    assert_eq!(result, clean(&first));
    assert_eq!(database.stats().package_writes, 2);
    let second = project("other").with_file(
        "/virtual/other/src/root.ref",
        r"
        \module Extra { \definition Q: \Prop := \forall (Q: \Prop) -> Q -> Q; }
        \module Main {
            \import { base.Core[] \as B, base.Core[].Identity[A := @B.Unit] \as I };
            \definition value: @B.Unit := @I.id @B.Unit::unit;
            \infer value;
        }",
    );
    let mut restored = Database::with_cache(&cache.0);
    let result = restored.check(&second);
    assert!(result.is_success(), "{result:?}");
    assert_eq!(result, clean(&second));
    assert_eq!(restored.stats().package_hits, 1, "{:?}", restored.stats());
    assert_eq!(restored.stats().checked_modules, 3);
    let mut warm = Database::with_cache(&cache.0);
    assert_eq!(warm.check(&second), result);
    assert_eq!(warm.stats().checked_modules, 0);
    assert_eq!(warm.stats().package_hits, 2);
    assert_eq!(warm.stats().environment_hits, 2);
}

#[test]
fn package_source_settings_and_corruption_invalidate_artifacts() {
    let cache = Cache::new();
    let snapshot = project("app");
    assert!(Database::with_cache(&cache.0).check(&snapshot).is_success());
    let changed = snapshot.with_file(
        "/virtual/base/src/root.ref",
        r"\module Core { \definition P: \Prop := \forall (P: \Prop) -> P; }",
    );
    let mut database = Database::with_cache(&cache.0);
    assert_eq!(database.check(&changed), clean(&changed));
    assert_eq!(database.stats().package_hits, 0);
    let mut settings = Database::with_cache(&cache.0);
    assert!(
        settings
            .check_with_options(
                &snapshot,
                &CheckOptions {
                    configuration: "different".into(),
                    ..Default::default()
                }
            )
            .is_success()
    );
    assert_eq!(settings.stats().package_hits, 0);
    assert!(Database::with_cache(&cache.0).check(&snapshot).is_success());
    for path in cache_files(&cache, "objects") {
        if fs::read(&path).unwrap().get(8)
            == Some(&(sema::artifact_store::ObjectKind::Environment as u8))
        {
            fs::write(path, b"broken").unwrap();
        }
    }
    let mut damaged = Database::with_cache(&cache.0);
    assert_eq!(damaged.check(&snapshot), clean(&snapshot));
    assert_eq!(damaged.stats().package_hits, 0);
}

#[test]
fn forced_local_check_restores_dependencies_and_partial_queries_remain_partial() {
    let cache = Cache::new();
    let snapshot = project("app");
    assert!(Database::with_cache(&cache.0).check(&snapshot).is_success());
    let mut local = Database::with_cache(&cache.0);
    assert_eq!(
        local.check_with_options(
            &snapshot,
            &CheckOptions {
                force_local: true,
                ..Default::default()
            }
        ),
        clean(&snapshot)
    );
    assert_eq!(local.stats().package_hits, 1);
    assert_eq!(local.stats().checked_modules, 2);
    let mut forced = Database::with_cache(&cache.0);
    assert!(
        forced
            .check_with_options(
                &snapshot,
                &CheckOptions {
                    force: true,
                    ..Default::default()
                }
            )
            .is_success()
    );
    assert_eq!(forced.stats().package_hits, 0);
    let broken = snapshot.with_file(
        "/virtual/base/src/root.ref",
        r"
        \module Core { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }
        \module Bad { \definition bad: \Prop := \Set; }",
    );
    let partial_cache = Cache::new();
    let mut partial = Database::with_cache(&partial_cache.0);
    let selected =
        partial.module_with_options(&broken, &["app".into(), "Main".into()], &Default::default());
    assert!(!selected.is_success());
    assert_eq!(partial.stats().package_writes, 0);
    let mut full = Database::with_cache(&partial_cache.0);
    let failed = full.check(&broken);
    assert!(!failed.is_success());
    assert_eq!(failed.diagnostics, selected.diagnostics);
    assert!(
        failed
            .modules
            .iter()
            .any(|module| module.path == ["base", "Bad"]
                && module.status != sema::ModuleStatus::Verified)
    );
}

#[test]
fn restored_package_keeps_macros_structures_reflection_and_source_locations() {
    let cache = Cache::new();
    let snapshot = project("app").with_file(
        "/virtual/base/src/root.ref",
        r"
        \module Core {
            \definition P: \Prop := \forall (P: \Prop) -> P -> P;
            \inductive Unit: \VType := | unit: Unit;
            \definition computation: \Box[\F(Unit)] := \box[_](\return(Unit::unit));
            \module Values(A: \Set, a: A) {
                \structure Box: \Set := { value: A, };
                \definition boxed: Box := Box { value := a };
                \macro chosen() := inner!{};
                \macro inner() := a;
            }
        }",
    );
    assert!(Database::with_cache(&cache.0).check(&snapshot).is_success());
    let source = r"\module Main {
        \import { base.Core[] \as B, base.Core[].Values[A := @B.Unit^, a := @B.Unit^::unit] \as V };
        \use { @V.chosen };
        \check @V.Box::value @V.boxed: @B.Unit^;
        \definition law: chosen!{} = @B.Unit^::unit := \refl(@B.Unit^::unit);
        \normalize \squash[_](@B.computation);
    }";
    let edited = snapshot.with_file("/virtual/app/src/root.ref", source);
    let mut restored = Database::with_cache(&cache.0);
    let result = restored.check(&edited);
    assert!(result.is_success(), "{result:?}");
    assert_eq!(restored.stats().package_hits, 1);
    assert_eq!(result, clean(&edited));
    let target = result
        .definition_at("/virtual/app/src/root.ref", source.find("chosen!").unwrap())
        .unwrap();
    assert_eq!(target.id.name, "chosen");
    assert_eq!(
        target.location.file,
        PathBuf::from("/virtual/base/src/root.ref")
    );
}

#[test]
fn expanding_a_request_keeps_completed_declarations() {
    let mut snapshot = SourceSnapshot::new("/virtual/expand");
    snapshot.insert("/virtual/expand/ref.toml", "[package]\nname = 'expand'\n");
    snapshot.insert(
        "/virtual/expand/src/root.ref",
        r"\module Core { \definition P: \Prop := \forall (P: \Prop) -> P -> P;
        \module First { \definition p: \Prop := P; }
        \module Second { \definition p: \Prop := P; } }",
    );
    let mut session = Database::new();
    let initial = session.module_with_options(
        &snapshot,
        &["expand".into(), "Core".into(), "First".into()],
        &Default::default(),
    );
    assert!(initial.is_success(), "{initial:?}");
    let first = session.stats().checked_steps;
    assert!(first > 0);
    let expanded = session.check(&snapshot);
    assert!(expanded.is_success(), "{expanded:?}");
    let additional = session.stats().checked_steps;
    let mut fresh = Database::new();
    assert_eq!(expanded, fresh.check(&snapshot));
    assert!(first > 0 && additional < fresh.stats().checked_steps);
}

fn sibling_project() -> SourceSnapshot {
    let mut snapshot = project("app").with_file(
        "/virtual/app/src/root.ref",
        r"\module Shared; \module Left; \module Right;",
    );
    snapshot.insert(
        "/virtual/app/src/Shared.ref",
        r"\import { base.Core[] \as B };
          \inductive Two: \Set := | a: Two | b: Two;
          \module Pick(x: Two) { \macro chosen() := x; }
          \definition shared: @B.Unit := @B.Unit::unit;",
    );
    for (name, value) in [("Left", "a"), ("Right", "b")] {
        snapshot.insert(
            format!("/virtual/app/src/{name}.ref"),
            format!(
                r"\import {{ @Shared[] \as S, @S.Pick[x := @S.Two::{value}] \as V }};
                \use {{ @V.chosen }};
                \definition law: chosen!{{}} = @S.Two::{value} := \refl(@S.Two::{value});
                \definition id[x: @S.Two]: @S.Two := x;
                \infer id;"
            ),
        );
    }
    snapshot
}

#[test]
fn edited_siblings_keep_specialized_captures_and_checked_dependency_types() {
    let snapshot = sibling_project();
    for name in ["Left", "Right"] {
        let cache = Cache::new();
        let initial = Database::with_cache(&cache.0).check(&snapshot);
        assert!(initial.is_success(), "{initial:?}");
        assert_eq!(initial, clean(&snapshot));
        let path = format!("/virtual/app/src/{name}.ref");
        let edited = snapshot.with_file(
            &path,
            snapshot
                .source(&path)
                .unwrap()
                .text
                .replace("id[x: @S.Two]: @S.Two := x", "id[q: @S.Two]: @S.Two := q"),
        );
        let mut resumed = Database::with_cache(&cache.0);
        let checkpoint_interval = (name == "Right").then_some(std::time::Duration::ZERO);
        let result = resumed.check_with_options(
            &edited,
            &CheckOptions {
                checkpoint_interval,
                ..Default::default()
            },
        );
        if checkpoint_interval.is_some() {
            assert!(resumed.stats().checkpoint_writes > 0);
        }
        assert_eq!(result, clean(&edited), "{name}");
        assert_eq!(
            resumed.stats().checked_modules,
            1,
            "{name}: {:?}",
            resumed.stats()
        );
        assert!(
            resumed.stats().environment_hits >= 2,
            "{name}: {:?}",
            resumed.stats()
        );

        let (old, new) = if name == "Left" {
            ("a", "b")
        } else {
            ("b", "a")
        };
        let broken = edited.with_file(
            &path,
            edited.source(&path).unwrap().text.replace(
                &format!("Pick[x := @S.Two::{old}]"),
                &format!("Pick[x := @S.Two::{new}]"),
            ),
        );
        let rejected = Database::with_cache(&cache.0).check(&broken);
        assert!(!rejected.is_success());
        assert_eq!(rejected.diagnostics, clean(&broken).diagnostics);
    }
}

#[test]
fn interrupted_sibling_batch_resumes_after_the_shared_environment() {
    let cache = Cache::new();
    let mut snapshot = sibling_project();
    assert!(Database::with_cache(&cache.0).check(&snapshot).is_success());
    for name in ["Left", "Right"] {
        let file = format!("/virtual/app/src/{name}.ref");
        let edited = snapshot
            .source(&file)
            .unwrap()
            .text
            .replace("id[x: @S.Two]: @S.Two := x", "id[q: @S.Two]: @S.Two := q");
        snapshot.insert(file, edited);
    }
    interrupted(&cache, &snapshot, "app.Left");
    let mut db = Database::with_cache(&cache.0);
    assert_eq!(db.check(&snapshot), clean(&snapshot));
    assert_eq!(db.stats().checkpoint_hits, 1);
    assert_eq!(db.stats().checked_modules, 1);
}

#[test]
fn composed_sibling_results_feed_a_new_consumer_and_respect_load_order() {
    let cache = Cache::new();
    let original = sibling_project();
    assert!(Database::with_cache(&cache.0).check(&original).is_success());
    let path = "/virtual/app/src/Left.ref";
    let edited = original.with_file(
        path,
        original
            .source(path)
            .unwrap()
            .text
            .replace("id[x: @S.Two]: @S.Two := x", "id[q: @S.Two]: @S.Two := q"),
    );
    assert_eq!(
        Database::with_cache(&cache.0).check(&edited),
        clean(&edited)
    );
    let mut consumer = SourceSnapshot::new("/virtual/client");
    for (path, source) in edited.files() {
        consumer.insert(path, source.text.clone());
    }
    consumer.insert(
        "/virtual/client/ref.toml",
        "[package]\nname='client'\n[dependencies]\napp={path='../app'}",
    );
    consumer.insert(
        "/virtual/client/src/root.ref",
        r"\module Main { \import { app.Right[] \as R }; \infer @R.law; }",
    );
    let actual = Database::with_cache(&cache.0).check(&consumer);
    assert!(actual.is_success(), "{actual:?}");
    assert_eq!(actual, clean(&consumer));
    let reordered = edited.with_file(
        "/virtual/app/src/root.ref",
        r"\module Shared; \module Right; \module Left;",
    );
    let mut db = Database::with_cache(&cache.0);
    assert_eq!(db.check(&reordered), clean(&reordered));
    assert!(db.stats().checked_modules >= 4);
}

#[test]
fn focused_edits_save_results_after_restoring_the_exact_dependency_boundary() {
    use sema::artifact_store::{ObjectKind, StoreManifest};
    use std::collections::BTreeSet;
    let cache = Cache::new();
    let snapshot = sibling_project();
    let dep = "/virtual/base/src/root.ref";
    let declarations = (0..40)
        .map(|i| format!(r"\definition witness{i}: \Prop := P;"))
        .collect::<String>();
    let snapshot = snapshot.with_file(
        dep,
        snapshot.source(dep).unwrap().text.replace(
            r"\module Identity",
            &format!(r"{declarations} \module Identity"),
        ),
    );
    let options = CheckOptions {
        module_only: true,
        ..Default::default()
    };
    let check = |db: &mut Database, source: &SourceSnapshot, name: &str| {
        db.module_with_options(source, &["app".into(), name.into()], &options)
    };
    let full_prefixes = || {
        cache_files(&cache, "artifacts")
            .into_iter()
            .filter_map(|path| {
                let data = fs::read(path).unwrap();
                let manifest: StoreManifest =
                    sema::artifact_store::deserialize(&data[40..]).unwrap();
                (manifest.results.is_empty()
                    && manifest
                        .environment
                        .as_ref()
                        .is_some_and(|object| object.kind == ObjectKind::Environment)
                    && manifest
                        .coverage
                        .iter()
                        .any(|path| path.join(".") == "app.Shared"))
                .then_some(manifest.key)
            })
            .collect::<BTreeSet<_>>()
    };
    assert!(check(&mut Database::with_cache(&cache.0), &snapshot, "Left").is_success());
    let cold = full_prefixes();
    assert!(!cold.is_empty());
    let file = "/virtual/app/src/Left.ref";
    let source = &snapshot.source(file).unwrap().text;
    let edited = snapshot.with_file(
        file,
        source.replace(
            "id[x: @S.Two]: @S.Two := x",
            "id[argument: @S.Two]: @S.Two := argument",
        ),
    );
    let expected = check(&mut Database::new(), &edited, "Left");
    assert!(expected.is_success());
    assert_eq!(
        check(&mut Database::with_cache(&cache.0), &edited, "Left"),
        expected
    );
    assert!(full_prefixes().is_subset(&cold));
    let mut warm = Database::with_cache(&cache.0);
    assert_eq!(check(&mut warm, &edited, "Left"), expected);
    assert_eq!(warm.stats().checked_steps, 0);
    assert!(warm.stats().scope_hits > 0);
    assert_eq!(
        check(&mut warm, &edited, "Right"),
        check(&mut Database::new(), &edited, "Right")
    );
    let broken = snapshot.with_file(file, source.replace("x := @S.Two::a", "x := @S.Two::b"));
    let rejected = check(&mut Database::with_cache(&cache.0), &broken, "Left");
    assert!(!rejected.is_success());
    assert_eq!(
        rejected.diagnostics,
        check(&mut Database::new(), &broken, "Left").diagnostics
    );
}

#[test]
fn checked_projection_restores_captures_and_rechecks_changed_macro() {
    let cache = Cache::new();
    let mut snapshot = SourceSnapshot::new("/units/app");
    snapshot.insert("/units/app/ref.toml", "[package]\nname='app'");
    snapshot.insert(
        "/units/app/src/root.ref",
        r"\module Library; \module Proof; \module Bad;",
    );
    let library = r"\inductive Two: \Set := | a: Two | b: Two;
        \module Outer(x: Two) {
            \definition first: Two := x;
            \module Inner(y: Two) { \macro chosen() := first; }
            \definition after: Two := first;
        }";
    snapshot.insert("/units/app/src/Library.ref", library);
    let source = r"\import { @Library[] \as L, @L.Outer[x := @L.Two::a].Inner[y := @L.Two::a] \as A, @L.Outer[x := @L.Two::b].Inner[y := @L.Two::a] \as B };
        \use { @A.chosen \as left, @B.chosen \as right };
        \definition lawA: left!{} = @L.Two::a := \refl(@L.Two::a);
        \definition lawB: right!{} = @L.Two::b := \refl(@L.Two::b);
        \infer lawB;";
    snapshot.insert("/units/app/src/Proof.ref", source);
    snapshot.insert(
        "/units/app/src/Bad.ref",
        r"\definition rejected: \Prop := \Set;",
    );
    let focused = |db: &mut Database, snapshot: &SourceSnapshot| {
        db.module(snapshot, &["app".into(), "Proof".into()])
    };
    let mut seed = Database::with_cache(&cache.0);
    let result = focused(&mut seed, &snapshot);
    assert!(result.is_success(), "{result:?}");
    assert_eq!(seed.stats().package_writes, 0);
    let edited = snapshot.with_file("/units/app/src/Proof.ref", source.replace("lawB", "edited"));
    let mut warm = Database::with_cache(&cache.0);
    let resumed = focused(&mut warm, &edited);
    assert_eq!(resumed, focused(&mut Database::new(), &edited));
    assert!(warm.stats().restored_modules >= 3, "{:?}", warm.stats());
    assert!(warm.stats().checked_steps < seed.stats().checked_steps);
    for replacement in [
        library.replace(":= first; }", ":= y; }"),
        library.replace("first: Two := x", "first: Two := Two::a"),
    ] {
        let changed = edited.with_file("/units/app/src/Library.ref", replacement);
        let rejected = focused(&mut warm, &changed);
        assert!(!rejected.is_success());
        assert_eq!(
            rejected.diagnostics,
            focused(&mut Database::new(), &changed).diagnostics
        );
        assert_eq!(warm.stats().environment_hits, 0);
    }
    let mut build = Database::with_cache(&cache.0);
    assert!(!build.check(&edited).is_success());
    assert_eq!(build.stats().package_writes, 0);
}

#[test]
fn missing_or_corrupt_typed_objects_recheck_the_same_projection() {
    for remove in [false, true] {
        let cache = Cache::new();
        let snapshot = sibling_project();
        let path = ["app".into(), "Left".into()];
        let mut seed = Database::with_cache(&cache.0);
        let expected = seed.module(&snapshot, &path);
        assert!(expected.is_success());
        let objects = cache_files(&cache, "objects");
        assert!(!objects.is_empty());
        for object in objects {
            if remove {
                fs::remove_file(object).unwrap();
            } else {
                fs::write(object, b"truncated").unwrap();
            }
        }
        let mut rebuilt = Database::with_cache(&cache.0);
        assert_eq!(rebuilt.module(&snapshot, &path), expected);
        assert_eq!(rebuilt.stats().checked_steps, seed.stats().checked_steps);
        assert_eq!(rebuilt.stats().restored_modules, 0);
        let mut repaired = Database::with_cache(&cache.0);
        assert_eq!(repaired.module(&snapshot, &path), expected);
        assert!(repaired.stats().restored_modules > 0);
    }
}

#[test]
fn expanded_editing_scope_restores_a_verified_subset() {
    let cache = Cache::new();
    let mut snapshot = SourceSnapshot::new("/editing/app");
    snapshot.insert("/editing/app/ref.toml", "[package]\nname='app'");
    snapshot.insert(
        "/editing/app/src/root.ref",
        r"\module A; \module B; \module First; \module Second;",
    );
    snapshot.insert(
        "/editing/app/src/A.ref",
        r"\definition apply[P: \Prop][p: P]: P := p;",
    );
    snapshot.insert(
        "/editing/app/src/B.ref",
        r"\definition pass[P: \Prop][p: P]: P := p;",
    );
    snapshot.insert(
        "/editing/app/src/First.ref",
        r"\import { @A[] \as A }; \infer @A.apply;",
    );
    snapshot.insert("/editing/app/src/Second.ref", r"\import { @B[] \as B, @A[] \as A }; \definition both[P: \Prop][p: P]: P := @B.pass P (@A.apply P p); \infer both;");
    let run = |db: &mut Database, name: &str| db.module(&snapshot, &["app".into(), name.into()]);
    assert!(run(&mut Database::with_cache(&cache.0), "First").is_success());
    let mut warm = Database::with_cache(&cache.0);
    let actual = run(&mut warm, "Second");
    let mut cold = Database::new();
    assert!(actual.is_success(), "{actual:?}");
    assert_eq!(actual, run(&mut cold, "Second"));
    assert_eq!(warm.stats().restored_modules, 2);
    assert!(warm.stats().checked_steps < cold.stats().checked_steps);
    assert_eq!(warm.stats().package_writes, 0);
}

#[test]
fn focused_consumer_reports_the_complete_certified_dependency() {
    let cache = Cache::new();
    let snapshot = sibling_project();
    let mut base = SourceSnapshot::new("/virtual/base");
    for (path, source) in snapshot.files() {
        base.insert(path, source.text.clone());
    }
    let mut build = Database::with_cache(&cache.0);
    assert!(build.check(&base).is_success());
    assert_eq!(build.stats().package_writes, 1);
    let mut warm = Database::with_cache(&cache.0);
    let path = ["app".into(), "Left".into()];
    let actual = warm.module(&snapshot, &path);
    let mut cold = Database::new();
    let expected = cold.module(&snapshot, &path);
    assert!(actual.is_success(), "{actual:?}");
    assert_eq!(actual, expected);
    assert_eq!(warm.stats().package_hits, 1);
    assert!(warm.stats().checked_steps < cold.stats().checked_steps);
    assert!(
        actual
            .modules
            .iter()
            .any(|m| m.path == ["base", "Core", "Identity"])
    );
}

#[test]
fn changed_dependency_receipt_cannot_authorize_a_typed_import() {
    use sema::artifact_store::{ArtifactStore, StoreManifest};
    let cache = Cache::new();
    let source = sibling_project();
    let path = ["app".into(), "Left".into()];
    let mut seed = Database::with_cache(&cache.0);
    let expected = seed.module(&source, &path);
    assert!(expected.is_success());
    let store = ArtifactStore::new(cache.0.join("typed-units-v5"));
    let mut changed = 0;
    for path in cache_files(&cache, "artifacts") {
        let bytes = fs::read(path).unwrap();
        let mut record: StoreManifest = sema::artifact_store::deserialize(&bytes[40..]).unwrap();
        if record.edges.pop().is_none() {
            record
                .edges
                .push((record.coverage[0].clone(), vec!["missing".into()]));
        }
        store.publish(&record).unwrap();
        changed += 1;
    }
    assert!(changed > 0);
    let mut checked = Database::with_cache(&cache.0);
    assert_eq!(checked.module(&source, &path), expected);
    assert_eq!(checked.stats().environment_hits, 0);
    assert_eq!(checked.stats().checked_steps, seed.stats().checked_steps);
}

#[test]
fn swapping_inherited_math_macro_precedence_invalidates_the_external_child() {
    let cache = Cache::new();
    let parent = "/virtual/app/src/Priority.ref";
    let first = r"\math-macro earlier($left, \+, $right) := keep_a $left $right;";
    let second = r"\math-macro later($left, \+, $right) := keep_b $left $right;";
    let source = |x, y| {
        format!(
            r"\definition keep_a: A -> A -> A := \fun (left: A) => \fun (right: A) => left;
          \definition keep_b: A -> A -> B := \fun (left: A) => \fun (right: A) => b;
          {x}
          {y}
          \module Child;"
        )
    };
    let snapshot = project("app")
        .with_file(
            "/virtual/app/src/root.ref",
            r"\module Priority(A: \Set(0), B: \Set(0), a: A, b: B);",
        )
        .with_file(parent, source(first, second))
        .with_file(
            "/virtual/app/src/Priority/Child.ref",
            r"\definition selected: A := \(a + a \);",
        );
    let child = ["app".into(), "Priority".into(), "Child".into()];
    let seed = Database::with_cache(&cache.0).module(&snapshot, &child);
    assert!(seed.is_success(), "{seed:?}");
    let edited = snapshot.with_file(parent, source(second, first));
    let warm = Database::with_cache(&cache.0).module(&edited, &child);
    let cold = Database::new().module(&edited, &child);
    assert!(!cold.is_success(), "{cold:?}");
    assert_eq!(warm, cold);
}

#[test]
fn named_package_builds_complete_artifacts_and_root_only_stays_partial() {
    let cache = Cache::new();
    let mut workspace = SourceSnapshot::new("/virtual");
    let source = project("app");
    for (path, file) in source.files() {
        workspace.insert(path, file.text.clone());
    }
    workspace.insert(
        "/virtual/ref.toml",
        "[workspace]\npackages=['app','broken']",
    );
    workspace.insert("/virtual/broken/ref.toml", "[package]\nname='broken'");
    workspace.insert(
        "/virtual/broken/src/root.ref",
        r"\module Bad { \definition bad: \Prop := \Set; }",
    );
    let path = ["app".into()];
    let mut db = Database::with_cache(&cache.0);
    let only = CheckOptions {
        module_only: true,
        ..Default::default()
    };
    let partial = db.module_with_options(&workspace, &path, &only);
    assert!(partial.is_success(), "{partial:?}");
    assert_eq!(db.stats().package_writes, 1);
    let build = db.module_with_options(&workspace, &path, &Default::default());
    assert!(build.is_success(), "{build:?}");
    assert!(build.modules.iter().all(|m| m.path[0] != "broken"));
    assert_eq!(db.stats().package_writes, 1);
    let mut reopened = Database::with_cache(&cache.0);
    assert_eq!(
        reopened.module_with_options(&workspace, &path, &Default::default()),
        build
    );
    assert_eq!(reopened.stats().checked_steps, 0);
    assert_eq!(reopened.stats().package_hits, 2);
    assert!(!reopened.check(&workspace).is_success());
}

#[test]
fn undeclared_dependency_only_rejects_the_affected_scope() {
    let source = project("app").with_file(
        "/virtual/app/src/root.ref",
        r"\module Good { \definition id[A: \Prop][a: A]: A := a; }
          \module Spare { \import { missing.M[] \as unavailable }; }",
    );
    let cache = Cache::new();
    for _ in 0..2 {
        let mut db = Database::with_cache(&cache.0);
        assert!(
            db.module(&source, &["app".into(), "Good".into()])
                .is_success()
        );
        let bad = db.module(&source, &["app".into(), "Spare".into()]);
        assert!(!bad.is_success());
        assert!(bad.diagnostics.iter().any(|diagnostic| {
            diagnostic
                .message
                .contains("undeclared package dependency missing")
        }));
        assert!(!db.check(&source).is_success());
    }
}

#[test]
fn only_a_package_manifest_can_supply_a_prerequisite() {
    use sema::artifact_store::{ArtifactStore, StoreManifest, UnitRole};

    let cache = Cache::new();
    let snapshot = sibling_project();
    let path = ["app".into(), "Left".into()];
    let expected = Database::with_cache(&cache.0).module(&snapshot, &path);
    assert!(expected.is_success(), "{expected:?}");
    let root = cache.0.join("typed-units-v5");
    let store = ArtifactStore::new(root);
    let mut certificate = cache_files(&cache, "artifacts")
        .into_iter()
        .find_map(|file| {
            let bytes = fs::read(file).unwrap();
            let manifest: StoreManifest = sema::artifact_store::deserialize(&bytes[40..]).unwrap();
            (manifest.role == UnitRole::Package).then_some(manifest)
        })
        .unwrap();
    for role in [UnitRole::BuildProgress, UnitRole::CheckedScope] {
        certificate.role = role;
        store.publish(&certificate).unwrap();
        let mut rebuilt = Database::with_cache(&cache.0);
        assert_eq!(rebuilt.module(&snapshot, &path), expected);
        assert_eq!(rebuilt.stats().package_hits, 0);
        assert_eq!(rebuilt.stats().package_writes, 1);
        assert!(rebuilt.stats().scope_hits > 0);
    }
}
