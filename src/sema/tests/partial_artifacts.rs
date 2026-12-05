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
            "ref-partial-artifacts-{}-{}",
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
fn snapshot() -> SourceSnapshot {
    let mut snapshot = SourceSnapshot::new("/partial/app");
    snapshot.insert(
        "/partial/app/ref.toml",
        "[package]\nname='app'\n[dependencies]\nbase={path='../base'}\n",
    );
    snapshot.insert("/partial/app/src/root.ref",r"\module Main { \import { base.Left[] \as L, base.Right[] \as R, base.Common[] \as B }; \definition left: @B.Unit := @L.value; \definition right: @B.Unit := @R.value; \infer right; }");
    snapshot.insert("/partial/base/ref.toml", "[package]\nname='base'\n");
    snapshot.insert("/partial/base/src/root.ref",r"\module Common { \inductive Unit: \Set := | unit: Unit; } \module Left { \import { @Common[] \as C }; \definition value: @C.Unit := @C.Unit::unit; } \module Right { \import { @Common[] \as C }; \definition value: @C.Unit := @C.Unit::unit; }");
    snapshot
}
#[test]
fn overlapping_projections_verify_the_union_before_building_a_package() {
    for order in [["Left", "Right"], ["Right", "Left"]] {
        let cache = Cache::new();
        let snapshot = snapshot();
        for name in order {
            let mut database = Database::with_cache(&cache.0);
            let result = database.module_with_options(
                &snapshot,
                &["base".into(), name.into()],
                &CheckOptions::default(),
            );
            assert!(result.is_success(), "{name}: {result:?}");
            assert_eq!(database.stats().package_writes, 0);
            assert!(result.modules.iter().all(|module| module.path.len() == 1
                || module.path[1] == name
                || module.path[1] == "Common"));
        }
        let mut union = Database::with_cache(&cache.0);
        let combined =
            union.module_with_options(&snapshot, &["base".into()], &CheckOptions::default());
        assert!(combined.is_success(), "{combined:?}");
        assert!(union.stats().scope_hits > 0);
        assert_eq!(union.stats().package_writes, 1);
        let mut consumer = Database::with_cache(&cache.0);
        let result = consumer.check(&snapshot);
        assert!(result.is_success(), "{result:?}");
        assert_eq!(
            result,
            Database::new().check_with_options(
                &snapshot,
                &CheckOptions {
                    collect_statistics: true,
                    ..Default::default()
                }
            )
        );
        assert_eq!(consumer.stats().package_hits, 1);
        assert_eq!(consumer.stats().package_writes, 1);
        let mut warm = Database::with_cache(&cache.0);
        assert_eq!(warm.check(&snapshot), result);
        assert_eq!(warm.stats().checked_modules, 0);
    }
}

#[test]
fn changed_macro_order_in_provider_rejects_unchanged_consumer_and_generic_child() {
    let cache = Cache::new();
    let mut snapshot = SourceSnapshot::new("/precedence/app");
    snapshot.insert(
        "/precedence/app/ref.toml",
        "[package]\nname='app'\n[dependencies]\nbase={path='../base'}",
    );
    snapshot.insert("/precedence/base/ref.toml", "[package]\nname='base'");
    snapshot.insert(
        "/precedence/base/src/root.ref",
        r"\module Priority(A: \Set(0), B: \Set(0), a: A, b: B);",
    );
    let first = r"\math-macro first($left, \+, $right) := keep_a $left $right;";
    let second = r"\math-macro other($left, \+, $right) := keep_b $left $right;";
    let parent = |x, y| {
        format!(
            r"\definition keep_a: A -> A -> A := \fun (l: A) => \fun (r: A) => l;
            \definition keep_b: A -> A -> B := \fun (l: A) => \fun (r: A) => b;
            {x} {y} \module Child;"
        )
    };
    let filename = "/precedence/base/src/Priority.ref";
    snapshot.insert(filename, parent(first, second));
    snapshot.insert(
        "/precedence/base/src/Priority/Child.ref",
        r"\definition chosen: A := \(a + a \);",
    );
    snapshot.insert(
        "/precedence/app/src/root.ref",
        r"\module Proof(A: \Set(0), B: \Set(0), a: A, b: B) {
        \import { base.Priority[A := A, B := B, a := a, b := b].Child[] \as C };
        \definition valid: A := @C.chosen; \infer valid;
    }",
    );
    let path = ["app".into(), "Proof".into()];
    let mut seed = Database::with_cache(&cache.0);
    let initial = seed.module(&snapshot, &path);
    assert!(initial.is_success(), "{initial:?}");
    assert!(seed.stats().scope_writes >= 2);
    let mut reopened = Database::with_cache(&cache.0);
    assert_eq!(initial, reopened.module(&snapshot, &path));
    assert_eq!(reopened.stats().package_hits, 1);
    let reordered = snapshot.with_file(filename, parent(second, first));
    let mut warm = Database::with_cache(&cache.0);
    let rejected = warm.module(&reordered, &path);
    let cold = Database::new().module(&reordered, &path);
    assert!(!cold.is_success());
    assert_eq!(rejected.diagnostics, cold.diagnostics);
    assert_eq!(rejected.modules, cold.modules);
    assert_eq!(warm.stats().package_writes, 0);
}

#[test]
fn a_transitive_package_edit_invalidates_the_generic_provider() {
    let cache = Cache::new();
    let mut source = SourceSnapshot::new("/chain/app");
    source.insert(
        "/chain/app/ref.toml",
        "[package]\nname='app'\n[dependencies]\nprovider={path='../provider'}",
    );
    source.insert(
        "/chain/provider/ref.toml",
        "[package]\nname='provider'\n[dependencies]\norigin={path='../origin'}",
    );
    source.insert("/chain/origin/ref.toml", "[package]\nname='origin'");
    let filename = "/chain/origin/src/root.ref";
    let definitions = r"\module Source { \inductive Two: \Set := | a: Two | b: Two;
        \definition chosen: Two := Two::a; }";
    source.insert(filename, definitions);
    source.insert(
        "/chain/provider/src/root.ref",
        r"\module Interface { \import { origin.Source[] \as S };
        \module Generic(P: \Prop) {
            \definition witness: @S.chosen = @S.Two::a := \refl(@S.Two::a);
        } }",
    );
    source.insert(
        "/chain/app/src/root.ref",
        r"\module Proof(P: \Prop) {
        \import { provider.Interface[].Generic[P := P] \as G }; \infer @G.witness; }",
    );
    let path = ["app".into(), "Proof".into()];
    let mut seed = Database::with_cache(&cache.0);
    let initial = seed.module(&source, &path);
    assert!(initial.is_success(), "{initial:?}");
    assert_eq!(seed.stats().scope_fallbacks, 0);
    let mut warm = Database::with_cache(&cache.0);
    assert_eq!(initial, warm.module(&source, &path));
    assert_eq!(warm.stats().package_hits, 2);
    let changed = source.with_file(filename, definitions.replace(":= Two::a;", ":= Two::b;"));
    let rejected = Database::with_cache(&cache.0).module(&changed, &path);
    let fresh = Cache::new();
    let cold = Database::with_cache(&fresh.0).module(&changed, &path);
    let forced = Database::new().module_with_options(
        &changed,
        &path,
        &CheckOptions {
            force: true,
            ..Default::default()
        },
    );
    assert!(!cold.is_success());
    assert_eq!(rejected.diagnostics, cold.diagnostics);
    assert_eq!(rejected.modules, cold.modules);
    assert_eq!(rejected.diagnostics, forced.diagnostics);
}
