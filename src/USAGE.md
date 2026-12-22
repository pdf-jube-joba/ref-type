# Usage

Run commands from the repository root.

```sh
cargo run -p cli -- /path/to/package
cargo run -p cli -- /path/to/workspace
cargo run -p cli -- /path/to/package --module example.Main --diagnostics compact
```

Inputs are package or workspace directories, or `.ref` files containing a root module.
A package's entry point is `src/root.ref`; dependencies are specified in `ref.toml`.

```toml
[package]
name = "example"
[dependencies]
std = { path = "../std" }
```

A shared parent directory can define a workspace.

```toml
[workspace]
packages = ["std", "example"]
```

A workspace input checks all members and their dependencies, including the root package if `[package]` is also present.
To select one member, pass its directory as input or its package name to `--module`.
See [surface syntax](../docs/language/syntax.md#2-modules) for external modules and imports, and [libs](https://github.com/pdf-jube-joba/ref-type-libs/tree/main/libs) for library layout.

## Checking and caching

Workspace members share `refcache/` directly under the workspace, even when invoked through a source file.
Outside a workspace, caches are stored in the input directory, or the parent directory for a single file.
`--cache-dir` overrides these defaults.

| Option | Behavior |
| --- | --- |
| `--module NAME` | Check the specified module, its children, and declarations they reference |
| `--module-only` | Check the module selected by `--module` itself and its references |
| `--list-modules` | Print source module checking paths, one per line |
| `--time-limit-seconds N` | Total Linux package-checking time limit; unlimited if omitted |
| `--parse-only` | Parse sources and load external modules and packages |
| `--save-source-snapshot PATH` | Save loaded sources and their original file identities as JSON |
| `--source-snapshot PATH` | Check sources from saved JSON |
| `--no-cache` | Check the selected scope without reading or writing the persistent cache |
| `--full-check` | Recheck the selected scope and update the cache with verified results |
| `--full-check-local` | Recheck the selected scope of the entry package or each workspace package while reusing cached external dependencies |
| `--no-progress` | Hide the progress bar and timings |
| `--progress-tty` | Show progress on the controlling terminal (`/dev/tty`) separately from log output |
| `--cache-dir PATH` | Change the cache directory |
| `--cache-budget-mib N` | Disk retention budget in MiB; unlimited if omitted; artifacts in use are protected |
| `--clear-cache` | Clear the cache directory before processing |
| `--cache-stats` | Print parse, check, reuse, and save counts |
| `--report-json PATH` | Save acceptance, checking/storage statistics, worker/recovery counts, CPU time, and peak RSS/virtual memory as JSON |
| `--checkpoint-seconds N` | Enable package-build checkpoints at module boundaries after N seconds of work. Use 0 to save at every boundary. |
| `--stats` | Print raw / kernel node counts and other statistics |
| `--trace` | Perform verification and print type-checking, registration, and reduction logs |
| `--diagnostics compact` / `detailed` | Select diagnostic detail |

The JSON `execution` section distinguishes duplicate source checks (`duplicate_source_steps`), recovery replays (`replayed_source_steps`), and unsaved work (`lost_steps`).
Interruption, time-limit termination, and termination due to OS memory exhaustion or an external SIGKILL are recorded as `interrupted`, `time-limit`, and `memory-limit`, respectively.
`last_module` and `last_checkpoint` identify the position reached on abnormal exit.

Ordinary checks use typed caching by default. A directory check such as `cli path/to/package` builds the complete package and its dependencies. A complete package can then supply verified definitions to other packages. A workspace build checks all members.

Selecting a package root with `--module example` also builds that complete package and its declared dependencies. Adding `--module-only` to the package root selects just its root scope and references.

Passing `--module example.Main` selects an editing request for that module, its children and their dependencies. Add `--module-only` to exclude unrelated children. The checker first ensures that every declared prerequisite, including transitive prerequisites, has a current complete build. It imports a matching package certificate or builds the prerequisite and uses its verified definitions directly. It then checks the requested modules in the entry package. A successful editing request can save checked modules for later edits or a build of that package. Only the complete build can issue the package certificate. Use qualified paths such as `Name#2` from `--list-modules` for duplicate names.

The first check with this checker rebuilds the necessary typed state in `typed-units-v5/` under the chosen cache directory. Earlier cache directories remain on disk. The resolver and cache planner share the ordered import and use bindings at each child declaration. These bindings give the planner its initial set of source modules. Checking can discover further dependencies when resolving macro expansions, parameters and bodies. The checker includes those resolved edges when saving a verified unit. Restoring a verified dependency also reattaches the current source and opening of each unchecked child. Later checks validate the checker, settings, manifests, scope, source and dependency identities before reusing stored types. Changes to visible headers or source locations can cause conservative misses.

Version 0.2.1 stores repeated resolver anchors once and reconstructs local resolver identities when importing a typed unit. External references remain explicit. A checker change invalidates older receipts. If a matching artifact fails during import, the checker retries that package from source and can still reuse other verified packages. A second failure for the same package triggers a fresh check of the dependency group.

On Linux a supervisor monitors package workers. Ordinary builds retain completed scope artifacts. For an interruptible long build, pass `--checkpoint-seconds N` to save a verified package prefix at module boundaries. A later build with the same effective package inputs can import that prefix. After a source edit, the build can still reuse matching module units. Pending worker state from earlier cache formats is rebuilt.

A cold consumer check builds its prerequisites automatically. When a prerequisite changes, its build restores compatible checked modules, verifies the remaining work and atomically publishes a complete package manifest. A failed or interrupted prerequisite blocks the consumer. A later build can recover completed module units or a saved build prefix. In the JSON report, `checking.package_hits` counts restored package certificates and `checking.scope_hits` counts checked-unit imports while working inside a package. Verified module paths include the complete prerequisites. Query output follows the requested scope and its dependencies. Errors in any required package are reported.

A package passes once the checker has verified every source module and completed every resolved declaration. Saving the package certificate is a separate step. A size limit or cache write failure leaves the current verdict intact. The report records the failure in `checking.package_skips`, `checking.cache_write_failures`, or `storage.save_failures`, depending on where it occurred. A later process must restore a current complete certificate or rebuild the package. With `--no-cache`, fresh provider and consumer checks share the live checker and skip typed artifact encoding. Linux workers use a private temporary directory for their snapshot and report.

Live kernel expression pages remain in worker memory, so large cold builds can need more RAM than a build using the former disk spill mechanism. After worker failure, automatic recovery requires a newly saved checkpoint. An explicit time limit or user interruption ends that invocation.
The source snapshot is fixed during execution; source changes require another run.
The report's `source_steps` counts completed source-checking steps, `duplicate_source_steps` counts repeated checks within the run, and `lost_steps` counts progress beyond the checkpoint lost during recovery.
Index size, resident page size, and spill volume in `checking.session.graph` are recorded separately from OS RSS and virtual memory.

The [CLI integration tests](cli/tests/implementation.rs) cover cache publication failures and checkpoint recovery.
On a 4,096-declaration A/B workload, typed reuse reduced median edited verification time from 9.375 s to 2.698 s. The initial seed increased from 11.138 s to 12.008 s. A small std list-proof edit restored 21 modules but finished sooner in only four of five pairs. First builds and edits with little fresh work can spend more time constructing or importing artifacts than checking source. [Workloads and measurements](https://github.com/pdf-jube-joba/ref-type/blob/v0.1.4/benchmarks/cache/typed_units/design.md)

To check a saved version while continuing to edit, explicitly use a snapshot.
Saved file identities and contents fix the check without copying sources to another directory, allowing unchanged dependency caches to be reused.

```sh
mkdir -p work
cargo run -p cli -- /path/to/package --parse-only --save-source-snapshot work/source.json
cargo run -p cli -- /path/to/package --source-snapshot work/source.json --module example.Main
```

Use the same input location as when the snapshot was saved.
Diagnostics refer to saved sources; if the input JSON changes during checking, another run is required.
Normal checks continue to detect source changes during execution.

`--full-check` forces fresh verification of the requested scope. `--full-check-local` forces the entry package or workspace members while allowing reuse of verified external dependencies.
When the budget is exceeded, artifacts in use and their dependencies are protected while unused artifacts are collected.

`--cache-stats` prints query, I/O, compression, restoration, save-failure, and collection statistics.
`environment_hits` counts environment restorations, `restored_modules` counts modules skipped through restoration, and `package_hits` counts package artifact reuse.
`checkpoint_hits`, `checkpoint_writes`, and `checkpoint_skips` describe intermediate resumption; `budget_excess_bytes` reports budget excess due to data in use.
While `retained_bytes_is_upper_bound` is set, retention is a conservative cumulative value; GC updates it to the actual size.

The terminal shows progress, completion counts, the current module, elapsed time, and per-package `check` / `skip` counts.
Totals count source modules in the selected scope and dependencies, including cache-skipped modules as complete.
When redirected or logging is enabled, per-module timings go to stderr; `--progress-tty` can also show progress on the controlling terminal.
Each module's time includes its own parsing, expansion, checking, and saving; children and dependencies are counted separately.
`shared = total - sum of module times` includes shared preparation, checkpointing, cleanup, and similar work.
`total` measures CLI processing time, excluding Cargo build and startup time.

## Diagnostics and profiling

Diagnostics and logs go to stderr; query results go to stdout.
Diagnostics show locations, local contexts, required types, and constraints; `#0` denotes the innermost binding.
`_` is an inference hole, names such as `_0` share a hole within a declaration, and `?` is an inspection goal that returns failure even when solved.
Compact diagnostics stop at the first error.

```sh
RUST_LOG=ref_type::typing=debug cargo run -p cli -- /path/to/package --full-check
RUST_LOG=ref_type::reduction=trace cargo run -p cli -- /path/to/package --full-check
REF_TYPE_PROFILE_DECLARATIONS=1 cargo run -p cli -- /path/to/package --no-cache
```

`RUST_LOG` overrides the default `--trace` filter.

| Environment variable | Measurement |
| --- | --- |
| `REF_TYPE_PROFILE_DECLARATIONS` | Declaration checking time |
| `REF_TYPE_PROFILE_LOCAL_DEFINITIONS` | Local definition checking time |
| `REF_TYPE_PROFILE_LOWERING` | Kernel definition conversion and registration time |
| `REF_TYPE_PROFILE_CONVERSION=1` | Comparison counts, inputs, and current terms for long-running type-convertibility checks |
| `REF_TYPE_PROFILE_PHASES=1` | Time and RSS for each phase |
| `REF_TYPE_PROFILE_STORAGE=1` | Retention and I/O for checking steps, declaration cells, substitution tables, and expression pages |
| `REF_TYPE_GRAPH_RESIDENT_MIB=N` | Expression-page budget for embedders that supply a graph store. The CLI keeps live pages in memory. |
| `REF_TYPE_PROFILE_MODULES=1` | Module loading, instantiation, and recovery |
| `REF_TYPE_PROFILE_PROGRESS=1` | Live phases, module start/completion, completion counts, and elapsed seconds |
| `REF_TYPE_PROFILE_NAMESPACES=1` | Import namespace and ID mapping counts |
| `REF_TYPE_DEBUG_HIR_IMPORTS=1` | Module IDs, arguments, and instantiation mappings before and after imports |
| `REF_TYPE_PROFILE_DIAGNOSTICS=1` | Diagnostic generation/display time and RSS |
| `REF_TYPE_PROFILE_ENVIRONMENTS=1` | Checkpoint keys, restoration positions, and saved sizes |
| `REF_TYPE_PROFILE_COSTS=1` | Inclusive/exclusive timings and cache statistics for nested operations |
| `REF_TYPE_PROFILE_COSTS_PROGRESS_MS=15000` | Progress reporting interval during cost profiling |

For the first three variables, `1` selects all entries; a name substring narrows the selection.
`REF_TYPE_COMPACT_DIAGNOSTICS=1` also selects compact diagnostics, but CLI settings take precedence.
`REF_TYPE_PROFILE_COSTS` can also filter by prefixes such as `resolve.,namespace.,kernel.`.
`inclusive_us` includes children; `exclusive_us` subtracts measured child time.
Compare recursive work using `cost_group` exclusive time.

`resolve.total` / `resolve.package` measure name resolution and expansion; `namespace.*` measures instantiation and reuse decisions.
`namespace.translation-failed.*` counts conversion failures during comparison; the first cause appears as `translation-failure sample=...`.
`query.environment-plan` measures checkpoint-key construction from checking order and dependency information.

In progress logs, `event=start` marks the start; `completed` and `package_completed` are completion counts.
The `module_seconds` value for `event=complete` is an intermediate cumulative value, unlike final totals that include end-of-run analysis collection and saving.
Checkpoint saves emit `event=checkpoint-saved`.

Use [benchmarks](../benchmarks/README.md) for detailed profiling, resource limits, and interrupted-log analysis.

```sh
cargo build -p cli --locked
REF_TYPE_PROFILE_PROGRESS=1 REF_TYPE_PROFILE_DECLARATIONS=1 \
  python3 benchmarks/bench.py run /path/to/package \
  --cache-mode cold --seconds 180 --progress-seconds 15 \
  --output benchmarks/runs/check/report.json
```

`--cache-mode cold` creates an empty dedicated cache and includes persistence in the measurement.
Peak RSS is the maximum for an individual process, including descendants.

## Implementation tests

```sh
cargo build -p cli --locked
python3 tests/run.py
python3 -m unittest discover -s tests -v
python3 -m unittest discover -s benchmarks -v
cargo test --workspace --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
```

The [acceptance tests](../tests/README.md) check Markdown sources and edit sequences for acceptance or rejection through exit codes.
See [implementation dependencies](README.md) for crate responsibilities.
Add `--offline` to Cargo commands if dependencies have already been downloaded.
