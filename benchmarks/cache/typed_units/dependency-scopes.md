# Independent dependency scopes

This report records the independent-unit design and measurements at checker commit `71ae50109099ed16d83ad65ca5065d5339df965a`, before ordered imports.

A focused check can finish checking a dependency long before it finishes the consumer. The checker now publishes a reusable typed artifact at each verified external source closure. This also works on a first check with an empty cache. No checkpoint interval or cache-mode flag is required.

For example, checking `B.Proof` can publish `A.Outer.Family.Inner` before assembling `B`'s environment. The artifact represents the parameterized source module with its enclosing parameters. A second consumer can choose a different alias or outer argument. Its applications, including the module arguments and resulting types, still go through the checker. A complete external package has priority when available. Only a successful whole-package build publishes a complete package artifact.

## Identity and validation

A provider record is addressed by the provider package instance and the source path or set of mutually dependent paths. The resolver supplies the dependency edges. The checker includes ancestor scopes and verifies the resulting closure. Source paths with the same closure share a record. The lookup address does not include the consumer package, alias, argument values, or requested target.

The validity check covers the checker revision, settings, provider manifest, ordered visible headers and parameters, source identities and positions, covered source bodies, resolved edges and declared external dependency build identities. The artifact header binds the checked environment to its receipt and the semantic identities of imported state. Import resolves the current source and matches its declaration sites before relocating verified definitions. Lookup failures, invalid objects and incompatible imports lead to fresh checking. The report exposes independent imports, publications and assembly fallbacks in `checking.scope_hits`, `scope_writes` and `scope_fallbacks`.

A scope contains a closed checked kernel environment relative to its external inputs. Several compatible scopes can supply the same run, including overlapping dependencies. The consumer environment is a separate derivative record. The native store aligns wire numbering with an already verified prerequisite where possible and compresses repeated bytes against immutable prerequisite objects when it saves space. Each resolver or environment can reference at most four dictionary ancestors. An individual dictionary uses at most 8 MiB. A manifest pins every referenced object independently of older manifests. Publication installs the manifest atomically after the objects exist. Import checks the object digests, decoded lengths and resolver/environment pairing.

The format lives under `typed-units-v2/`. The first check rebuilds its inputs and leaves earlier directories intact.

## Reproduction

To reproduce the historical measurements below, build the release binary and run the harnesses from checker commit `71ae50109099ed16d83ad65ca5065d5339df965a`. The current fan-out generator uses ordered imports and requires two CLIs that accept that syntax. Use a fresh disposable libraries checkout at `8606c3c99e709a27ef60b1b6de4abfe0db60ca7e`. Each output directory in the commands below must be new. The fan-out comparison uses the official Linux x86-64 v0.1.4 binary as its baseline. The checker branch started at `07efab5c443ff3dd12e075e4f18ba252aa2676a7`.

```sh
cargo build -p cli --release --locked
python3 benchmarks/cache/typed_units/interrupted.py target/release/cli "$LIBS_CHECKOUT" "$OUT/recovery"
python3 benchmarks/cache/typed_units/fanout.py "$OFFICIAL_V014_CLI" target/release/cli "$OUT/fanout"
cargo test -p cli --test implementation interrupted_focus_publishes_generic_dependencies_for_a_second_process
cargo test -p sema --test partial_artifacts
```

The interruption harness runs the pinned libraries' own `scripts/check.py run --scope changed --package category --module category.Natural.Whiskering.Context.Laws --module-only`. Calibration determines the later consumer manifest lookup. A separate empty cache starts the interruption trial. A FIFO blocks that lookup, and the harness sends SIGINT to the driver as soon as the worker opens the FIFO. It checks the interrupted outcome and the committed std manifests, then launches a new driver process with the same cache. The restarted and fully warm checks must return identical stdout and verified paths to the uninterrupted cold run. The regression uses filesystem synchronization with the ordinary CLI.

The CLI integration test also checks two different consumers of one parameterized nested module, an independently reusable sibling, a changed captured binding, orphaned objects and unpublished temporary manifests. The semantic tests change a transitive package definition and swap two matching macros in a parameterized parent. Each invalid edit must be rejected with the same diagnostics as a cold check.

## Measured results

These are single Linux x86-64 release runs. Wall time covers the entire driver or CLI invocation. The checker report supplies worker time, worker peak RSS and resolver/environment I/O. Cache size is the sum of retained file lengths. Fresh steps count actual checking work (`checking.checked_steps`). Scope imports count successfully joined independent records.

| Pinned category check | Wall s | Worker s | Peak KiB | Fresh steps / modules | Scope imports / writes | Typed read / write bytes | Cache bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Cold | 2.191 | 0.800 | 119,096 | 88 / 11 | 0 / 3 | 0 / 247,918 | 250,341 |
| Restart after SIGINT | 1.773 | 0.810 | 119,236 | 85 / 8 | 1 / 0 | 69,035 / 178,883 | 250,341 |
| Next warm run | 1.630 | 0.636 | 197,880 | 5 / 1 | 1 / 0 | 247,918 / 0 | 250,341 |

The interrupted run reported `interrupted` after 0.728 s. Only provider manifests existed at the barrier. The restarted checker imported the verified `std.Logic.Equality` closure, which also covers `std` and `std.Logic`. All three had zero fresh kernel checks. Fresh work remained in eight category modules. The next warm run also restored the consumer projection and checked only the requested leaf. All accepted runs had identical query output, the same 11 verified paths, zero scope fallbacks and zero full-package hits or writes. [Driver measurements](dependency-interruption.csv)

| Fan-out check | Wall s | Worker s | Peak KiB | Fresh steps / modules | Scope imports / writes | Typed read / write bytes | Cache bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| v0.1.4, first consumer B | 0.073 | 0.060 | 21,952 | 547 / 10 | 0 / 0 | 0 / 171,011 | 171,497 |
| v0.1.4, second consumer D | 0.058 | 0.053 | 21,776 | 547 / 10 | 0 / 0 | 0 / 171,125 | 343,100 |
| Candidate, first consumer B | 0.561 | 0.555 | 34,460 | 547 / 10 | 0 / 8 | 0 / 328,820 | 331,620 |
| Candidate, second consumer D | 0.126 | 0.121 | 25,508 | 15 / 2 | 6 / 0 | 326,257 / 718 | 332,560 |

Six siblings each use a common module containing 512 definitions. The second consumer composed all six independently saved scopes, with identical output and 10 verified paths. It performed 532 fewer fresh checks and wrote 718 bytes of typed objects. Cold publication increased wall time and storage. Even the second consumer took longer than v0.1.4 on these cheap proof bodies. [Fan-out measurements](dependency-fanout.csv)

## Limits

Overlapping closures can still repeat graph assembly and serialization. The 16 MiB resident-artifact threshold evicts older encoded scopes when available on disk. It does not bound the live checker, current artifact, or peak RSS. Conservative inputs include declared external build identities and visible headers, so unrelated source-position or dependency changes can cause misses. An incomplete scope is checked again. The maximal compatible closure must fit the store's 512 MiB decoded-object limit. Assembly failures use source checking and increment the fallback counter. The bounded tests do not establish recovery performance at the scale of the interrupted OrderedEuler run. WebAssembly and a full library build were outside these measurements.
