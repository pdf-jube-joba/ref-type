# Complete package builds on a four-package proof chain

The check requests `double_complexes.NonnegativeChain.Over.ProjectiveResolution` through the library driver. The checker must verify the three complete prerequisite packages before accepting the focused consumer. The baseline is commit `33c229042dda2db460e926ba46b7d9cc9e77c397`. The candidate uses each verified provider directly in the same checker and saves a certificate for future processes when possible.

## Inputs and reproduction

The fixture reads `ref-type-libs` at `8606c3c99e709a27ef60b1b6de4abfe0db60ca7e`. It migrates the opening imports of a bounded slice and runs the driver from that revision. The chain consists of `std` (39 module paths), `algebra` (4), `module_theory` (5), and the focused consumer in `double_complexes` (4). The 50 source files total 111,225 bytes. The standard library includes the natural-number arithmetic, division, and GCD proofs. Queries in the consumer exercise the dependent carrier projections described in the [library smoke](library-slice.md).

Build each binary from its own checkout with the same compiler and settings. Set `BEFORE` and `AFTER` to absolute paths to those binaries. The destination passed to the harness must be new.

```sh
CARGO_PROFILE_RELEASE_DEBUG=0 CARGO_PROFILE_RELEASE_LTO=off CARGO_INCREMENTAL=0 \
  cargo build --release --locked -p cli
python3 benchmarks/ordered_imports/package_chain.py /path/to/ref-type-libs \
  /tmp/ref-type-package-chain "$BEFORE" "$AFTER" "$AFTER" "$BEFORE" "$BEFORE" "$AFTER" > runs.jsonl
```

The measured release binaries had SHA-256 digests `0ce97569ca4d34cf00415ed0c0a4044fa8cf92729ea508694de1e9986132cc9a` (baseline) and `a163bcf6df6e5cea5034d315d449b94c2d16b8723de1c2724b1c931437e770b0` (candidate).

Each arm starts from an empty typed cache at the same source path. The driver runs the focused check cold, reruns it unchanged, then reruns after renaming the consumer's law-provider alias in its opening and uses. Immediately after each cold run a separate process runs the same CLI command and snapshot with `--no-cache`. The harness compares exact verified paths and query stdout across all 24 successful processes. Driver jobs have a 90-second time limit and the outer harness allows 120 seconds per driver invocation and 100 seconds for the direct CLI. All runs finished within these limits.

## Measurements

Three pairs ran on one Linux x86-64 AMD EPYC 9V74 worker with a four-CPU quota, 16 GiB memory limit, and rustc 1.100.0. Each reported number is the median of three runs. Wall time includes driver enumeration and validation for the cached rows. The no-cache row measures the direct CLI. Its disk total is the cache left by the preceding cold run. The no-cache command performs zero typed reads or writes. Check time is the reported verification interval and peak RSS is the maximum for its worker. [Individual runs and byte counts](package-chain.csv)

| Check | Revision | Wall (s) | Check (s) | Peak RSS (KiB) | Typed read (bytes) | Typed written (bytes) | Cache on disk (bytes) |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| cold | baseline | 5.086 | 4.240 | 60,892 | 0 | 2,096,048 | 2,149,192 |
| cold | candidate | 4.646 | 3.766 | 59,524 | 0 | 2,380,085 | 2,432,390 |
| warm | baseline | 1.426 | 0.621 | 53,192 | 796,315 | 0 | 2,149,192 |
| warm | candidate | 1.018 | 0.331 | 52,944 | 792,316 | 0 | 2,432,390 |
| edit | baseline | 1.218 | 0.503 | 55,956 | 747,820 | 41,835 | 2,191,027 |
| edit | candidate | 1.219 | 0.467 | 55,768 | 743,816 | 41,839 | 2,474,229 |
| no-cache | baseline | 0.946 | 0.931 | 58,016 | 0 | 0 | 2,149,192 |
| no-cache | candidate | 0.455 | 0.438 | 57,268 | 0 | 0 | 2,432,390 |

Every run verified the same 52 module paths and printed the same 2,206 bytes for the two queries (SHA-256 `62e39b277d475ffbb8baf82b8f904b979113bb1696716edf5a8bbeb5d7dc063c`). Cold and no-cache checks each performed 504 fresh declaration steps. The warm check restored all 52 modules with three package hits and one local scope hit. After the alias edit, both binaries restored 51 modules and checked 26 steps in the consumer. The checker reported zero scope fallbacks throughout.

A separate phase trace of the same no-cache command showed that the baseline exported and imported three provider artifacts and serialized the checker five times. The candidate recorded zero occurrences of all three operations. A complete no-cache build of the terminal `std` package also retained all 395 fresh steps and 39 verified paths while eliminating its one terminal artifact export.

The cold cached build pays for producing reusable scope and package artifacts alongside full prerequisite verification. The no-cache control covers those same prerequisites from source and can skip persistence. The cold and no-cache timing difference includes scope assembly, encoding and storage together. The candidate wrote 284,037 additional typed bytes on the cold run (13.6%). Both warm runs wrote zero bytes. These measurements cover a migrated proof slice. They do not establish resource requirements for a full library build or C07.
