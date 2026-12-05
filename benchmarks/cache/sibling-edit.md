# Independent sibling edit

Run this fixture without any external libraries:

```sh
cargo build -p cli --release --locked
python3 benchmarks/bench.py cache --scenario sibling-edit --binary target/release/cli \
  --output /tmp/ref-type-sibling-edit.json
jq -r '.measurements[] |
  [.case, .seconds, .cache_bytes, (.checker.checked_modules | map(join(".")) | join(", "))]
  | @tsv' /tmp/ref-type-sibling-edit.json
```

The fixture checks the entire generated package `app`. Its two external modules,
`Left` and `Right`, are declared in that order and share only a dependency on
`dep.Core`. Neither sibling imports the other. The two sequences edit different
siblings, so the edited module is either first or last among the siblings in
the root file.

Each sequence checks from an empty persistent cache, repeats unchanged as a
warm control, then renames one bound parameter and its use in just the selected
file. All phases use the same source path, and the two sequences use separate
fresh caches. Verified coverage must include both siblings.

Compare `checker.checked_modules` between cold, warm, and edit, not just
`checker.storage.result_hits`: a hit can coexist with a module being checked.
With the earlier fixture spelling and CLI v0.1.2, the cold runs check five modules and the unchanged runs check
none. Both edits check `app`, `app.Left`, and `app.Right` but do not check
`dep` or `dep.Core` again. This is a baseline observation, not a required
number of rechecks. The fixture is deliberately small, so the list of checked
modules is more informative than wall-clock time.
