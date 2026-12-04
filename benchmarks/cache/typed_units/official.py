import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import time


REVISION = "8606c3c99e709a27ef60b1b6de4abfe0db60ca7e"
CASES = [
    ("std", "Data.List.Mapping.Composition.Prop"),
    ("category", "Natural.Whiskering.Context.Laws"),
]


def edited_body(package, source):
    if package == "std":
        return source.replace(b"(ih:", b"(inductionHypothesis:").replace(
            b"_ _ ih", b"_ _ inductionHypothesis"
        )
    old = rb"\fun (u: C.Object) => \refl(E.structure.identity (F.object (K.object u)))"
    new = rb"\fun (v: C.Object) => \refl(E.structure.identity (F.object (K.object v)))"
    return source.replace(old, new, 1)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cli", type=Path)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
    if revision != REVISION or subprocess.check_output(["git", "status", "--porcelain"], cwd=root):
        parser.error("use a clean disposable checkout of the pinned libraries")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    columns = ["case", "wall_s", "worker_s", "peak_rss_kib", "source_steps", "fresh_modules",
               "restored_modules", "verified_modules", "env_read_bytes", "env_write_bytes", "cache_bytes"]

    def run(package, scope, tag, cache, profile=False):
        stem = out / f"{package}-{tag}"
        report = stem.with_suffix(".json")
        cmd = [args.cli.resolve(), root / "libs" / package, "--module", f"{package}.{scope}",
               "--module-only", "--cache-dir", cache, "--report-json", report,
               "--no-progress", "--diagnostics", "compact"]
        env = os.environ.copy()
        if profile:
            env["REF_TYPE_PROFILE_PHASES"] = "1"
        start = time.monotonic()
        proc = subprocess.run(cmd, capture_output=True, timeout=90, env=env)
        elapsed = time.monotonic() - start
        stem.with_suffix(".out").write_bytes(proc.stdout)
        stem.with_suffix(".err").write_bytes(proc.stderr)
        proc.check_returncode()
        data = json.loads(report.read_bytes())
        assert data["outcome"] == "accepted"
        ex, storage = data["execution"], data["storage"]
        row = [stem.name, elapsed, ex["elapsed_micros"] / 1e6, ex["peak_rss_kib"],
               ex["source_steps"], len(data["checked_modules"]), data["checking"]["restored_modules"],
               len(data["verified_modules"]), storage["environment_read_bytes"],
               storage["environment_write_bytes"], sum(p.stat().st_size for p in cache.rglob("*") if p.is_file())]
        with (out / "official.csv").open("a", newline="") as stream:
            csv.writer(stream).writerow(row)
        print(*row, flush=True)
        return proc.stdout, data

    with (out / "official.csv").open("w", newline="") as stream:
        csv.writer(stream).writerow(columns)
    for package, scope in CASES:
        leaf = (root / "libs" / package / "src" / Path(*scope.split("."))).with_suffix(".ref")
        original = leaf.read_bytes()
        modified = edited_body(package, original)
        assert original != modified
        cache = out / f"{package}-seed"
        run(package, scope, "seed", cache)
        try:
            leaf.write_bytes(modified)
            for i in range(6 if package == "std" else 1):
                modes = ["warm", "cold"] if i % 2 == 0 else ["cold", "warm"]
                pair = {}
                for mode in modes:
                    dest = cache if mode == "warm" else out / f"{package}-empty-{i}"
                    pair[mode] = run(package, scope, f"{mode}-{i}", dest, profile=i == 5)
                (stdout, warm), (cold_stdout, cold) = pair["warm"], pair["cold"]
                assert stdout == cold_stdout
                assert warm["verified_modules"] == cold["verified_modules"]
                assert warm["checking"]["restored_modules"] > 0
                assert warm["checked_modules"] == [[package, *scope.split(".")]]
                assert warm["execution"]["source_steps"] < cold["execution"]["source_steps"]
        finally:
            leaf.write_bytes(original)


if __name__ == "__main__":
    main()
