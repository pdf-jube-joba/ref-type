import argparse
import csv
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("project", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    cli = {"main": args.baseline.resolve(), "units": args.candidate.resolve()}
    expected = {"app", "app.A", "app.B", "app.C", "base", "base.Prim"}

    def edit(operation):
        subprocess.run([sys.executable, Path(__file__).with_name("fixture.py"),
                        args.project, str(operation)], check=True)

    def limit():
        resource.setrlimit(resource.RLIMIT_AS, (4 * 1024**3, 4 * 1024**3))

    def run(arm, tag, cache, base=False):
        stem = args.output / f"{arm}-{tag}"
        report = stem.with_suffix(".json")
        cmd = [cli[arm], args.project / ("base" if base else "app")]
        if not base:
            cmd.extend(["--module", "app.C", "--module-only"])
        cmd.extend(["--cache-dir", cache, "--report-json", report, "--no-progress",
                    "--diagnostics", "compact", "--time-limit-seconds", "75"])
        start = time.monotonic()
        child = subprocess.run(cmd, timeout=95, preexec_fn=limit, capture_output=True)
        wall = time.monotonic() - start
        stem.with_suffix(".out").write_bytes(child.stdout)
        stem.with_suffix(".err").write_bytes(child.stderr)
        child.check_returncode()
        data = json.loads(report.read_bytes())
        assert data["outcome"] == "accepted"
        paths = {".".join(p) for p in data["verified_modules"]}
        assert paths == ({"base", "base.Prim"} if base else expected), paths
        execution, storage = data["execution"], data["storage"]
        size = sum(p.stat().st_size for p in cache.rglob("*") if p.is_file())
        row = [arm, tag, wall, execution["elapsed_micros"] / 1e6,
               execution["peak_rss_kib"], execution["source_steps"],
               data["checking"]["restored_modules"], storage["environment_read_bytes"],
               storage["environment_write_bytes"], storage["result_read_bytes"],
               storage["result_write_bytes"], size]
        with (args.output / "matched.csv").open("a", newline="") as out:
            csv.writer(out).writerow(row)
        print(*row, flush=True)
        return child.stdout

    with (args.output / "matched.csv").open("w", newline="") as out:
        csv.writer(out).writerow(["arm", "case", "wall_s", "worker_s", "rss_kib", "steps",
                                   "restored", "env_read", "env_write", "result_read",
                                   "result_write", "cache_bytes"])
    edit("init")
    for arm in cli:
        seed = args.output / f"seed-{arm}"
        run(arm, "base", seed, base=True)
        run(arm, "seed", seed)
    for trial in range(1, 6):
        results = {}
        for arm in (["main", "units"] if trial == 1 else ["units", "main"]):
            cache = args.output / f"trial-{trial}-{arm}"
            shutil.copytree(args.output / f"seed-{arm}", cache)
            for index in [1, 2]:
                edit(index)
                results[arm, index] = run(arm, f"trial-{trial}-edit-{index}", cache)
        for index in [1, 2]:
            assert results["main", index] == results["units", index]


if __name__ == "__main__":
    main()
