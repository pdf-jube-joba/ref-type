import argparse
import csv
import errno
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

REVISION = "8606c3c99e709a27ef60b1b6de4abfe0db60ca7e"
SCOPE = "category.Natural.Whiskering.Context.Laws"


def interrupt_at_lookup(process, fifo):
    deadline = time.monotonic() + 60
    while process.poll() is None and time.monotonic() < deadline:
        try:
            writer = os.open(fifo, os.O_WRONLY | os.O_NONBLOCK)
        except OSError as error:
            if error.errno != errno.ENXIO:
                raise
            time.sleep(0.01)
            continue
        try:
            process.send_signal(signal.SIGINT)
            assert process.wait(timeout=20) != 0
        finally:
            os.close(writer)
        return
    raise RuntimeError("driver did not reach the consumer dependency lookup")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("cli", type=Path)
    parser.add_argument("checkout", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    root = args.checkout.resolve()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
    cache = root / "libs/refcache"
    if (revision != REVISION or os.path.lexists(cache)
            or subprocess.check_output(["git", "status", "--porcelain"], cwd=root)):
        parser.error("use a fresh disposable checkout of the pinned libraries")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    seed, resume = out / "seed-cache", out / "resume-cache"
    seed.mkdir()
    resume.mkdir()
    cache.symlink_to(seed, target_is_directory=True)
    command = [sys.executable, "scripts/check.py", "run", "--scope", "changed", "--package",
               "category", "--module", SCOPE, "--module-only", "--checker", args.cli.resolve(),
               "--time-limit-seconds", "90", "--json"]
    columns = ["run", "driver_s", "worker_s", "peak_kib", "fresh_steps", "fresh_modules",
               "scope_hits", "scope_writes", "read_bytes", "write_bytes", "cache_bytes"]
    rows = []

    def run(name, fifo=None):
        summary = out / f"{name}.json"
        start = time.monotonic()
        with summary.open("wb") as stdout, (out / f"{name}.log").open("wb") as stderr:
            with subprocess.Popen(command, cwd=root, stdout=stdout, stderr=stderr) as process:
                try:
                    if fifo is not None:
                        interrupt_at_lookup(process, fifo)
                    elif process.wait(timeout=105) != 0:
                        raise RuntimeError(f"driver failed, see {summary}")
                finally:
                    if process.poll() is None:
                        process.terminate()
                        process.wait(timeout=20)
        elapsed = time.monotonic() - start
        result = json.loads(summary.read_bytes())
        if fifo is not None:
            assert result["outcome"] == "interrupted", result
            return
        assert result["outcome"] == "accepted", result
        attempt, = json.loads(Path(result["report"]).read_bytes())["jobs"][0]["attempts"]
        report = json.loads(Path(attempt["report"]).read_bytes())
        (out / f"{name}-checker.json").write_text(json.dumps(report, indent=2))
        ex, stats, io = (report[k] for k in ("execution", "checking", "storage"))
        assert stats["scope_fallbacks"] == stats["package_writes"] == stats["package_hits"] == 0
        rows.append([name, round(elapsed, 3), ex["elapsed_micros"] / 1e6, ex["peak_rss_kib"],
                     stats["checked_steps"], len(report["checked_modules"]), stats["scope_hits"],
                     stats["scope_writes"], io["environment_read_bytes"], io["environment_write_bytes"],
                     sum(p.stat().st_size for p in cache.rglob("*") if p.is_file())])
        return report, Path(attempt["log"]).with_suffix(".stdout").read_bytes()

    cold, expected = run("cold")
    records = Path("typed-units-v2/artifacts")
    consumer, = (p.relative_to(seed) for p in (seed / records).rglob("*.manifest")
                 if b"Whiskering" in p.read_bytes()[40:])
    assert cold["checking"]["scope_writes"] > 0
    cache.unlink()
    cache.symlink_to(resume, target_is_directory=True)
    fifo = resume / consumer
    fifo.parent.mkdir(parents=True)
    os.mkfifo(fifo)
    try:
        run("interrupted", fifo)
    finally:
        fifo.unlink()
    committed = list((resume / records).rglob("*.manifest"))
    assert committed and all(b"category" not in p.read_bytes()[40:] for p in committed)
    assert any(b"Equality" in p.read_bytes()[40:] for p in committed)
    for name in ("restarted", "warm"):
        report, stdout = run(name)
        assert stdout == expected and report["verified_modules"] == cold["verified_modules"]
        assert all(path[0] != "std" for path in report["checked_modules"])
        assert report["checking"]["scope_hits"] and report["checking"]["checked_steps"] < cold["checking"]["checked_steps"]
        assert report["storage"]["environment_read_bytes"] > 0
    cache.unlink()
    with (out / "matched.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(columns)
        writer.writerows(rows)
    print((out / "matched.csv").read_text(), end="")


if __name__ == "__main__":
    main()
