import argparse
import csv
import json
from pathlib import Path
import subprocess
import time


def generate(root):
    def write(filename, contents):
        path = root / filename
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents + "\n")

    write("A/ref.toml", "[package]\nname='A'")
    sides = [f"Side{i}" for i in range(6)]
    write("A/src/root.ref", " ".join(rf"\module {name};" for name in ["Shared", *sides]))
    write("A/src/Shared.ref", "\n".join(
        rf"\definition id{i}[T: \Prop][t: T]: T := t;" for i in range(512)))
    for i, name in enumerate(sides):
        write(f"A/src/{name}.ref", rf"\import {{ @Shared[] \as S }}; "
              rf"\definition f[T: \Prop][t: T]: T := @S.id{i} T t;")
    for consumer in ["B", "D"]:
        write(f"{consumer}/ref.toml",
              f"[package]\nname='{consumer}'\n[dependencies]\nA={{path='../A'}}")
        write(f"{consumer}/src/root.ref", r"\module Proof;")
        imports = ", ".join(rf"A.{name}[] \as S{i}" for i, name in enumerate(sides))
        laws = [rf"\definition law{i}[T: \Prop][t: T]: T := @S{i}.f T t;"
                for i in range(len(sides))]
        write(f"{consumer}/src/Proof.ref", "\n".join([rf"\import {{ {imports} }};", *laws, r"\infer law0;"]))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=False)
    project = out / "project"
    generate(project)
    observations = {}
    with (out / "matched.csv").open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["arm", "consumer", "wall_s", "worker_s", "peak_kib", "fresh_steps",
                         "fresh_modules", "scope_hits", "scope_writes", "read_bytes", "write_bytes",
                         "cache_bytes"])
        for arm, cli in [("baseline", args.baseline), ("candidate", args.candidate)]:
            cache = out / arm
            for consumer in ["B", "D"]:
                stem = out / f"{arm}-{consumer}"
                report = stem.with_suffix(".json")
                start = time.monotonic()
                run = subprocess.run([cli.resolve(), project / consumer, "--module", f"{consumer}.Proof",
                                      "--module-only", "--cache-dir", cache, "--no-progress",
                                      "--report-json", report, "--time-limit-seconds", "75"],
                                     capture_output=True, timeout=90)
                wall = time.monotonic() - start
                stem.with_suffix(".out").write_bytes(run.stdout)
                stem.with_suffix(".err").write_bytes(run.stderr)
                run.check_returncode()
                result = json.loads(report.read_bytes())
                assert result["outcome"] == "accepted"
                observation = (run.stdout, result["verified_modules"])
                if consumer in observations:
                    assert observations[consumer] == observation
                observations[consumer] = observation
                stats, ex, io = (result[k] for k in ("checking", "execution", "storage"))
                if arm == "candidate":
                    assert stats["scope_fallbacks"] == stats["package_writes"] == 0
                    if consumer == "D":
                        assert stats["scope_hits"] == 6
                        assert all(path[0] != "A" for path in result["checked_modules"])
                writer.writerow([arm, consumer, round(wall, 3), ex["elapsed_micros"] / 1e6,
                                 ex["peak_rss_kib"], stats["checked_steps"], len(result["checked_modules"]),
                                 stats.get("scope_hits", 0), stats.get("scope_writes", 0),
                                 io["environment_read_bytes"], io["environment_write_bytes"],
                                 sum(f.stat().st_size for f in cache.rglob("*") if f.is_file())])
    print((out / "matched.csv").read_text(), end="")


if __name__ == "__main__":
    main()
