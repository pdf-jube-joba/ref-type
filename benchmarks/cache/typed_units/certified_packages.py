import argparse
import json
from pathlib import Path
import subprocess

from fanout import generate


def measure(checker, project, cache, target, report):
    package = target.split(".")[0]
    result = subprocess.run(
        [str(checker), str(project / package), "--module", target, "--module-only",
         "--cache-dir", str(cache), "--report-json", str(report), "--no-progress", "--diagnostics", "compact"],
        capture_output=True,
    )
    data = json.loads(report.read_bytes())
    if result.returncode not in (0, 1):
        raise RuntimeError(result.stderr.decode())
    row = {
        "accepted": result.returncode == 0,
        "checked": [".".join(p) for p in data["checked_modules"]],
        "verified": len(data["verified_modules"]),
        "steps": data["execution"]["source_steps"],
        "package_hits": data["checking"]["package_hits"],
        "package_writes": data["checking"]["package_writes"],
        "scope_hits": data["checking"]["scope_hits"],
        "worker_s": data["execution"]["elapsed_micros"] / 1e6,
        "rss_kib": data["execution"]["peak_rss_kib"],
        "read": data["storage"]["environment_read_bytes"],
        "write": data["storage"]["environment_write_bytes"],
    }
    return row, (result.returncode, result.stdout, result.stderr, data["verified_modules"])


def run(before, after, output):
    output.mkdir(parents=True, exist_ok=False)
    project = output / "project"
    for arm, checker in (("before", before), ("after", after)):
        generate(project)
        with (project / "A/src/root.ref").open("a") as root:
            root.write(r"\module Extra;" + "\n")
        extra = project / "A/src/Extra.ref"
        extra.write_text(r"\definition id[P: \Prop][p: P]: P := p;" + "\n")
        cache = output / arm

        def check(case, target="B.Proof", cold=False):
            directory = output / f"{arm}-{case}-empty" if cold else cache
            report = output / f"{arm}-{case}.json"
            row, observation = measure(checker, project, directory, target, report)
            print(json.dumps({"arm": arm, "case": case, **row}), flush=True)
            return row, observation

        assert check("bootstrap")[0]["accepted"]
        assert check("unchanged")[0]["accepted"]
        proof = project / "B/src/Proof.ref"
        proof.write_text(proof.read_text().replace("law0", "edited"))
        edited, result = check("consumer-edit")
        assert edited["accepted"] and result == check("consumer-edit-cold", cold=True)[1]
        side = project / "A/src/Side3.ref"
        side.write_text(side.read_text().replace("@S.id3", "@S.id4"))
        rebuilt, result = check("provider-edit")
        assert rebuilt["accepted"] and result == check("provider-edit-cold", cold=True)[1]
        if arm == "after":
            assert edited["package_hits"] and edited["checked"] == ["B.Proof"]
            assert rebuilt["package_writes"] == 1
            assert [p for p in rebuilt["checked"] if p.startswith("A.")] == ["A.Side3"]
        extra.write_text(r"\definition broken: \Prop := \Set;" + "\n")
        broken, result = check("broken-provider")
        assert result == check("broken-provider-cold", cold=True)[1]
        if arm == "after":
            assert not broken["accepted"] and not broken["package_hits"] and not broken["package_writes"]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("new_directory", type=Path)
    args = parser.parse_args()
    run(args.baseline.resolve(strict=True), args.candidate.resolve(strict=True), args.new_directory.resolve())
