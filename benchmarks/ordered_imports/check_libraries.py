import argparse
import json
from pathlib import Path
import subprocess
import sys

from library_slice import CHAIN, MODULE, OVER, PROJECTIVE, make_slice


LIST_LEAF = "std.Data.List.Mapping.Composition.Prop"
RESOLUTION = "double_complexes.NonnegativeChain.Over.ProjectiveResolution"
LEAF_FILE = f"libs/{CHAIN}/src/{PROJECTIVE}.ref"
PROVIDER_FILE = f"libs/{MODULE}/src/{OVER}/Submodule.ref"


def check(label, checker, workspace, target, expected="accepted", package=False):
    scope = ["--scope", "changed", "--package", target] if package else ["--module", target, "--module-only"]
    result = subprocess.run(
        [sys.executable, "scripts/check.py", "run", "--checker", str(checker),
         "--time-limit-seconds", "90", "--json", *scope], cwd=workspace, capture_output=True, text=True
    )
    latest = json.loads((workspace / ".checks/latest.json").read_text())
    attempts = latest["jobs"][0].get("attempts", [])
    if len(attempts) != 1:
        raise RuntimeError(f"{label}: {result.stdout} {result.stderr}")
    attempt = attempts[0]
    log = Path(attempt["log"]).read_text()
    if attempt["outcome"] != expected or result.returncode != (0 if expected == "accepted" else 1):
        raise AssertionError(f"{label}: {latest['outcome']}\n{log}")
    report = json.loads(Path(attempt["report"]).read_text())
    run, io = report["execution"], report["storage"]
    print(json.dumps({
        "case": label, "outcome": report["outcome"], "checked": len(report["checked_modules"]),
        "verified": len(report["verified_modules"]), "steps": run["source_steps"],
        "imports": io["environment_imports"], "read_bytes": io["environment_read_bytes"],
        "write_bytes": io["environment_write_bytes"], "rss_kib": run["peak_rss_kib"],
        "cache_file_bytes": sum(p.stat().st_size for p in (workspace / "libs/refcache").rglob("*") if p.is_file()),
        "driver_seconds": latest["elapsed_seconds"], "worker_seconds": run["elapsed_micros"] / 1e6,
    }), flush=True)
    return report, log.replace(str(workspace), "<workspace>")


def edit(workspace, filename, old, new, count=1):
    path = workspace / filename
    text = path.read_text()
    if text.count(old) != count:
        raise ValueError(f"expected {count} occurrence(s) of {old} in {filename}")
    path.write_text(text.replace(old, new))


def run(args):
    checker = args.checker.resolve(strict=True)
    root = args.new_directory.resolve()
    root.mkdir(parents=True, exist_ok=False)
    warm = root / "warm"
    make_slice(args.pinned_libraries, warm)
    check("list", checker, warm, LIST_LEAF)
    cold, _ = check("resolution", checker, warm, RESOLUTION)
    edit(warm, LEAF_FILE, "ModuleLaws", "Operations", count=3)
    edited, _ = check("edited-resolution", checker, warm, RESOLUTION)
    verified = {tuple(path) for path in edited["verified_modules"]}
    checked = {tuple(path) for path in edited["checked_modules"]}
    providers = {("module_theory", "Module", "Over", name) for name in ("Laws", "Submodule")}
    if not providers <= verified - checked:
        raise AssertionError("renaming the consumer alias rechecked or omitted a provider")
    if set(map(tuple, cold["verified_modules"])) != verified:
        raise AssertionError("edited module coverage changed")
    if not edited["storage"]["environment_imports"] or edited["execution"]["source_steps"] >= cold["execution"]["source_steps"]:
        raise AssertionError("edited resolution did not restore verified work")
    check("package", checker, warm, "double_complexes", package=True)
    changes = [
        ("degree", LEAF_FILE, "=> (term n).space,", "=> (term (@N.Nat^::succ n)).space,"),
        ("carrier", PROVIDER_FILE, r"CarrierWitness[\Cast[V] (S.carrier)] := w;", "CarrierWitness[V] := w;"),
    ]
    for label, path, old, new in changes:
        fresh = root / label
        make_slice(args.pinned_libraries, fresh)
        edit(fresh, LEAF_FILE, "ModuleLaws", "Operations", count=3)
        for workspace in (warm, fresh):
            edit(workspace, path, old, new)
        _, warm_error = check(label + "-warm", checker, warm, RESOLUTION, "rejected")
        _, cold_error = check(label + "-cold", checker, fresh, RESOLUTION, "rejected")
        if "types are not convertible" not in warm_error or warm_error != cold_error:
            raise AssertionError(f"{label}: diagnostics differ\n{warm_error}\n{cold_error}")
        edit(warm, path, new, old)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("pinned_libraries", type=Path)
    parser.add_argument("checker", type=Path)
    parser.add_argument("new_directory", type=Path)
    run(parser.parse_args())
