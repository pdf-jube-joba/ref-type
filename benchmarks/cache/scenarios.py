from pathlib import Path
import tempfile

from common.measurements import MeasurementOptions, Measurements
from common.sources import package


def sibling_coverage(report):
    expected = [["dep"], ["dep", "Core"], ["app"], ["app", "Left"], ["app", "Right"]]
    verified = report.get("verified_modules")
    if not isinstance(verified, list) or len(verified) != len(expected) or any(
            path not in verified for path in expected):
        return f"expected full sibling coverage, got {verified}"
    checked = report.get("checked_modules")
    if not isinstance(checked, list) or any(path not in expected for path in checked):
        return f"expected reported checked paths within the fixture, got {checked}"
    return None


def sibling_edits(measurements, root):
    package(root, "dep", [], r"\module Core { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }")
    entry = package(root, "app", ["dep"], "\\module Left;\n\\module Right;\n")
    body = "\\import {{ dep.Core[] \\as Shared }};\n\\definition id[{0}: @Shared.P]: @Shared.P := {0};\n"
    leaves = {name: entry / "src" / (name + ".ref") for name in ("Left", "Right")}
    for edited in leaves:
        cache = root / ("cache-" + edited.lower())
        for path in leaves.values():
            path.write_text(body.format("p"), encoding="utf-8")
        for phase in ("cold", "warm", "edit"):
            if phase == "edit":
                leaves[edited].write_text(body.format("q"), encoding="utf-8")
            measurements.run(f"sibling-{edited.lower()}-{phase}", entry, cache,
                             check_coverage=sibling_coverage)


def run(args):
    measurements = Measurements(MeasurementOptions.from_namespace(args))
    args.work_dir.mkdir(parents=True, exist_ok=True)
    if args.scenario == "sibling-edit":
        with tempfile.TemporaryDirectory(prefix="sibling-edit-", dir=args.work_dir) as directory:
            sibling_edits(measurements, Path(directory))
        return measurements.finish()
    measurements.report["depth"] = args.depth
    with tempfile.TemporaryDirectory(prefix="cache-", dir=args.work_dir) as directory:
        root = Path(directory)
        cache = root / "cache"
        leaf = package(root, "base", [], r"\module Core { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }")
        previous = "base"
        for index in range(args.depth):
            name = f"layer{index}"
            package(root, name, [previous], rf"\module Core {{ \import {{ {previous}.Core[] \as D }}; \definition P: \Prop := @D.P; }}")
            previous = name
        body = rf"\module Main {{ \import {{ {previous}.Core[] \as D }}; \definition P: \Prop := @D.P; \infer P; }}"
        entry = package(root, "app", [previous], body)
        other = package(root, "other", [previous], body)
        for label, path in [("cold", entry), ("warm", entry), ("other-consumer", other)]:
            measurements.run(label, path, cache)
        (entry / "src/root.ref").write_text(body + "\n\\module Added { \\definition Q: \\Prop := \\forall (P: \\Prop) -> P -> P; }\n")
        measurements.run("entry-edit", entry, cache)
        (leaf / "src/root.ref").write_text(r"\module Core { \definition P: \Prop := \forall (Q: \Prop) -> Q -> Q; }")
        measurements.run("dependency-edit", entry, cache)
        for branch in ("left", "right"):
            package(root, branch, ["base"], r"\module Core { \import { base.Core[] \as D }; \definition P: \Prop := @D.P; }")
        body = r"\module Main { \import { left.Core[] \as L, right.Core[] \as R }; \definition P: \Prop := @L.P; \definition Q: \Prop := @R.P; }"
        entry = package(root, "diamond", ["left", "right"], body)
        measurements.run("diamond-cold", entry, cache)
        measurements.run("diamond-warm", entry, cache)
        package(root, "diamond", ["right", "left"], body)
        measurements.run("dependency-order", entry, cache)
        package(root, "independent", [], r"\module Core { \definition P: \Prop := \forall (P: \Prop) -> P -> P; }")
        package(root, "diamond", ["independent", "right", "left"], body)
        measurements.run("unrelated-dependency", entry, cache)
    return measurements.finish()

