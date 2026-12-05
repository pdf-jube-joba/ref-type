import argparse
import json
from pathlib import Path
import hashlib
import subprocess
import sys
import time

from check_libraries import LEAF_FILE, RESOLUTION
from library_slice import STD, Slice, make_slice


def prepare(libraries, workspace):
    make_slice(libraries, workspace)
    s = Slice(libraries, workspace)

    def source(name, items=None):
        return s.declarations(STD, name, items)

    def put(name, body, **kwargs):
        s.module(STD, name, body, **kwargs)

    put("Logic", source("Logic", "Proposition Equality Algebra Relation Rel"))
    put("Logic/Proposition", s.source_text("libs/std/src/Logic/Proposition.ref"))
    put("Logic/Equality", s.source_text("libs/std/src/Logic/Equality.ref"))
    for name in ["Prop", "Transport"]:
        put("Logic/Equality/" + name, source("Logic/Equality/" + name))
    put("Logic/Relation", source("Logic/Relation"))
    put("Logic/Rel", source("Logic/Rel", "Relation Reflexive Transitive Irreflexive Antisymmetric"),
        aliases="RelationDef Logic", imports=[r"@Relation[] \as RelationDef", r"@Proposition[] \as Logic"])
    put("Data", source("Data", "Bool Pair Nat List"))
    put("Data/Bool", source("Data/Bool", "False Bool NotEq IsTrue IsFalse cases cases2 ite Prop"),
        imports=[r"@Logic[].Proposition[] \as Logic"], uses=["@Logic.not"], aliases="Logic")
    put("Data/Bool/Prop", source("Data/Bool/Prop", "falseNeTrue trueNeFalse absurd"), aliases="Logic")
    nat = "\n".join([source("Data/Nat", "Nat"), r"\module Type { \definition Carrier: \Set := Nat^; }",
                     source("Data/Nat", "Iteration Basic Pair Division Gcd")])
    put("Data/Nat", nat, imports=[r"@Pair[] \as Product"])
    put("Data/Nat/Iteration", source("Data/Nat/Iteration", "Iteration Def Prop"),
        imports=[r"@Logic[].Equality[] \as E"], uses=["@E.congr"])
    put("Data/Nat/Iteration/Def", source("Data/Nat/Iteration/Def"))
    basic = "Data/Nat/Basic"
    put(basic, source(basic, "Def Prop"))
    definition = s.source_text("libs/std/src/Data/Nat/Basic/Def.ref")
    put(basic + "/Def", definition[definition.index(r"\definition zero"):],
        aliases="NatIteration B", imports=[r"@Type[] \as N", r"@Iteration[].Def[A := @N.Carrier] \as NatIteration",
        r"@Logic[].Equality[] \as Equality", r"@Bool[] \as B"], uses=["@Equality.congr"])
    prop = s.source_text("libs/std/src/Data/Nat/Basic/Prop.ref")
    put(basic + "/Prop", prop[prop.index(r"\definition succInjective"):], aliases="Op B BoolLaws Rel Logic Law",
        imports=[r"@Def[] \as Op", r"@Bool[] \as B", r"@B.Prop[] \as BoolLaws",
                 r"@Logic[].Rel[] \as Rel", r"@Logic[].Algebra[].Def[] \as Law",
                 r"@Logic[].Equality[] \as Equality", r"@Logic[].Proposition[] \as Logic"],
        uses=["@Equality." + macro for macro in "eq_reason_in sym trans eq_reason congr".split()]
             + ["@Op.nat_add", "@Op.nat_mul"])

    put("Data/Pair", s.source_text("libs/std/src/Data/Pair.ref").split(r"\module Prop")[0])
    put("Data/Nat/Iteration/Prop", source("Data/Nat/Iteration/Prop"), aliases="Def",
        imports=[r"@Def[A := A] \as Def"])
    for name, children in [("Pair", "Def"), ("Division", "Def Prop"), ("Gcd", "Def Prop")]:
        put("Data/Nat/" + name, source("Data/Nat/" + name, children))
    product = r"@Product.Times^[@N.Carrier, @N.Carrier]"
    pair = "Data/Nat/Pair/Def"
    put(pair, source(pair, "NatPair natPair natPairFirst natPairSecond natPairElim pairIter pairChoose")
        .replace("P.", "@Product."), aliases="PairIteration B", imports=[
            r"@Bool[] \as B", r"@Type[] \as N", rf"@Iteration[].Def[A := {product}] \as PairIteration"])
    division = "Data/Nat/Division"
    put(division + "/Def", source(division + "/Def").replace("P.", "@Product."),
        aliases="Pair Basic B", imports=[r"@Bool[] \as B", r"@Basic[].Def[] \as Basic", r"@Pair[].Def[] \as Pair"])
    gcd = "Data/Nat/Gcd"
    basics = r"@Basic[].Prop[] \as Basic"
    pairs = r"@Pair[].Def[] \as NatPairDef"
    induction = r"@Iteration[].Prop[A := @NatPairDef.NatPair] \as PairIterationProp"
    equality = r"@Logic[].Equality[] \as Equality"
    put(division + "/Prop", source(division + "/Prop").replace("P.", "@Product."),
        aliases="B BoolLaws Op NatPairDef NatDivisionDef Basic PairIterationProp",
        imports=[equality, r"@Bool[] \as B", r"@B.Prop[] \as BoolLaws", r"@Basic[].Def[] \as Op",
                 basics, pairs, r"@Def[] \as NatDivisionDef", induction],
        uses=["@Equality." + m for m in "eq_reason_in sym trans congr transport".split()] + ["@Op.nat_add", "@Op.nat_mul"])
    put(gcd + "/Def", source(gcd + "/Def").replace("P.", "@Product."),
        aliases="Logic NatPairDef NatDivisionDef Basic D PairIteration PairIterationProp",
        imports=[equality, r"@Logic[].Proposition[] \as Logic", pairs,
                 r"@Division[].Def[] \as NatDivisionDef", basics, r"@Division[].Prop[] \as D",
                 r"@Iteration[].Def[A := @NatPairDef.NatPair] \as PairIteration", induction],
        uses=["@Equality.sym", "@Equality.congr"])
    put(gcd + "/Prop", source(gcd + "/Prop"), aliases="G D",
        imports=[r"@Def[] \as G", r"@Division[].Prop[] \as D", equality], uses=["@Equality.sym", "@Equality.trans"])

    leaf = workspace / LEAF_FILE
    with leaf.open("a") as out:
        out.write("\\infer include;\n\\infer introduce;\n")


def record(checker, phase, elapsed, data, output, workspace):
    assert data["outcome"] == "accepted" and output.strip()
    run, io, work = data["execution"], data["storage"], data["checking"]
    row = dict(checker=checker.name, phase=phase, wall_s=elapsed,
               check_s=run["elapsed_micros"] / 1e6, peak_kib=run["peak_rss_kib"],
               fresh_steps=work["checked_steps"], source_steps=run["source_steps"],
               checked=len(data["checked_modules"]), verified=len(data["verified_modules"]),
               package_hits=work["package_hits"], scope_hits=work["scope_hits"],
               restored=work["restored_modules"], scope_fallbacks=work["scope_fallbacks"],
               read=io["environment_read_bytes"], write=io["environment_write_bytes"],
               cache_bytes=sum(p.stat().st_size for p in (workspace / "libs/refcache").rglob("*") if p.is_file()),
               output_sha256=hashlib.sha256(output).hexdigest())
    print(json.dumps(row), flush=True)
    return data["verified_modules"], output


def measure(checker, workspace, runs):
    leaf = workspace / LEAF_FILE
    original = leaf.read_text()
    try:
        for phase in ["cold", "warm", "edit"]:
            if phase == "edit":
                assert original.count("ModuleLaws") == 3
                leaf.write_text(original.replace("ModuleLaws", "Operations"))
            started = time.monotonic()
            subprocess.run([sys.executable, "scripts/check.py", "run", "--checker", str(checker),
                            "--module", RESOLUTION, "--module-only", "--time-limit-seconds", "90",
                            "--json"], cwd=workspace, check=True,
                           stdout=subprocess.DEVNULL, timeout=120)
            elapsed = time.monotonic() - started
            latest = json.loads((workspace / ".checks/latest.json").read_bytes())
            [attempt] = latest["jobs"][0]["attempts"]
            report = json.loads(Path(attempt["report"]).read_bytes())
            output = Path(attempt["log"]).with_suffix(".stdout").read_bytes()
            runs.append(record(checker, phase, elapsed, report, output, workspace))
            if phase == "cold":
                args = attempt["command"].copy()
                report_path = Path(attempt["report"]).with_suffix(".uncached.json")
                args[args.index("--report-json") + 1] = str(report_path)
                started = time.monotonic()
                uncached = subprocess.run([*args, "--no-cache"], capture_output=True, check=True, timeout=100)
                elapsed = time.monotonic() - started
                runs.append(record(checker, "no-cache", elapsed, json.loads(report_path.read_bytes()),
                                   uncached.stdout, workspace))
    finally:
        leaf.write_text(original)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("libraries", type=Path)
    parser.add_argument("workspace", type=Path)
    parser.add_argument("checkers", nargs="+", type=Path)
    args = parser.parse_args()
    workspace = args.workspace.resolve()
    prepare(args.libraries.resolve(), workspace)
    runs = []
    for index, checker in enumerate(args.checkers):
        measure(checker.resolve(), workspace, runs)
        (workspace / "libs/refcache").rename(workspace / f"cache-{index}")
    assert all(run == runs[0] for run in runs)
