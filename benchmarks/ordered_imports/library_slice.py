import argparse
from pathlib import Path
import re
import subprocess


REVISION = "8606c3c99e709a27ef60b1b6de4abfe0db60ca7e"
STD = "std"
GROUP = "algebra/basic"
MODULE = "algebra/module_theory"
CHAIN = "algebra/homological/double_complexes"
OVER = "Module/Over"
PROJECTIVE = "NonnegativeChain/Over/ProjectiveResolution"


class Slice:
    def __init__(self, source, target):
        self.source = source
        self.target = target

    def source_text(self, path):
        return subprocess.check_output(
            ["git", "-C", str(self.source), "show", f"{REVISION}:{path}"], text=True
        )

    def write(self, path, value):
        target = self.target / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(value.strip() + "\n")

    def declarations(self, package, module, names=None):
        text = self.source_text(f"libs/{package}/src/{module}.ref")
        text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        parts = re.split(r"(?=^\\(?:module|use|import|definition|macro|structure|inductive)\b)", text, flags=re.M)
        items = {}
        for part in parts:
            match = re.match(r"\\(?:module|definition|macro|structure|inductive) (\w+)", part)
            if match:
                items[match[1]] = part.strip()
        return "\n".join(items[name] for name in (names.split() if names is not None else items))

    def module(self, package, module, body, *, aliases="", imports=(), uses=()):
        for name in aliases.split():
            body = re.sub(rf"(?<![@\w.]){name}(?=\.)", f"@{name}", body)
        opening = ""
        if imports:
            opening += "\\import {\n  " + ",\n  ".join(imports) + ",\n};\n"
        if uses:
            opening += "\\use { " + ", ".join(uses) + " };\n"
        self.write(f"libs/{package}/src/{module}.ref", opening + body)


def standard(s):
    src = lambda module, names=None: s.declarations(STD, module, names)
    put = lambda module, body, **kwargs: s.module(STD, module, body, **kwargs)
    put("root", src("root", "Logic Data Alg"))
    put("Logic", src("Logic", "Proposition Equality Algebra"))
    put("Logic/Algebra", src("Logic/Algebra", "Def"))
    put("Logic/Algebra/Def", src("Logic/Algebra/Def"))
    put("Logic/Proposition", src("Logic/Proposition", "True"))
    equality = src("Logic/Equality").split(r"\module Prop(")[0]
    put("Logic/Equality", equality + "\n" + src("Logic/Equality", "eq_reason_in"))
    put("Data", src("Data", "Nat List"))
    put("Data/Nat", src("Data/Nat", "Nat"))
    put("Data/List", src("Data/List", "List map Mapping"))
    put("Data/List/Mapping", src("Data/List/Mapping", "Composition"))
    put("Data/List/Mapping/Composition", src("Data/List/Mapping/Composition", "Prop"))
    leaf = "Data/List/Mapping/Composition/Prop"
    put(leaf, src(leaf), imports=[r"@Logic[].Equality[] \as E"], uses=["@E.congr"])
    put("Alg", src("Alg", "Monoid Alg Ring"))
    put("Alg/Monoid", src("Alg/Monoid"), aliases="Law", imports=[r"@Logic[].Algebra[].Def[] \as Law"])
    put("Alg/Alg", src("Alg/Alg"), aliases="M Law", imports=[
        r"@Monoid[] \as M", r"@Logic[].Algebra[].Def[] \as Law"
    ])
    put("Alg/Ring", src("Alg/Ring"), aliases="A", imports=[
        r"@Alg[] \as A", r"@Logic[].Equality[] \as E"
    ], uses=["@E.trans"])


def algebra(s):
    src = lambda module, names=None: s.declarations(GROUP, module, names)
    put = lambda module, body, **kwargs: s.module(GROUP, module, body, **kwargs)
    put("root", src("root", "Group"))
    put("Group", src("Group", "Of"), imports=[r"std.Alg[].Alg[] \as Alg"], aliases="Alg")
    group = src("Group/Of", "zero add neg zeroLeft zeroRight assoc comm inverseLeft inverseRight cancelLeft cancelRight inverseUnique Subgroups")
    for short, law in [("zeroLeft", "(group.group).monoid.leftIdentity"),
                       ("zeroRight", "(group.group).monoid.rightIdentity"),
                       ("assoc", "(group.group).monoid.associative"), ("comm", "group.commutative")]:
        group = group.replace(f"Sum.{short}", law)
    put("Group/Of", group, imports=[r"std.Logic[].Equality[] \as Eq", r"std.Alg[].Monoid[] \as Monoid"],
        uses=["@Eq." + m for m in "sym trans congr eq_reason eq_reason_in".split()])
    put("Group/Of/Subgroups", src("Group/Of/Subgroups"), aliases="Alg Monoid")


def modules(s):
    src = lambda module, names=None: s.declarations(MODULE, module, names)
    put = lambda module, body, **kwargs: s.module(MODULE, module, body, **kwargs)
    put("root", src("root", "Module"))
    put("Module", src("Module", "Over"), aliases="Ring", imports=[
        r"std.Alg[].Ring[] \as Ring", r"std.Alg[].Alg[] \as Alg", r"std.Logic[].Equality[] \as E"
    ], uses=["@E." + m for m in "sym trans congr eq_reason_in".split()])
    put(OVER, src(OVER, "Space Bundle Laws Submodule"), aliases="Ring")
    group = r"algebra.Group[].Of[Carrier := V, group := @Ring.ringModuleAsCommutativeGroup R V ring space] \as Group"
    laws = src(OVER + "/Laws", "additive zero add neg scale scaleZero zeroScale negativeOne")
    put(OVER + "/Laws", laws, aliases="Ring Alg Group Scalars", imports=[group,
        r"algebra.Group[].Of[Carrier := R, group := @Ring.additiveGroup R ring] \as Scalars"])
    sub = src(OVER + "/Submodule", "zero add neg scale negativeOne Data Laws Submodule Member negativeClosed closed")
    sub += "\n" + induced_bundle(s)
    put(OVER + "/Submodule", sub, aliases="ModuleLaws Alg Ring Subgroups", imports=[
        r"@Laws[V := V, space := space] \as ModuleLaws", group, r"@Group.Subgroups[] \as Subgroups"])


def induced_bundle(s):
    original = s.declarations(MODULE, OVER + "/Of/Submodule/Of",
                              "Carrier additive zeroIn addIn negIn scaleIn moduleSpace")
    names = "Carrier additive zeroIn addIn negIn scaleIn moduleSpace".split()
    chunks = original.split(r"\definition ")[1:]
    result = []
    for index, chunk in enumerate(chunks):
        name = names[index]
        assert chunk.startswith(name)
        body = chunk[len(name):]
        for previous in names[:index]:
            body = re.sub(rf"(?<![\w.]){previous}\b", f"({previous} S)", body)
            body = body.replace("  (additive S) :=", "  additive :=")
        body = body.replace("((Carrier S))", "(Carrier S)")
        result.append(r"\definition " + name + "[S: Submodule]" + body)
    return "\n".join(result) + r"""
\definition inducedBundle[S: Submodule]: Bundle := Bundle {
  Carrier := Carrier S,
  space := moduleSpace S,
};
\inductive CarrierWitness[A: \Set]: \Set := | witness: CarrierWitness;
\definition carrierIsCast[S: Submodule][w: CarrierWitness[(inducedBundle S).Carrier]]:
  CarrierWitness[\Cast[V] (S.carrier)] := w;
"""


def projective(s):
    src = lambda module, names=None: s.declarations(CHAIN, module, names)
    put = lambda module, body, **kwargs: s.module(CHAIN, module, body, **kwargs)
    put("root", src("root", "NonnegativeChain"))
    put("NonnegativeChain", src("NonnegativeChain", "Over"), aliases="Ring", imports=[
        r"std.Data[].Nat[] \as N", r"std.Alg[].Ring[] \as Ring", r"std.Logic[].Proposition[] \as Logic",
        r"std.Logic[].Equality[] \as E"
    ], uses=["@E.trans", "@E.congr"])
    put("NonnegativeChain/Over", src("NonnegativeChain/Over", "Family ProjectiveResolution"), aliases="N Modules",
        imports=[r"module_theory.Module[].Over[R := R, ring := ring] \as Modules"])
    slot = src(PROJECTIVE + "/Slot", "zero addition scalar submodule")
    slot = slot.replace(r"\definition submodule:", r"\definition submoduleAt[n: N.Nat^]:")
    body = src(PROJECTIVE, "Eligible") + "\n" + slot + r"""
\definition term[n: N.Nat^]: Modules.Bundle := Submodules.inducedBundle (submoduleAt n);
\definition family: Family := Family {
  Carrier := \fun (n: N.Nat^) => (term n).Carrier,
  space := \fun (n: N.Nat^) => (term n).space,
};
\definition include[n: N.Nat^][x: family.Carrier n]: \Cast[M.Carrier] ((submoduleAt n).carrier) := x;
\definition introduce[n: N.Nat^][x: \Cast[M.Carrier] ((submoduleAt n).carrier)]: family.Carrier n := x;
"""
    put(PROJECTIVE, body, aliases="N Logic Modules Submodules Group ModuleLaws", imports=[
        r"@Modules.Submodule[V := M.Carrier, space := M.space] \as Submodules",
        r"@Modules.Laws[V := M.Carrier, space := M.space] \as ModuleLaws",
        r"algebra.Group[].Of[Carrier := M.Carrier, group := @ModuleLaws.additive] \as Group"])


def make_slice(source, target):
    s = Slice(source, target)
    s.target.mkdir(parents=True, exist_ok=False)
    s.write("scripts/check.py", s.source_text("scripts/check.py"))
    packages = [STD, GROUP, MODULE, CHAIN]
    s.write("libs/ref.toml", "[workspace]\npackages = [" + ", ".join(repr(p) for p in packages) + "]")
    for package in packages:
        manifest = s.source_text(f"libs/{package}/ref.toml")
        manifest = re.sub(r"^(chain_complexes|commutative_algebra) = .*\n", "", manifest, flags=re.M)
        s.write(f"libs/{package}/ref.toml", manifest)
    standard(s)
    algebra(s)
    modules(s)
    projective(s)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("pinned_libraries", type=Path)
    parser.add_argument("new_directory", type=Path)
    args = parser.parse_args()
    make_slice(args.pinned_libraries, args.new_directory)
