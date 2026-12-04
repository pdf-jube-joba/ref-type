from pathlib import Path
import sys
root, operation = Path(sys.argv[1]), sys.argv[2]
def write(path, text):
    path = root / path
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes((text + "\n").encode())
def nest(terms, leaf):
    return "".join(f"{term} (" for term in terms) + leaf + ")" * len(terms)
if operation == "init":
    write("base/ref.toml", "[package]\nname = 'base'")
    write("base/src/root.ref", r"""\module Prim {
  \definition pass[T: \Prop][t: T]: T := t;
  \definition merge[T: \Prop][x, y: T]: T := x;
}""")
    write("app/ref.toml","[package]\nname = 'app'\n[dependencies]\nbase = { path = '../base' }\n")
    write("app/src/root.ref", r"\module A; \module B; \module C; \module Spare;")
    write("app/src/Spare.ref", r"\definition unused[T: \Prop][t: T]: T := t;")
    a = [r"\import base.Prim[] \as P;", r"\definition carrier[T: \Prop]: \Prop := T;"]
    b = [r"\import \root.A[] \as A;", r"\definition lift[T: \Prop]: \Prop := T;"]
    for i in range(4096):
        ta = nest(["carrier"] * 3, "T")
        tb = nest(["A.carrier", "lift"] * 3, "T")
        xa = nest(["P.pass T"] * 16, "t")
        xb = nest([f"A.id{(i*13+j*7)%4096} T" for j in range(16)], "t")
        a.append(rf"\definition id{i}[T: \Prop][t: T]: {ta} := {xa};")
        b.append(rf"\definition id{i}[T: \Prop][t: T]: {tb} := {xb};")
    write("app/src/A.ref", "\n".join(a))
    write("app/src/B.ref", "\n".join(b))
    operation = "0"
name = {"0": "t", "1": "edited1", "2": "edited2"}[operation]
write("app/src/C.ref", r"\import \root.B[] \as B;" + "\n" +
      rf"\definition terminal[T: \Prop][{name}: T]: T := B.id4095 T {name};" +
      "\n" + r"\infer terminal;")
