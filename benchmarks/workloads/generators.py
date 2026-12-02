from common.sources import package


def transport(size):
    points = ", ".join(f"p{i}" for i in range(size + 1))
    edges = "".join(f"[e{i}: p{i} = p{i+1}]" for i in range(size))
    term = "seed"
    for i in range(size):
        term = (rf"\idelim p{i} = p{i+1} \with at: A => F at "
                rf"\by {{ base: {term}, equality: e{i} }}")
    return (rf"\definition carry[A: \Set][F: A -> \Set][{points}: A]{edges}"
            rf"[seed: F p0]: F p{size} := {term};")


def constructor_equations(size):
    constructors = "\n".join(f"| tag{i}: Code" for i in range(size))
    arms = "\n".join(f"| tag{i}: Code::tag{(i + 1) % size}" for i in range(size))
    laws = "\n".join(
        rf"\definition law{i}: rotate Code::tag{i} = Code::tag{(i + 1) % size} "
        rf":= \refl(Code::tag{(i + 1) % size});" for i in range(size))
    return (rf"\inductive Code: \Set := {constructors};" + "\n"
            + rf"\definition rotate[c: Code]: Code := \match c \in Code "
            + rf"\return (\fun (_: Code) => Code) \with {{ {arms} }};" + "\n" + laws)


def program_binds(size):
    binds = "\n".join(rf"\bind v{i+1}: A <- (\force step) v{i} \then" for i in range(size))
    return (rf"\definition pipeline[A: \VType][step: \U(A ~> \F(A))][v0: A]: \F(A) := "
            rf"\program {{ {binds} \return v{size} }};")


def refinement(size):
    lines = [r"\definition Layer0[A: \Set]: \Set := A;"]
    for i in range(size):
        base = f"(Layer{i} A)"
        subset = f"(Subset{i} A)"
        lines.extend([
            rf"\definition Subset{i}[A: \Set]: \Pow {base} := {{ x: {base} \where x = x }};",
            rf"\definition Layer{i+1}[A: \Set]: \Set := \Cast[{base}] {subset};",
            rf"\definition wrap{i}[A: \Set][x: {base}]: Layer{i+1} A := "
            rf"\into[{base}](x, {subset}) \by {{ \refl(x) }};",
            rf"\definition certificate{i}[A: \Set][x: Layer{i+1} A]: \In[{base}] {subset} x := "
            rf"\bysub({base}, {subset}, x);",
        ])
    lines.append(rf"\definition forget[A: \Set][x: Layer{size} A]: A := x;")
    return "\n".join(lines)


def witnesses(size):
    steps = "\n".join(rf"\takefrom x{i+1}: A \by next x{i} \then" for i in range(size))
    return (rf"\definition follow[A: \Set][x0: A][next: A -> \exists A]: \exists A := "
            rf"\block {{ {steps} \return \exact(x{size}, A) }};")


def recursive_notation(size):
    arguments = " ".join("seed" for _ in range(size))
    return (r"\macro pipeline($f, $first, ..tail) := \tmatch tail {"
            r" | () => $first"
            r" | ($arg, ..more) => pipeline!{$f {$f $first $arg} ..more} };" + "\n"
            + rf"\definition fold[A: \Set][combine: A -> A -> A][seed: A]: A := "
            + rf"pipeline!{{combine {arguments}}};")


def step_motive(size):
    declarations = []
    for i in range(size):
        declarations.extend([
            rf"\definition goal{i}[A: \Set][P: A -> \Prop]: \RunStep[A, A] -> \Prop := "
            rf"\step-match s: \RunStep[A, A] \return \Prop \with {{ "
            rf"| \continue a: P a | \finish b: b = b }};",
            rf"\definition prove{i}[A: \Set][P: A -> \Prop][h: \forall (a: A) -> P a]: "
            rf"\forall (s: \RunStep[A, A]) -> goal{i} A P s := "
            rf"\step-match s: \RunStep[A, A] \return goal{i} A P s \with {{ "
            rf"| \continue a: h a | \finish b: \refl(b) }};",
        ])
    return "\n".join(declarations)


ENDPOINT_HELPERS = r"""\macro trans($A) :=
  (\fun (law: \forall (a, b, c: $A) -> a = b -> b = c -> a = c) => law)
  (\fun (a, b, c: $A)(ab: a = b)(bc: b = c) =>
    \idelim b = c \with x: $A => a = x \by { base: ab, equality: bc });
\definition at[A: \Set][f: A -> A][u: A]: A := f u;
\definition pin[A: \Set][f, h: A -> A][u, c: A][same: f = h][q: at A h u = c]:
  at A h u = c := q;"""


def postponed_endpoints(size):
    proofs = [
        rf"""\definition compose{i}[A: \Set][f, g: A -> A][u, a, c: A]
    [p: a = f (g u)][q: f (g u) = c]: a = c := \block {{
  \let left: a = at A _1 u := p \then
  \return trans!{{A}} _ _ _ left
    (pin A (\fun (x: A) => f (g x)) _1 u c (\refl(\fun (x: A) => f (g x))) q)
}};"""
        for i in range(size)
    ]
    return "\n".join([ENDPOINT_HELPERS, *proofs])


def endpoint_queue(size, *, shared=False, pin="inferred"):
    composition = r"(\fun (x: A) => f (g x))"
    bindings = []
    proofs = []
    for i in range(size):
        hole = f"_{1 if shared else i + 1}" if pin != "explicit" else composition
        bindings.append(rf"  \let left{i}: a = at A {hole} u := p \then")
        witness = r"(\fun (x: A) => x)" if pin == "wrong" and i == 0 else composition
        proofs.append(
            rf"(trans!{{A}} a (at A {hole} u) a left{i} "
            rf"(pin A {composition} {hole} u a (\refl{witness}) q))"
        )
    while len(proofs) > 1:
        pairs = [rf"(join A a {left} {right})"
                 for left, right in zip(proofs[::2], proofs[1::2])]
        proofs = pairs + proofs[len(pairs) * 2:]
    join = r"""\definition join[A: \Set][a: A][left, right: a = a]: a = a :=
  \idelim a = a \with x: A => a = x \by { base: left, equality: right };"""
    theorem = r"""\definition compose[A: \Set][f, g: A -> A][u, a: A]
    [p: a = f (g u)][q: f (g u) = a]: a = a := \block {"""
    return "\n".join([ENDPOINT_HELPERS, join, theorem, *bindings, rf"  \return {proofs[0]}", "};"])


def focused_files(root, size):
    modules = [rf"\module Side{i};" for i in range(size)]
    modules.append(r"\module Focus;")
    entry = package(root, "sample", [], "\n".join(modules))
    for i in range(size):
        (entry / f"src/Side{i}.ref").write_text(
            rf"\definition id{i}[A: \Set][x: A]: A := x;", encoding="utf-8")
    (entry / "src/Focus.ref").write_text(r"\definition choose[P: \Prop]: \Prop := P;", encoding="utf-8")
    return entry
