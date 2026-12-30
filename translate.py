#!/usr/bin/env python3
"""Translates a first-order Bend program to a Rattle crate that carries its own proof.

    translate.py FILE.bend OUT_FOLDER [FUNCTION...]

It reads Bend's BendTT export and writes, for each function `f`:
- src/main.rt: `f` in Rattle, and `bend_f`, whose contract says that it returns what Bend's `f` returns;
- specs/Bend.antt: `f` as Bend defines it, over words of bits;
- specs/Lib.antt: `f` over numbers;
- proofs/: the invariants, and the proof that the two specs agree.

`cargo-rattle prove` in OUT_FOLDER checks all of it, so a mistake in the Rattle code or in the proof is refused.
A mistake in specs/Bend.antt is not: it is what the proof is about.

Supported: U32 (+, -, *, comparisons), Bool, and data types, with generics and templates.
Everything else (Nat, arrays, closures, shared heap values, mutual recursion) is refused with a reason.
"""
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.setrecursionlimit(100_000)


class Refused(Exception):
    pass


# ---------------------------------------------------------------- BendTT text

TOKEN = re.compile(r"\s+|(->|=>|<&>|[A-Za-z0-9_.]+|[(){}<>,;:=!*+\-λ∀Σ])")


class Parser:
    def __init__(self, text):
        self.toks, at = [], 0
        while at < len(text):
            m = TOKEN.match(text, at)
            if not m:
                raise Refused(f"BendTT text that the parser does not know: {text[at:at + 40]!r}")
            if m[1]:
                self.toks.append(m[1])
            at = m.end()
        self.at = 0

    def peek(self, n=0):
        return self.toks[self.at + n] if self.at + n < len(self.toks) else None

    def take(self, *want):
        for w in want:
            if self.peek() != w:
                raise Refused(f"BendTT: expected {w!r}, found {self.toks[self.at:self.at + 8]}")
            self.at += 1

    def next(self):
        self.at += 1
        return self.toks[self.at - 1]

    def quantity(self):
        return self.next() if self.peek() in ("+", "-") else ""

    def label(self):
        if self.peek() == "(":
            self.take("(", ")")
            return "()"
        return self.next().removeprefix(".")

    def term(self):
        t = self.next()
        if t == "λ":
            if self.peek() != "{":
                q, x = self.quantity(), self.next()
                self.take("=>")
                return ("lam", q, x, self.term())
            self.take("{")
            if self.peek() == "}":
                self.next()
                return ("empty",)
            if self.peek() == "(" and self.peek(1) == ",":
                self.take("(", ",", ")", ":")
                h = self.term()
                self.take("}")
                return ("split", h)
            k = self.label()
            self.take(":")
            f = self.term()
            self.take(";")
            m = self.term()
            self.take("}")
            return ("switch", k, f, m)
        if t in "∀Σ":
            q, x = self.quantity(), self.next()
            self.take(":")
            a = self.term()
            self.take("->")
            return ("all" if t == "∀" else "sig", q, x, a, self.term())
        if t == "*":
            self.term()
            return ("kind",)
        if t == "<":
            ks = []
            while self.peek() != ">":
                ks.append(self.label())
                if self.peek() == ",":
                    self.next()
            self.next()
            return ("enum", ks)
        if t == "{":
            x = self.term()
            self.take(":")
            self.term()
            self.take("}")
            return x if x[0] != "ann" else x[1]
        if t == "!":
            q, x = self.quantity(), self.next()
            self.take("=")
            v = self.term()
            self.take(";")
            return ("let", q, x, v, self.term())
        if t == "(":
            if self.peek() == ")":
                self.next()
                return ("lab", "()")
            self.quantity()
            f = self.term()
            if self.peek() == ",":
                self.next()
                rest = self.term()
                self.take(")")
                return ("tup", f, rest)
            if self.peek() == "<&>":
                self.next()
                self.term()
                self.take(")")
                return ("kind",)
            args = []
            while self.peek() != ")":
                q = self.quantity()
                args.append((q, self.term()))
            self.next()
            return ("app", f, args) if args else f
        if t.startswith("."):
            return ("lab", t[1:])
        if re.fullmatch(r"[\w.]+", t):
            return ("name", t)
        raise Refused(f"BendTT: unexpected {t!r}")


def read_export(text):
    """Each def's own text, by name."""
    found = {}
    for block in text.split("\n\n"):
        block = block.strip("\n")
        if block:
            m = re.match(r"(?:opaque )?([\w.]+) :", block)
            if not m:
                raise Refused(f"BendTT: not a definition: {block[:60]!r}")
            found[m[1]] = block
    return found


def split_def(block):
    p = Parser(block.removeprefix("opaque "))
    p.next()
    p.take(":")
    ty = p.term()
    p.take("=")
    body = p.term()
    if p.peek() is not None:
        raise Refused(f"BendTT: text after a definition: {p.toks[p.at:p.at + 8]}")
    return ty, body


def bend_name(name):
    """`keep__all_3a_x` is how the export writes `keep_all:x`."""
    return re.sub(r"_([0-9a-f]*)_", lambda m: chr(int(m[1], 16)) if m[1] else "_", name)


# ---------------------------------------------------------------- types and functions

class Type:
    def __init__(self, name, ctors=()):
        self.name, self.ctors = name, list(ctors)  # ctors: (Bend label, written name, field types)
        self.copy = True

    def fields(self, label):
        return next(fs for k, _, fs in self.ctors if k == label)

    def written(self, label):
        return next(w for k, w, _ in self.ctors if k == label)

    @property
    def recursive(self):
        return any(self in fs for _, _, fs in self.ctors)


U32 = Type("u32")
BOOL = Type("bool", [("False", "false", []), ("True", "true", [])])
CMP = Type("Cmp", [("LT", "LT", []), ("EQ", "EQ", []), ("GT", "GT", [])])
BUILT_IN = {"U32": U32, "Bool": BOOL, "Cmp": CMP}
PRIMS = {"U32.add": "u32_add", "U32.sub": "u32_sub", "U32.mul": "u32_mul", "U32.cmp": "u32_cmp"}
NOT_YET = {"Nat", "Word", "IO", "Array", "F32", "Empty"}

RESERVED = set(
    "as abstract assert become box break const continue crate default do dyn else enum extern false final fn for "
    "ghost if impl in let loop macro main match mod move mut override panic print println priv proof pub record ref "
    "replace return self static struct super trait true try type typeof union unsafe unsized use virtual where while "
    "yield abbrev axiom cond data elim ensures eqb instance ltb module mu omega grind rw simp requires search spec "
    "specs subst suc sym unfold unfolding unfoldable value zero ap refl std bend words args ranges hole out go "
    "types n b t w p z u8 u16 u32 u64 usize i8 i16 i32 i64 isize f32 f64 str char bool Bool Box Cmp LT EQ GT Self Type "
    "u32_add u32_sub u32_mul u32_cmp proofs needs given invariants".split()
)


class Fn:
    def __init__(self, name, params, ret):
        self.name, self.params, self.ret = name, params, ret  # params: (variable, type)
        self.tree = None


class Program:
    def __init__(self, defs):
        self.defs, self.parsed = defs, {}
        self.taken = set(RESERVED)
        self.types, self.fns = {}, {}  # by Bend name and erased arguments
        self.type_order, self.fn_order, self.building = [], [], []
        self.literals = {}
        self.fresh, self.current, self.lets = 0, None, []  # lets: arguments of the lambdas in the current expression

    def get(self, name):
        if name not in self.parsed:
            if name not in self.defs:
                raise Refused(f"{bend_name(name)} is not in the export")
            self.parsed[name] = split_def(self.defs[name])
        return self.parsed[name]

    def unique(self, name):
        name = re.sub(r"\W", "_", bend_name(name).split(":")[-1])
        if not name[0].isalpha() or re.fullmatch(r"x\d+", name):
            name = "f_" + name
        best, n = name, 2
        while best in self.taken:
            best, n = f"{name}_{n}", n + 1
        self.taken |= {best, "free_" + best, "bend_" + best, best + "_into"}
        return best

    def var(self):
        self.fresh += 1
        return f"x{self.fresh - 1}"

    # types: a closure is ("clo", term, env)

    def head(self, term, env):
        """Unfolds an erased argument until its head is known: a label, or a definition with its arguments."""
        args = []
        while True:
            if term[0] == "app":
                args = [("clo", a, env) for _, a in term[2]] + args
                term = term[1]
            elif term[0] == "name" and term[1] in env:
                v = env[term[1]]
                if v[0] != "clo":
                    raise Refused("a type that depends on a value")
                term, env = v[1], v[2]
            elif term[0] == "lam" and args:
                env = {**env, term[2]: args[0]}
                term, args = term[3], args[1:]
            else:
                return term, env, args

    def key(self, clo):
        term, env, args = self.head(clo[1], clo[2])
        if term[0] == "lab":
            return term[1]
        if term[0] == "lam":
            return self.type(term[3], {**env, term[2]: ("erased",)}).name
        return self.type(clo[1], clo[2]).name

    def type(self, term, env):
        term, env, args = self.head(term, env)
        if term[0] == "all":
            raise Refused("a function as a value")
        if term[0] != "name":
            raise Refused("a dependent type")
        name = term[1]
        if name in BUILT_IN:
            return BUILT_IN[name]
        if name in NOT_YET:
            raise Refused(f"the type {bend_name(name)}")
        body = self.get(name)[1]
        inner, rest = {}, list(args)
        while body[0] == "lam" and rest:
            inner[body[2]] = rest.pop(0)
            body = body[3]
        if body[0] != "sig":
            return self.type(("app", body, []) if rest else body, inner)
        try:
            key = (name, *map(self.key, args))
        except Refused as why:
            raise Refused(f"{why}, inside {bend_name(name)}") from None
        if key in self.types:
            found = self.types[key]
            if found not in self.type_order and self.building[-1] is not found:
                raise Refused(f"types that contain each other, at {bend_name(name)}")
            return found
        made = self.types[key] = Type(self.unique(name))
        self.building.append(made)
        _, _, _, labels, arms = body
        arms, _, given = self.head(arms, inner)
        arm, inner = self.get(arms[1])[1], {}
        for a in given:
            if arm[0] == "lam":
                inner[arm[2]] = a
                arm = arm[3]
        while arm[0] == "switch":
            _, label, fields, arm = arm
            fs = []
            while fields[0] == "sig":
                fs.append(self.type(fields[3], inner))
                fields = fields[4]
            made.ctors.append((label, None, fs))
        if [k for k, _, _ in made.ctors] != labels[1]:
            raise Refused(f"the shape of the type {bend_name(name)}")
        made.ctors = [(k, self.unique(k), fs) for k, _, fs in made.ctors]
        made.copy = not made.recursive and all(f.copy for _, _, fs in made.ctors for f in fs)
        self.building.pop()
        self.type_order.append(made)
        return made

    # functions

    def signature(self, name, erased):
        ty, env, params = self.get(name)[0], {}, []
        erased = list(erased)
        while ty[0] == "all":
            _, q, x, a, ty = ty
            if q == "-":
                env[x] = erased.pop(0)
            else:
                params.append(self.type(a, env))
        return params, self.type(ty, env)

    def fn(self, name, erased=()):
        keys = []
        for e in erased:
            try:
                keys.append(self.key(e))
            except Refused:
                keys.append(None)
        key = (name, *keys)
        if key in self.fns:
            f = self.fns[key]
            if f.tree is None and f is not self.current:
                raise Refused(f"{bend_name(name)} is part of a mutual recursion")
            return f
        if name in NOT_YET or name.startswith("IO."):
            raise Refused(f"{bend_name(name)} has effects")
        try:
            params, ret = self.signature(name, erased)
        except Refused as why:
            raise Refused(f"{bend_name(name)}: {why}") from None
        outer = self.current, self.fresh, self.lets
        self.fresh, self.lets = 0, []
        f = Fn(self.unique(name), [(self.var(), t) for t in params], ret)
        self.fns[key], self.current = f, f
        try:
            env, pending, body = {}, [("var", x, t) for x, t in f.params], self.get(name)[1]
            f.tree = self.walk(body, env, pending, ret, list(erased))
        except Refused as why:
            raise Refused(f"{bend_name(name)}: {why}") from None
        finally:
            self.current, self.fresh, self.lets = outer
        self.fn_order.append(f)
        return f

    def walk(self, t, env, pending, ret, erased=()):
        """The case tree of a body applied to `pending`, which are variables, labels and tuples."""
        before, self.lets = self.lets, []
        tree = self.step(t, env, pending, ret, erased)
        for v, e in reversed(self.lets):
            tree = ("let", v, e, tree)
        self.lets = before
        return tree

    def step(self, t, env, pending, ret, erased):
        kind = t[0]
        if kind == "lam" and t[1] == "-":
            if not erased:
                raise Refused("an erased parameter in the middle of a body")
            return self.walk(t[3], {**env, t[2]: erased[0]}, pending, ret, erased[1:])
        if kind == "lam" and pending:
            return self.walk(t[3], {**env, t[2]: pending[0]}, pending[1:], ret, erased)
        if kind == "split" and pending:
            v = pending[0]
            if v[0] == "tup":
                return self.walk(t[1], env, [v[1], v[2], *pending[1:]], ret, erased)
            if v[0] != "var" or v[2] is U32:
                raise Refused("it looks inside a U32")
            arms = []
            for label, _, fields in v[2].ctors:
                names = [("var", self.var(), f) for f in fields]
                packed = ("lab", "()")
                for n in reversed(names):
                    packed = ("tup", n, packed)
                arm = self.walk(t[1], env, [("lab", label), packed, *pending[1:]], ret, erased)
                arms.append((label, [n[1] for n in names], arm))
            return ("match", v, arms)
        if kind == "switch" and pending:
            if pending[0][0] != "lab":
                raise Refused("a match on something that is not a parameter")
            _, k, hit, miss = t
            if pending[0][1] == k:
                return self.walk(hit, env, pending[1:], ret, erased)
            return self.walk(miss, env, pending, ret, erased)
        if kind == "empty":
            raise Refused("a match with a missing case")
        if kind == "app" and t[1][0] in ("lam", "split", "switch"):
            return self.walk(t[1], env, [self.bind(a, env) for _, a in t[2]] + pending, ret, erased)
        if kind == "let":
            return self.walk(t[4], {**env, t[2]: self.bind(t[3], env)}, pending, ret, erased)
        if pending:
            t, env = ("app", t, [("", ("name", f"${i}")) for i in range(len(pending))]), dict(env)
            for i, v in enumerate(pending):
                env[f"${i}"] = v
        return ("leaf", self.expr(t, env, ret))

    @staticmethod
    def of(e):
        return e[2] if e[0] == "var" else U32 if e[0] == "lit" else e[1] if e[0] == "con" else e[1].ret

    def bind(self, t, env):
        """The value of an argument, held by a variable."""
        if t[0] == "name" and t[1] in env:
            return env[t[1]]
        e = self.expr(t, env, None)
        if e[0] == "var":
            return e
        self.lets.append((("var", self.var(), self.of(e)), e))
        return self.lets[-1][0]

    def expr(self, t, env, want):
        """An expression: a variable, a literal, a constructor or a call."""
        if t[0] == "name" and t[1] in env:
            v = env[t[1]]
            if v[0] == "var":
                return v
            t = ("sval", v)
        if t[0] in ("tup", "sval"):
            if want is None:
                raise Refused("a constructor whose type is not known here")
            if want is U32:
                return self.literal(t)
            label, rest = self.pair(t, env)
            label = env[label[1]] if label[0] == "name" and label[1] in env else label
            if label[0] != "lab":
                raise Refused("a constructor that is computed")
            args = []
            for f in want.fields(label[1]):
                a, rest = self.pair(rest, env)
                args.append(self.expr(a, env, f))
            return ("con", want, label[1], args)
        if t[0] == "app" and t[1][0] == "app":
            return self.expr(("app", t[1][1], t[1][2] + t[2]), env, want)
        f, args = (t[1], t[2]) if t[0] == "app" else (t, [])
        if f[0] == "lam" and args:
            if any(q == "-" for q, _ in args) or len(args) > 9:
                raise Refused("an erased argument of a lambda")
            given = [self.bind(a, env) for _, a in args]
            while f[0] == "lam" and given:
                env = {**env, f[2]: given.pop(0)}
                f = f[3]
            env = {**env, **{f"${i}": v for i, v in enumerate(given)}}
            return self.expr(("app", f, [("", ("name", f"${i}")) for i in range(len(given))]) if given else f, env, want)
        if f[0] != "name":
            raise Refused("a match inside an expression")
        if f[1] in env:
            raise Refused("a call of a function value")
        if re.fullmatch(r"U32\.lit\d+", f[1]):
            return self.literal(self.get(f[1])[1])
        if f[1] in PRIMS:
            fn, types = Fn(PRIMS[f[1]], None, CMP if f[1] == "U32.cmp" else U32), [U32, U32]
            fn.prim = True
        else:
            fn = self.fn(f[1], [("clo", a, env) for q, a in args if q == "-"])
            types = [p for _, p in fn.params]
        args = [a for q, a in args if q != "-"]
        if len(args) != len(types):
            raise Refused(f"a call of {bend_name(f[1])} without all its arguments")
        return ("call", fn, [self.expr(a, env, p) for a, p in zip(args, types)])

    def pair(self, t, env):
        if t[0] == "name" and t[1] in env:
            t = ("sval", env[t[1]])
        if t[0] == "sval":
            t = t[1]
            if t[0] == "tup":
                return ("sval", t[1]) if t[1][0] != "lab" else t[1], ("sval", t[2])
            raise Refused("a value taken apart in an unknown way")
        if t[0] != "tup":
            raise Refused("a value taken apart in an unknown way")
        return t[1], t[2]

    def literal(self, t):
        """The number that 32 written-out bits stand for."""
        bits, end = [], ("lab", "()")
        match t:
            case ("tup", ("lab", "U32"), ("tup", word, last)) if last == end:
                while word[0] == "tup" and word[1] == ("lab", "WCon"):
                    match word[2]:
                        case ("tup", ("tup", ("lab", "True" | "False" as bit), e1), ("tup", rest, e2)) if e1 == e2 == end:
                            bits.append(bit == "True")
                            word = rest
                        case _:
                            break
                if len(bits) == 32 and word == ("tup", ("lab", "WNil"), end):
                    number = sum(b << i for i, b in enumerate(bits))
                    self.literals[number] = bits
                    return ("lit", number)
        raise Refused("it builds a U32 from bits")


# ---------------------------------------------------------------- the two specs and their agreement

def subst(e, m):
    if e[0] == "var":
        return m.get(e[1], e)
    if e[0] == "lit":
        return e
    return (*e[:-1], [subst(a, m) for a in e[-1]])


def is_prim(fn):
    return hasattr(fn, "prim")


def spec(e, layer, own=False, var=lambda v: v[1]):
    """An expression over numbers (layer "n") or over Bend's words ("b"). `own` is for the layer's own file."""
    at = "" if own else layer + "."
    if e[0] == "var":
        return var(e)
    if e[0] == "lit":
        return str(e[1]) if layer == "n" else f"{at}lit_{e[1]}"
    if e[0] == "con":
        name = e[1].written(e[2])
        if e[1] is not BOOL:
            name = (at if layer == "b" and e[1] is not CMP else "t.") + name
    else:
        name = ("w." if layer == "b" else at) + e[1].name if is_prim(e[1]) else at + e[1].name
    return f"({name} {' '.join(spec(a, layer, own, var) for a in e[-1])})" if e[-1] else name


def spec_type(ty, layer, own=False):
    if ty is U32:
        return "ℕ" if layer == "n" else "w.U32"
    if ty is BOOL:
        return "Bool"
    return f"t.{ty.name}" if layer == "n" or ty is CMP else ("" if own else "b.") + ty.name


def encode(ty, text, own=False):
    """The number-level value of a Bend value."""
    if ty in (BOOL, CMP):
        return text
    return f"(w.value {text})" if ty is U32 else f"({'' if own else 'n.'}{ty.name}_value {text})"


def pattern(v, taken):
    if v[1] not in taken:
        return v[1]
    label, names, ty = taken[v[1]]
    fields = " ".join(pattern(("var", x), taken) for x in names)
    name = ty.written(label) if ty is BOOL else "{}" + ty.written(label)
    return f"({name} {fields})" if names else name


def clauses(f):
    """Each path of the case tree: the parameters' patterns and the result, without lets."""
    def go(tree, taken, lets):
        if tree[0] == "leaf":
            yield [pattern(("var", x), taken) for x, _ in f.params], subst(tree[1], lets)
        elif tree[0] == "let":
            yield from go(tree[3], taken, {**lets, tree[1][1]: subst(tree[2], lets)})
        else:
            v = tree[1]
            if v[1] in lets:
                raise Refused(f"{f.name}: a match on a computed value")
            for label, names, arm in tree[2]:
                yield from go(arm, {**taken, v[1]: (label, names, v[2])}, lets)
    return go(f.tree, {}, {})


def agreement(e):
    """A proof that encoding the Bend-level `e` gives the number-level `e`, or None if both are the same text."""
    if e[0] == "var":
        return None
    if e[0] == "lit":
        return f"lit_{e[1]}_is"
    steps = []
    if e[0] == "call":
        lemma = ("p." if is_prim(e[1]) else "") + e[1].name + "_agrees"
        steps.append(" ".join([lemma, *(spec(a, "b") for a in e[-1])]))
    args = [(encode(Program.of(a), spec(a, "b")), spec(a, "n", var=lambda v: encode(v[2], v[1])), agreement(a))
            for a in e[-1]]
    return " ∙ ".join(steps + congruence(spec((*e[:-1], []), "n"), args)) or None


def congruence(name, args):
    """Steps that turn `name` of each argument's first text into `name` of its second, by the argument's proof."""
    done, steps = [a for a, _, _ in args], []
    for i, (_, after, proof) in enumerate(args):
        if proof:
            steps.append(f"ap (λ z. {' '.join([name, *done[:i], 'z', *done[i + 1:]])}) ({proof})")
        done[i] = after
    return steps


def by_contracts(f):
    """For a body without a match: a proof from the callees' contracts, which computes nothing.
    The default tactic would run the spec of a body without parameters."""
    seen, lets, tree = {}, {}, f.tree

    def step(name):
        seen[name] = seen.get(name, 0) + 1
        return "known." + (name if seen[name] == 1 else f"{name}-{seen[name]}")

    def go(e):
        if e[0] == "var":
            return lets.get(e[1], (f"known.args.{e[1]}", f"known.args.{e[1]}", None))
        if e[0] == "lit":
            return str(e[1]), str(e[1]), None
        args = []
        for i, a in enumerate(e[-1]):
            args.append(go(a))
            if e[0] == "con" and e[1].fields(e[2])[i] is e[1]:
                box = step("new")
                proofs = [f"{box}.ensures.value", args[-1][2]]
                args[-1] = f"{box}.result", args[-1][1], " ∙ ".join(p for p in proofs if p)
        name, steps = spec((*e[:-1], []), "n"), []
        made = clause(name, [a for a, _, _ in args])
        if e[0] == "call":
            call = step(e[1].name if e[1].name not in ("u32_add", "u32_sub", "u32_mul") else "wrapping_" + e[1].name[4:])
            made, steps = f"{call}.result", [f"{call}.ensures.value"]
        return made, clause(name, [a for _, a, _ in args]), " ∙ ".join(steps + congruence(name, args)) or None

    while tree[0] == "let":
        lets[tree[1][1]] = go(tree[2])
        tree = tree[3]
    return go(tree[1])[2] if tree[0] == "leaf" else None


def signature(f, layer, own=True):
    return " → ".join(spec_type(t, layer, own) for t in [t for _, t in f.params] + [f.ret])


def bend_spec(prog):
    out = ["-- Written by translate.py from Bend's BendTT export.",
           "from std.Bool use Bool, false, true", "use Rattle.CRATE.specs.Words as w",
           "use Rattle.CRATE.types as t", ""]
    for ty in prog.type_order:
        out.append(f"pub data {ty.name} : Type 0 where")
        for _, name, fields in ty.ctors:
            out.append(f"  {name} : " + " → ".join([spec_type(x, "b", True) for x in fields] + [ty.name]))
        out.append("")
    for number, bits in sorted(prog.literals.items()):
        word = "w.wnil"
        for bit in reversed(bits):
            word = f"(w.wcon {'true' if bit else 'false'} {word})"
        out += [f"unfoldable pub lit_{number} : w.U32", f"lit_{number} = {word[1:-1]}", ""]
    for f in prog.fn_order:
        out.append(f"abbrev pub {f.name} : {signature(f, 'b')}")
        for pats, e in clauses(f):
            pats = [p.replace("{}LT", "t.LT").replace("{}EQ", "t.EQ").replace("{}GT", "t.GT") for p in pats]
            out.append(" ".join([f.name, *pats]).replace("{}", "") + f" = {spec(e, 'b', True)}")
        out.append("")
    return "\n".join(out)


def number_spec(prog):
    out = ["-- Written by translate.py. The Bend program over numbers; proofs/Agree.antt proves that it is Bend's.",
           "from Prim.Native.Nat use suc, ℕ, ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌^◌", "from native.Bool use eqb, ltb",
           "from std.Bool use Bool, cond, false, true", "use Rattle.CRATE.types as t", "",
           "pub mod Words", "pub use Rattle.CRATE.specs.Words as words",
           "pub mod Bend", "pub use Rattle.CRATE.specs.Bend as bend",
           "",
           "abbrev pub u32_add : ℕ → ℕ → ℕ", "u32_add x y = (x + y) % 2 ^ 32", "",
           "abbrev pub u32_sub : ℕ → ℕ → ℕ", "u32_sub x y = (x + 2 ^ 32 - y) % 2 ^ 32", "",
           "abbrev pub u32_mul : ℕ → ℕ → ℕ", "u32_mul x y = x * y % 2 ^ 32", "",
           "abbrev pub u32_cmp : ℕ → ℕ → t.Cmp",
           "u32_cmp x y = cond (ltb x y) t.LT (cond (eqb x y) t.EQ t.GT)", ""]
    for ty in prog.type_order:
        out.append(f"abbrev pub {ty.name}_size : t.{ty.name} → ℕ")
        for _, name, fields in ty.ctors:
            xs = [f"x{i}" for i in range(len(fields))]
            sizes = [f"{f.name}_size {x}" for f, x in zip(fields, xs) if f in prog.type_order]
            out.append(f"{ty.name}_size {clause(f't.{name}', xs)} = suc ({' + '.join(sizes) or '0'})")
        out += ["", f"abbrev pub {ty.name}_value : b.{ty.name} → t.{ty.name}"]
        for _, name, fields in ty.ctors:
            xs = [f"x{i}" for i in range(len(fields))]
            made = clause(f"t.{name}", [encode(f, x, True) for f, x in zip(fields, xs)])
            out.append(f"{ty.name}_value {clause(f'b.{name}', xs)} = {made}")
        out.append("")
    for f in prog.fn_order:
        out.append(f"abbrev pub {f.name} : {signature(f, 'n')}")
        for pats, e in clauses(f):
            out.append(" ".join([f.name, *pats]).replace("{}", "t.") + f" = {spec(e, 'n', True)}")
        out.append("")
    return re.sub(r"\bb\.", "bend.", re.sub(r"\bw\.", "words.", "\n".join(out)))


def clause(name, xs):
    return f"({' '.join([name, *xs])})" if xs else name


def agree_proof(prog):
    out = ["-- Written by translate.py. The program over numbers computes what the Bend program computes.",
           "from Prim.Native.Nat use ◌%◌, ◌*◌, ◌+◌, ◌-◌, ◌<◌, ◌^◌, ℕ", "from std.Bool use Bool, false, true",
           "from std.Path use ap, refl, sym, ◌∙◌, ◌≡◌", "use Rattle.CRATE.crate.proofs.Words as p",
           "use Rattle.CRATE.specs as n", "use Rattle.CRATE.specs.Bend as b", "use Rattle.CRATE.specs.Words as w",
           "use Rattle.CRATE.types as t", ""]
    for number in sorted(prog.literals):
        out += [f"lit_{number}_is : w.value b.lit_{number} ≡ {number}", f"unfolding b.lit_{number}",
                f"lit_{number}_is = refl", ""]
    if prog.type_order:
        out += ["-- Every machine value whose numbers fit in 32 bits is the value of a Bend value,",
                "-- so the contracts about Bend values leave no machine value out.", ""]
    for ty in prog.type_order:
        out.append(f"pub data Fits_{ty.name} : t.{ty.name} → Type 0 where")
        cases = []
        for _, name, fields in ty.ctors:
            xs, given, pats, lets, news, eqs = [], [], [], [], [], []
            for i, f in enumerate(fields):
                x = f"x{i}"
                xs.append(x)
                if f in (BOOL, CMP):
                    given.append(f"({x} : {spec_type(f, 'n')})")
                    pats.append(x)
                    news.append(x)
                    continue
                given.append(f"{{{x} : {spec_type(f, 'n')}}}")
                pats.append(f"{{{x}}}")
                lets.append((i, f"p.word_of 32 {x} y{i}" if f is U32 else f"{f.name}_of y{i}", f))
                news.append(f"z{i}.0")
            bounds = [f"x{i} < 2 ^ 32" if f is U32 else f"Fits_{f.name} x{i}" for i, _, f in lets]
            out.append(f"  fits_{name} : " + " → ".join(
                ([" ".join(given)] if given else []) + bounds + [f"Fits_{ty.name} {clause('t.' + name, xs)}"]))
            done, steps = list(xs), []
            for i, _, f in lets:
                around = " ".join([f"t.{name}", *done[:i], "z", *done[i + 1:]])
                steps.append(f"ap (λ z. {around}) " + (f"(sym z{i}.1)" if f is U32 else f"z{i}.1"))
                done[i] = encode(f, f"z{i}.0")
            left = clause(f"fits_{name}", pats + [f"y{i}" for i, _, _ in lets])
            text = "".join(f"let z{i} = {v} in " for i, v, _ in lets)
            cases.append(f"{ty.name}_of {left} = {text}({clause('b.' + name, news)}, {' ∙ '.join(steps) or 'refl'})")
        out += ["", f"pub {ty.name}_of : {{x : t.{ty.name}}} → Fits_{ty.name} x"
                    f" → (y : b.{ty.name}) × (x ≡ n.{ty.name}_value y)", *cases, ""]
    for f in prog.fn_order:
        xs = [x for x, _ in f.params]
        given = "".join(f"({x} : {spec_type(t, 'b')}) " for x, t in f.params)
        claim = f"{encode(f.ret, clause('b.' + f.name, xs))} ≡ {clause('n.' + f.name, [encode(t, x) for x, t in f.params])}"
        out.append(f"pub {f.name}_agrees : {given + '→ ' if given else ''}{claim}")
        for pats, e in clauses(f):
            pats = [p.replace("{}LT", "t.LT").replace("{}EQ", "t.EQ").replace("{}GT", "t.GT") for p in pats]
            out.append(" ".join([f"{f.name}_agrees", *pats]).replace("{}", "b.") + f" = {agreement(e) or 'refl'}")
        out.append("")
    return "\n".join(out)


# ---------------------------------------------------------------- Rattle code

def calls(e, f):
    return e[0] in ("con", "call") and ((e[0] == "call" and e[1] is f) or any(calls(a, f) for a in e[-1]))


def tree_calls(tree, f):
    if tree[0] == "leaf":
        return calls(tree[1], f)
    if tree[0] == "let":
        return calls(tree[2], f) or tree_calls(tree[3], f)
    return any(tree_calls(arm, f) for _, _, arm in tree[2])


def uses(e, x):
    return int(e[1] == x) if e[0] == "var" else 0 if e[0] == "lit" else sum(uses(a, x) for a in e[-1])


def tree_uses(tree, x):
    """How often a path may use `x`, where a match counts as a use."""
    if tree[0] == "leaf":
        return uses(tree[1], x)
    if tree[0] == "let":
        return uses(tree[2], x) + tree_uses(tree[3], x)
    return int(tree[1][1] == x) + max(tree_uses(arm, x) for _, _, arm in tree[2])


class Code:
    """Rattle code for one function: a loop where the recursion allows it, or a recursive function."""

    def __init__(self, prog, f):
        self.f = f
        self.fresh = 1 + max((int(x[1:]) for x in [x for x, _ in f.params] + names_in(f.tree)), default=-1)
        self.tree = self.inline(f.tree)
        self.shape(self.tree)

    def var(self):
        self.fresh += 1
        return f"x{self.fresh - 1}"

    def rename(self, tree, m):
        """A copy of a helper's tree with fresh variables and its parameters replaced."""
        if tree[0] == "leaf":
            return ("leaf", subst(tree[1], m))
        if tree[0] == "let":
            v = ("var", self.var(), tree[1][2])
            return ("let", v, subst(tree[2], m), self.rename(tree[3], {**m, tree[1][1]: v}))
        arms = []
        for label, names, arm in tree[2]:
            new = [("var", self.var(), t) for t in tree[1][2].fields(label)]
            arms.append((label, [v[1] for v in new], self.rename(arm, {**m, **dict(zip(names, new))})))
        return ("match", subst(tree[1], m), arms)

    def inline(self, tree):
        """Opens `helper(.., f(..), ..)`, Bend's way to branch on a test, so that `f`'s call may become a loop."""
        if tree[0] == "let":
            return ("let", tree[1], tree[2], self.inline(tree[3]))
        if tree[0] == "match":
            return ("match", tree[1], [(k, xs, self.inline(arm)) for k, xs, arm in tree[2]])
        e = tree[1]
        g = e[1] if e[0] == "call" else None
        if g is None or g is self.f or is_prim(g) or not any(calls(a, self.f) for a in e[-1]) or tree_calls(g.tree, g):
            return tree
        m, lets = {}, []
        for (x, ty), a in zip(g.params, e[-1]):
            if calls(a, self.f):
                if x in matched(g.tree) or tree_uses(g.tree, x) > 1:
                    return tree
                m[x] = a
            elif a[0] == "var":
                m[x] = a
            else:
                m[x] = ("var", self.var(), ty)
                lets.append((m[x], a))
        tree = self.inline(self.rename(g.tree, m))
        for v, a in reversed(lets):
            tree = ("let", v, a, tree)
        return tree

    # which recursion

    def leaves(self, tree, under=()):
        """Each path's last expression, with the constructors that the path has matched."""
        if tree[0] == "leaf":
            yield tree[1], dict(under)
        elif tree[0] == "let":
            if calls(tree[2], self.f):
                yield ("con", None, None, [tree[2]]), dict(under)
            yield from self.leaves(tree[3], under)
        else:
            for label, names, arm in tree[2]:
                yield from self.leaves(arm, (*under, (tree[1][1], (label, names))))

    def shape(self, tree):
        f, tails, holes, nested, self.sizes = self.f, 0, 0, 0, []
        every = []
        for e, under in self.leaves(tree):
            every += [(c, under) for c in self_calls(e, f)]
            if e[0] == "call" and e[1] is f:
                tails += 1
                nested += any(calls(a, f) for a in e[-1])
            elif calls(e, f):
                if self.path(e) is None:
                    nested += 1
                else:
                    holes += 1
        self.nested = nested > 0
        self.kind = "plain"
        if every:
            self.sizes = self.shrinking(every)
            if holes and not nested and self.placeholder(f.ret):
                self.kind = "hole"
            elif tails and not holes:
                self.kind = "loop"
        self.recurs = self.kind == "plain" and bool(every) or self.kind == "loop" and self.nested

    def path(self, e):
        """The fields that lead to the only call of `f` in a tower of constructors."""
        if e[0] == "call" and e[1] is self.f:
            return None if any(calls(a, self.f) for a in e[-1]) else []
        if e[0] != "con" or e[1] is not self.f.ret or sum(calls(a, self.f) for a in e[-1]) != 1:
            return None
        i = next(i for i, a in enumerate(e[-1]) if calls(a, self.f))
        rest = self.path(e[-1][i])
        return None if rest is None else [(e[1], e[2], i), *rest]

    def shrinking(self, every):
        """The parameters whose total size gets smaller at each recursive call."""
        def compare(e, x, under):
            if e == ("var", x) or e[0] == "var" and e[1] == x:
                return 0
            if x not in under:
                return None
            label, names = under[x]
            if e[0] == "con" and e[2] == label and len(e[3]) == len(names) and \
                    all(compare(a, n, under) == 0 for a, n in zip(e[3], names)):
                return 0
            return 1 if any(compare(e, n, under) is not None for n in names) else None
        found = [(i, x, t) for i, (x, t) in enumerate(self.f.params) if t not in BUILT_IN.values()
                 and all(compare(c[2][i], x, under) is not None for c, under in every)]
        if not all(any(compare(c[2][i], x, under) == 1 for i, x, _ in found) for c, under in every):
            raise Refused(f"{self.f.name}: no parameter gets smaller at every recursive call")
        return [(x, t) for _, x, t in found]

    @staticmethod
    def placeholder(ty):
        for _, name, fields in ty.ctors:
            if all(f in (U32, BOOL) for f in fields):
                return clause_rt(f"{ty.name}::{name}", ["0" if f is U32 else "false" for f in fields])

    # text

    def write(self):
        f, out = self.f, []
        args = ", ".join(f"{x}: {t.name}" for x, t in f.params)
        returns = f"-> {f.ret.name}"
        value = clause("specs." + f.name, [x for x, _ in f.params])
        self.assigned = {x for e, _ in self.leaves(self.tree) for c in self_calls(e, f)
                         for (x, _), a in zip(f.params, c[2]) if a[:2] != ("var", x)}
        start = [f"    let mut {x} = {x};" for x, _ in f.params if x in self.assigned]
        live = {x: t for x, t in f.params if not t.copy}
        if self.kind == "hole":
            out += ["#[total]", f"fn {f.name}_into({args}, hole: &mut {f.ret.name})",
                    f"    ensures {{ hole.new ≡ {value} }}", "{", *start, "    let mut hole = hole;",
                    "    'go: loop {", *self.block(self.tree, live, 8), "    }", "}", ""]
            out += ["#[total]", f"fn {f.name}({args}) {returns}", f"    ensures {{ result ≡ {value} }}", "{",
                    f"    let mut out = {self.placeholder(f.ret)};",
                    f"    {f.name}_into({', '.join([x for x, _ in f.params] + ['&mut out'])});", "    out", "}", ""]
            return out
        out += ["#[total]", f"fn {f.name}({args}) {returns}", f"    ensures {{ result ≡ {value} }}", "{"]
        if self.kind == "loop":
            out += [*start, "    'go: loop {", *self.block(self.tree, live, 8), "    }"]
        else:
            out += self.block(self.tree, live, 4)
        return out + ["}", ""]

    def block(self, tree, live, deep):
        pad = " " * deep
        if tree[0] == "let":
            _, v, e, rest = tree
            live = self.used(e, live)
            if not v[2].copy:
                live = {**live, v[1]: v[2]}
            return [f"{pad}let {v[1]} = {code(e)};", *self.block(rest, live, deep)]
        if tree[0] == "match":
            _, v, arms = tree
            if v[0] != "var":
                raise Refused(f"{self.f.name}: a match on a computed value")
            if not v[2].copy:
                live = self.used(v, live)
            out = [f"{pad}match {v[1]} {{"]
            for label, names, arm in arms:
                fields = v[2].fields(label)
                name = v[2].written(label) if v[2] is BOOL else f"{v[2].name}::{v[2].written(label)}"
                shown = [x if tree_uses(arm, x) or not t.copy else "_" for x, t in zip(names, fields)]
                out.append(f"{pad}    {clause_rt(name, shown)} => {{")
                out += [f"{pad}        let {x} = *{x};" for x, t in zip(names, fields) if t is v[2]]
                more = {x: t for x, t in zip(names, fields) if not t.copy}
                out += self.block(arm, {**live, **more}, deep + 8)
                out.append(f"{pad}    }}")
            return [*out, f"{pad}}}"]
        e, f = tree[1], self.f
        left = self.used(e, live)
        out = [f"{pad}free_{t.name}({x});" for x, t in left.items()]
        if self.kind == "plain":
            return [*out, pad + code(e)]
        path = self.path(e) if self.kind == "hole" and calls(e, f) else []
        if not calls(e, f):
            return [*out, f"{pad}free_{f.ret.name}(replace(hole, {code(e)}));", f"{pad}return;"] \
                if self.kind == "hole" else [*out, f"{pad}return {code(e)};"]
        call = e
        for _, _, i in path:
            call = call[-1][i]
        steps = []
        for (x, _), a in zip(f.params, call[2]):
            if a[:2] != ("var", x):
                new = "next_" + x
                out.append(f"{pad}let {new} = {code(a)};")
                steps.append(f"{pad}{x} = {new};")
        if path:
            out.append(f"{pad}free_{f.ret.name}(replace(hole, {code(e, (f, self.placeholder(f.ret)))}));")
            for ty, label, i in path:
                shown = ["next" if j == i else "_" for j in range(len(ty.fields(label)))]
                out += [f"{pad}match hole {{",
                        f"{pad}    {clause_rt(f'{ty.name}::{ty.written(label)}', shown)} => hole = next,",
                        f"{pad}    _ => unreachable!(),", f"{pad}}}"]
        return out + steps

    def used(self, e, live):
        for x, t in live.items():
            if uses(e, x) > 1:
                raise Refused(f"{self.f.name}: a {t.name} on the heap is used more than once")
        heap = set(heap_vars(e))
        if not heap <= set(live):
            raise Refused(f"{self.f.name}: a value on the heap is used more than once")
        return {x: t for x, t in live.items() if x not in heap}

    def invariants(self):
        f, out = self.f, []
        xs = [x for x, _ in f.params]
        def at(where):
            return clause("n." + f.name, [where + x for x in xs])
        def size(where):
            return " + ".join(f"n.{t.name}_size {where}{x}" for x, t in self.sizes)
        if self.recurs:
            kinds = " → ".join([spec_type(t, "n") for _, t in f.params] + ["ℕ"])
            out += [f"abbrev pub {f.name}-size : {kinds}", " ".join([f"{f.name}-size", *xs]) + f" = {size('')}", ""]
        if self.kind == "loop":
            claim = f"{at('now.')} ≡ {at('now.args.')}"
            if self.nested:
                claim = f"({claim}) × ({size('now.')} ≤ {size('now.args.')})"
            out += record(f.name, claim, size("now."))
        if self.kind == "hole":
            out += record(f.name + "_into", f"now.hole.new ≡ {at('now.')} → now.args.hole.new ≡ {at('now.args.')}",
                          size("now."))
        return out


def record(name, claim, measure):
    return [f"abbrev pub {name} {{𝓁}} : given.{name}-given {{𝓁, _}}", f"{name} = record {{", f"  go = λ now. {claim};",
            f"  go-measure = λ now. {measure};", "}", ""]


def names_in(tree):
    if tree[0] == "leaf":
        return []
    if tree[0] == "let":
        return [tree[1][1], *names_in(tree[3])]
    return [x for _, xs, arm in tree[2] for x in [*xs, *names_in(arm)]]


def matched(tree):
    if tree[0] == "leaf":
        return set()
    if tree[0] == "let":
        return matched(tree[3])
    return {tree[1][1]}.union(*(matched(arm) for _, _, arm in tree[2]))


def self_calls(e, f):
    if e[0] in ("con", "call"):
        for a in e[-1]:
            yield from self_calls(a, f)
        if e[0] == "call" and e[1] is f:
            yield e


def heap_vars(e):
    if e[0] == "var":
        return [] if e[2].copy else [e[1]]
    return [] if e[0] == "lit" else [x for a in e[-1] for x in heap_vars(a)]


def clause_rt(name, xs):
    return f"{name}({', '.join(xs)})" if xs else name


def code(e, instead=None):
    """An expression in Rattle, where a call of `instead[0]` is written as `instead[1]`."""
    if e[0] == "var":
        return e[1]
    if e[0] == "lit":
        return f"{e[1]}u32"
    if e[0] == "call" and instead and e[1] is instead[0]:
        return instead[1]
    args = [code(a, instead) for a in e[-1]]
    if e[0] == "con":
        if e[1] is BOOL:
            return e[1].written(e[2])
        args = [f"Box::new({a})" if t is e[1] else a for t, a in zip(e[1].fields(e[2]), args)]
        return clause_rt(f"{e[1].name}::{e[1].written(e[2])}", args)
    if is_prim(e[1]) and e[1].name != "u32_cmp":
        return f"{args[0]}.wrapping_{e[1].name[4:]}({args[1]})"
    return f"{e[1].name}({', '.join(args)})"


def free_fn(ty):
    """Frees a value with a loop along each constructor's last recursive field."""
    body, deeper = [], False
    for _, name, fields in ty.ctors:
        xs = ["_" if f.copy else f"x{i + 1}" for i, f in enumerate(fields)]
        own = [i for i, f in enumerate(fields) if f is ty]
        lines = [f"free_{f.name}({'*' if f is ty else ''}{x});" for i, (x, f) in enumerate(zip(xs, fields))
                 if not f.copy and (not own or i != own[-1])]
        deeper |= len(own) > 1
        lines.append(f"x0 = *{xs[own[-1]]};" if own else "return;")
        body += [f"            {clause_rt(f'{ty.name}::{name}', xs)} => {{", *(" " * 16 + x for x in lines),
                 "            }"]
    out = ["#[total]", f"fn free_{ty.name}(x0: {ty.name}) {{", "    let mut x0 = x0;", "    'go: loop {",
           "        match x0 {", *body, "        }", "    }", "}", ""]
    size = f"n.{ty.name}_size"
    proof = [f"abbrev pub free_{ty.name}-size : t.{ty.name} → ℕ", f"free_{ty.name}-size x0 = {size} x0", ""] if deeper else []
    proof += record(f"free_{ty.name}", f"{size} now.x0 ≤ {size} now.args.x0", f"{size} now.x0")
    if not ty.recursive:
        out = [line for line in out if "let mut" not in line and "loop {" not in line]
        out.remove("    }")
        out = [line.replace("return;", "") for line in out]
        proof = []
    return out, proof


def rattle(prog, exported, printed):
    code_of = [Code(prog, f) for f in prog.fn_order]
    out = ['#![targets("x86_64-linux")]', "// Written by translate.py.", "", "use std::mem::replace;", "",
           "#[derive(Clone, Copy)]", "pub enum Cmp {", "    LT,", "    EQ,", "    GT,", "}", ""]
    inv = ["-- Written by translate.py.", "from RattleGenerated.Prelude use ThisTarget",
           "mod invariants ⦃this_target : ThisTarget⦄ where", "",
           "from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌", "from std.Bool use Bool", "from std.Path use ◌≡◌",
           "use Rattle.CRATE.crate.given as given", "use Rattle.CRATE.specs as n", "use Rattle.CRATE.types as t", ""]
    for ty in prog.type_order:
        out += ["#[derive(Clone, Copy)]"] if ty.copy else []
        out.append(f"pub enum {ty.name} {{")
        out += ["    " + clause_rt(name, [f"Box<{f.name}>" if f is ty else f.name for f in fs]) + "," for _, name, fs in ty.ctors]
        out += ["}", ""]
    out += ["#[total]", "fn u32_cmp(x: u32, y: u32) -> Cmp", "    ensures { result ≡ specs.u32_cmp x y }", "{",
            "    if x < y {", "        Cmp::LT", "    } else if x == y {", "        Cmp::EQ", "    } else {",
            "        Cmp::GT", "    }", "}", ""]
    for ty in prog.type_order:
        if not ty.copy:
            text, proof = free_fn(ty)
            out += text
            inv += proof
    for c in code_of:
        out += c.write()
        inv += c.invariants()
    lib = ["-- Written by translate.py.", "from RattleGenerated.Prelude use ThisTarget",
           "mod proofs ⦃this_target : ThisTarget⦄ where", "", "pub mod Words", "pub mod Agree", "",
           "pub from Rattle.core.specs.Lemmas.Auto use auto as default_tactic", "from std.Bool use false, true",
           "from std.Path use ap, sym, ◌∙◌, ◌≡◌", "use Rattle.CRATE.crate.needs as needs", "use Rattle.CRATE.crate.proofs.Agree as agree",
           "use Rattle.CRATE.specs as n", "use Rattle.CRATE.specs.Words as w", "use Rattle.CRATE.types as t", ""]
    for f in prog.fn_order:
        proof = by_contracts(f) if not tree_calls(f.tree, f) else None
        if proof:
            lib += [f"pub {f.name}-returns {{𝓁}} : needs.{f.name}-returns-goal {{𝓁}}", f"{f.name}-returns known = {proof}", ""]
    for f in exported:
        def low(ty, text):
            return encode(ty, text).replace("(w.", "(specs.words.").replace("(n.", "(specs.")
        bend = [(f"y{i}", x, t) for i, (x, t) in enumerate(f.params)]
        given = " ".join(f"({y} : {spec_type(t, 'b').replace('w.', 'specs.words.').replace('b.', 'specs.bend.').replace('t.', 'types.')})"
                         for y, _, t in bend)
        claim = " → ".join(([given] if given else []) + [f"{x} ≡ {low(t, y)}" for y, x, t in bend]
                           + [f"result ≡ {low(f.ret, clause('specs.bend.' + f.name, [y for y, _, _ in bend]))}"])
        args = ", ".join(f"{x}: {t.name}" for x, t in f.params)
        out += ["#[total]", f"pub fn bend_{f.name}({args}) -> {f.ret.name}", f"    ensures bend {{ {claim} }}", "{",
                f"    {f.name}({', '.join(x for x, _ in f.params)})", "}", ""]
        done, steps = [f"known.args.{x}" for _, x, _ in bend], [f"known.{f.name}.ensures.value"]
        for i, (y, _, t) in enumerate(bend):
            around = " ".join(["n." + f.name, *done[:i], "z", *done[i + 1:]])
            steps.append(f"ap (λ z. {around}) q{i}")
            done[i] = encode(t, y)
        steps.append(f"sym {clause(f'agree.{f.name}_agrees', [y for y, _, _ in bend])}")
        name = f"bend_{f.name}-returns-clause-bend"
        lib += [f"pub {name} {{𝓁}} : needs.{name}-goal {{𝓁}}",
                " ".join([name, "known", *(y for y, _, _ in bend), *(f"q{i}" for i in range(len(bend)))])
                + " = " + " ∙ ".join(steps), ""]
    out += ["#[unconfined]", "fn main() {", *(f'    println!("{{}}", bend_{f.name}());' for f in printed), "}", ""]
    notes = [f"{c.f.name}: recursive, so its depth is limited by the stack" for c in code_of if c.recurs]
    return "\n".join(out), "\n".join(inv), "\n".join(lib), notes


# ---------------------------------------------------------------- the command

def prints(term):
    """The U32 expressions that a `main` of `IO.print(U32.show(..))` lines prints."""
    if term[0] == "lam" and term[3][0] == "lam":
        term = term[3][3]
    if term[0] == "app" and term[1] == ("name", "IO.bind") and term[2][3][1][0] == "lam":
        return prints(term[2][2][1]) + prints(term[2][3][1][3])
    if term[0] == "app" and term[1] == ("name", "IO.print"):
        shown = term[2][0][1]
        if shown[0] == "app" and shown[1] == ("name", "U32.show"):
            return [shown[2][0][1]]
    raise Refused("main: only lines of IO.print(U32.show(..)) are supported")


def translate(source, folder, wanted=()):
    with tempfile.TemporaryDirectory() as scratch:
        export = pathlib.Path(scratch) / "program.bendtt"
        ran = subprocess.run(["bend", str(source), "-o", str(export)], capture_output=True, text=True)
        if ran.returncode or not export.exists():
            raise Refused(f"bend does not accept {source}:\n{ran.stdout}{ran.stderr}")
        defs = read_export(export.read_text())
    for name, text in read_export((HERE / "lib/pinned.bendtt").read_text()).items():
        if name in defs and defs[name] != text:
            raise Refused(f"Bend's definition of {bend_name(name)} is not the one that lib/WordSpecs.antt copies")

    prog, exported, printed, refused = Program(defs), [], [], []
    local = [m[1] for m in re.finditer(r"^def ([\w.]+)", source.read_text(), re.M)]
    names = {bend_name(n): n for n in defs}
    # A template is exported once for each use, as `name_qv_1`.
    own = [n for d in local if d != "main" for n in defs
           if re.fullmatch(re.escape(d.replace("_", "__")) + r"(_qv_\d+)?", n)]
    for name in wanted or own:
        try:
            exported.append(prog.fn(names.get(name, name)))
        except Refused as why:
            refused.append(str(why))
            prog.current = None
    if not wanted and "main" in local:
        try:
            for i, term in enumerate(prints(prog.get("main")[1])):
                name = f"line{i + 1}"
                prog.defs[name] = ""
                prog.parsed[name] = (("name", "U32"), term)
                printed.append(prog.fn(name))
        except Refused as why:
            refused.append(str(why))
    if refused:
        raise Refused("\n".join(dict.fromkeys(refused)))

    crate = re.sub(r"\W", "_", source.stem)
    main, invariants, proofs, notes = rattle(prog, exported + printed, printed)
    files = {
        "Rattle.json": '{"name": "CRATE", "version": "0.1.0", "crates": {"CRATE": {"path": ".", "deps": ["std"]}}}\n',
        "src/main.rt": main,
        "specs/Lib.antt": number_spec(prog),
        "specs/Bend.antt": bend_spec(prog),
        "specs/Words.antt": (HERE / "lib/WordSpecs.antt").read_text(),
        "proofs/Lib.antt": proofs,
        "proofs/Invariants.antt": invariants,
        "proofs/Agree.antt": agree_proof(prog),
        "proofs/Words.antt": (HERE / "lib/WordProofs.antt").read_text(),
    }
    for name, text in files.items():
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text.replace("CRATE", crate))
    return [f.name for f in exported], notes


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    try:
        made, remarks = translate(pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3:])
    except Refused as why:
        sys.exit(f"refused: {why}")
    print("translated:", ", ".join(made))
    for remark in remarks:
        print("note:", remark)
