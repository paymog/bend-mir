#!/usr/bin/env python3
"""compile_bend.py [--full] [--baseline | --default | -O3] FILE.bend OUTPUT FUNCTION NUMBER...

Compiles one call with the verified compiler. AnTT checks the machine code, unless an option names one of
the optimizers in Rattle's `verified`, whose own proofs nobody has checked here.
"""
import pathlib, re, struct, subprocess, sys

import book

ROOT = pathlib.Path(__file__).resolve().parent.parent
CAPACITY = 2**29  # in words of 8 bytes
LITERAL = re.compile(r"U32\.lit\d+")


def base_terms():
    lines = (ROOT / "compiler/src/Base.antt").read_text().splitlines()
    return dict(re.match(r'\s*\[?\s*\("([^"]+)", (.*)\)', line).groups()
                for line in lines if re.match(r'\s*\[?\s*\("', line))


def definitions(text):
    found, base = book.bodies(text), base_terms()
    for name, term in base.items():
        if name in found and book.body(found, name) != term:
            raise SystemExit(f"{name} differs from the definition that the proofs use")
    return found, base


def program(text, entry):
    """The definitions that `entry` needs, and its functions with each caller before its callees."""
    found, base = definitions(text)
    terms, order, open_names = {}, [], []

    def visit(name):
        if name in open_names:
            raise SystemExit(f"{name} calls itself, which the compiler does not take")
        if name in terms or name in base:
            return
        if name not in found:
            raise SystemExit(f"no definition of {name}")
        open_names.append(name)
        terms[name] = book.body(found, name)
        if not LITERAL.fullmatch(name):
            for callee in re.findall(r'\(ref "([^"]+)"\)', terms[name]):
                visit(callee)
            order.insert(0, name)
        open_names.pop()

    visit(entry)
    return terms, order


def module(terms, order, numbers):
    entries = "".join(f'("{name}", {term}) ∷\n    ' for name, term in terms.items())
    names = "".join(f'"{name}" ∷ ' for name in order)
    return f"""from Prim.Native.Nat use ℕ
from Prim.Native.String use String
from RattleMini.Source use Source
from BendMir.Bend use
    Book, ann, app, efq, erased, lab, lam, many, mat, once, prj, ref, tup, var
from BendMir.Function use Def, arity
from BendMir.Mir use payload
from BendMir.Program use crate_of, source_of
from BendMir.Read use read_program
from BendMir.Source use with_base
from native.List use length
from std.List use List, [], ◌∷◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

abbrev user : Book
user =
    {entries}[]

abbrev names : List String
names = {names}[]

abbrev defs : List Def
defs = elim (read_program (with_base user) names) [ some found ↦ found | none ↦ [] ]

abbrev arguments : List ℕ
arguments = {"".join(f"{number} ∷ " for number in numbers)}[]

is_read : read_program (with_base user) names ≡ some defs
is_read = refl

takes_them : arity defs (length defs) ≡ some (length arguments)
takes_them = refl

abbrev pub value : Source
value = source_of defs arguments

abbrev pub mir : List ℕ
mir = payload (crate_of defs arguments)
"""


def reachable(text, entry):
    (found, base), terms, waiting = definitions(text), {}, [entry]
    while waiting:
        name = waiting.pop()
        if name in terms or name in base:
            continue
        if name not in found:
            raise SystemExit(f"no definition of {name}")
        terms[name] = book.body(found, name)
        waiting += re.findall(r'\(ref "([^"]+)"\)', terms[name])
    return terms


def full_module(terms, entry, numbers):
    entries = "".join(f'("{name}", {term}) ∷\n    ' for name, term in terms.items())
    return f"""from Prim.Native.Nat use ℕ
from RattleLanguage.Syntax use Function
from RattleMini.Source use Source
from BendMir.Bend use
    Book, all, ann, app, efq, enu, eql, erased, lab, lam, lett, many, mat, min, once, prj, ref, rfl,
    rwt, sig, tup, typ, var
from BendMir.Emit use crate_of, main_from, main_of, routines_of, source_of
from BendMir.Evaluation use with_base
from BendMir.Mir use payload
from std.List use List, [], ◌∷◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

abbrev user : Book
user =
    {entries}[]

abbrev book : Book
book = with_base user

abbrev arguments : List ℕ
arguments = {"".join(f"{number} ∷ " for number in numbers)}[]

abbrev main : Function
main = elim (main_from book (routines_of book "{entry}" {len(numbers)}) {CAPACITY} arguments) [
  | some f ↦ f
  | none ↦ main_of [] [] 0 []
]

is_compiled : main_from book (routines_of book "{entry}" {len(numbers)}) {CAPACITY} arguments ≡ some main
is_compiled = refl

abbrev pub value : Source
value = source_of main

abbrev pub mir : List ℕ
mir = payload (crate_of main)
"""


def checksum(data):
    """`hash_of` in Rattle's `encoding/specs/Checksum.antt`."""
    mask, for_word, for_state = 2**64 - 1, 0xD6B14C937E25A8F7, 0x8F3AD52C69E41B7D

    def mix(state, word):
        x = state ^ word * for_word & mask
        return (x << 29 | x >> 35) * for_state & mask

    padded = data + bytes(32 - len(data) % 32)
    state = len(data)
    lanes = [for_state] * 4
    for start in range(0, len(padded), 32):
        lanes = [mix(lane, word) for lane, word in zip(lanes, struct.unpack_from("<4Q", padded, start))]
    for lane in lanes:
        state = mix(state, lane)
    return struct.pack("<Q", state)


def container(*command, **options):
    return subprocess.run(["docker", "exec", *command], check=True, **options)


def main():
    options = [word for word in sys.argv[1:] if word in ("--full", "--baseline", "--default", "-O3")]
    source, output, entry, *numbers = [word for word in sys.argv[1:] if word not in options]
    if any(int(number) not in range(2**32) for number in numbers):
        raise SystemExit("an argument does not fit U32")
    export = ROOT / "build/program.bendtt"
    subprocess.run(["bend", source, "-o", str(export)], check=True)
    export = export.read_text(encoding="utf8")
    if "--full" in options:
        options.remove("--full")
        text = full_module(reachable(export, entry), entry, numbers)
    else:
        text = module(*program(export, entry), numbers)
    (ROOT / "build/program.antt").write_text(text, encoding="utf8")
    assemble = ["bend-mir", "bash", "/work/tools/assemble.sh", "/work/build/program.antt"]
    if not options:
        container(*assemble, f"/work/{output}")
        return
    container(*assemble, "/work/build/program.numbers", "mir")
    listing = (ROOT / "build/program.numbers").read_text()
    no_hints = b"\0" + checksum(b"\0")
    rope = b"\1" + struct.pack("<Q", len(no_hints)) + no_hints + bytes(8)
    payload = bytes(int(number) for number in re.findall(r"\d+", listing)) + rope
    mir = payload + checksum(payload)
    chosen = [option for option in options if option != "--default"]
    built = container("-i", "bend-mir", "/work/build/rattle/rattle/build/verified/verified", "compile",
                      "--unproved", *chosen, input=mir, stdout=subprocess.PIPE).stdout
    target = ROOT / output
    target.write_bytes(built)
    target.chmod(0o755)


if __name__ == "__main__":
    main()
