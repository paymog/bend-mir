#!/usr/bin/env python3
"""compile_bend.py [--baseline | --default | -O3] FILE.bend OUTPUT [FUNCTION NUMBER...]

Compiles `main`, or a program whose exit status is the low byte of a call. AnTT checks the machine code, unless an option names one of
the optimizers in Rattle's `verified`, whose own proofs nobody has checked here.
"""
import os, pathlib, re, struct, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CAPACITY = 2**29  # in words of 8 bytes


# The foreign definitions that `Effects.antt` has a body for, by the end of the name and the type.
CLOCKS = {"mono.raw": "io.monotonic", "wall.raw": "io.wall"}
CLOCK = '(app erased (ref "IO") (app erased (app erased (ref "Pair") (ref "U32")) (app erased (app erased (ref "Pair") (ref "U32")) (ref "U32"))))'


def terms_in(file):
    lines = (ROOT / "compiler/src" / file).read_text(encoding="utf8").splitlines()
    return dict(re.match(r'\s*\("([^"]+)", (.*)\) ∷', line).groups()
                for line in lines if re.match(r'\s*\("', line))


def base_terms():
    return terms_in("Base.antt")


def checked_book(export, adapters=None):
    env = dict(os.environ, LEAN_PATH=str(ROOT / "build/kernel"), BENDTT_EXPORT=str(export))
    env.pop("BENDTT_ADAPTERS", None)
    if adapters is not None:
        env["BENDTT_ADAPTERS"] = str(adapters)
    subprocess.run(["lean", str(ROOT / "kernel/Export.lean")], env=env, check=True)
    with open(str(export) + ".checked", encoding="utf8") as rows:
        return {k: (opaque == "true", kind, body) for k, opaque, kind, body in
                (line.rstrip("\n").split("\t") for line in rows)}


def reachable(found, entry, numbers):
    ours = base_terms() | terms_in("Effects.antt")
    target = entry or "main"
    if target not in found:
        raise SystemExit(f"Bend did not export {target}")
    kind = found[target][1]
    if entry is None:
        if not kind.startswith('(app erased (ref "IO") '):
            raise SystemExit("`main` isn't an IO program, so name a function to call")
        start = '(app once (ref "io.finish") (app once (app erased (ref "main") (lab "()")) (ref "io.emit")))'
    else:
        call = f'(ref "{entry}")'
        for number in numbers:
            arg = re.fullmatch(r'\(all (once|many) \(ref "U32"\) (.*)\)', kind)
            if not arg:
                raise SystemExit(f"{entry} does not take these U32 arguments")
            kind = arg[2]
            call = f"(app {arg[1]} {call} (u32_term {int(number)}))"
        if kind != '(ref "U32")':
            raise SystemExit(f"the call to {entry} does not return U32")
        start = f'(tup once (lab "Exit") (tup once {call} (lab "()")))'
    terms, waiting = {"io.start": start}, [target]
    while waiting:
        name = waiting.pop()
        if name in terms:
            continue
        clock = CLOCKS.get(name.rpartition("_3a_")[2])
        if name in found and found[name][:2] == (True, CLOCK) and clock:
            terms[name] = f'(ref "{clock}")'
            continue
        if name in ours:
            if name in found and not found[name][0] and found[name][2] != ours[name]:
                raise SystemExit(f"{name} differs from the definition that the proofs use")
            continue
        if name not in found:
            raise SystemExit(f"no definition of {name}")
        if found[name][0]:
            raise SystemExit(f"{name} is foreign code, which this compiler doesn't have")
        terms[name] = found[name][2]
        waiting += re.findall(r'\(ref "([^"]+)"\)', terms[name])
    return terms


def module(terms, only_mir):
    entries = "".join(f'("{name}", {term}) ∷\n    ' for name, term in terms.items())
    return f"""from Prim.Native.Nat use ℕ
from RattleLanguage.Syntax use Function
from RattleMini.Source use Source
from BendMir.Bend use
    Book, all, ann, app, efq, enu, eql, erased, lab, lam, lett, many, mat, min, once, prj, ref, rfl,
    rwt, sig, tup, typ, var
from BendMir.Effects use with_base
from BendMir.Emit use crate_of, main_from, main_of, routines_of, source_of
from BendMir.Mir use paged, payload
from BendMir.Numbers use u32_term
from std.List use List, [], ◌∷◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

abbrev pub user : Book
user =
    {entries}[]

abbrev pub book : Book
book = with_base user

{MIR if only_mir else MACHINE_CODE}"""


# `is_compiled` has AnTT check that the compiler accepts the program.
MACHINE_CODE = f"""abbrev pub capacity : ℕ
capacity = {CAPACITY}

abbrev pub main : Function
main = elim (main_from book (routines_of book "io.start") capacity) [
  | some f ↦ f
  | none ↦ main_of [] [] 0
]

pub is_compiled : main_from book (routines_of book "io.start") capacity ≡ some main
is_compiled = refl

abbrev pub value : Source
value = source_of main
"""

# No numbers if the compiler refuses the program.
MIR = f"""abbrev pub mir : List ℕ
mir = elim (main_from book (routines_of book "io.start") {CAPACITY}) [
  | some f ↦ paged (payload (crate_of f))
  | none ↦ []
]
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
    sys.set_int_max_str_digits(0)
    options = [word for word in sys.argv[1:] if word in ("--baseline", "--default", "-O3")]
    source, output, *call = [word for word in sys.argv[1:] if word not in options]
    entry, numbers = (call[0], call[1:]) if call else (None, [])
    if any(int(number) not in range(2**32) for number in numbers):
        raise SystemExit("an argument does not fit U32")
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as temp:
        work = pathlib.Path(temp)
        mounted = pathlib.Path("/work") / work.relative_to(ROOT)
        export = work / "program.bendtt"
        subprocess.run(["bend", source, "-o", str(export)], check=True)
        terms = reachable(checked_book(export), entry, numbers)
        (work / "program.antt").write_text(module(terms, bool(options)), encoding="utf8")
        assemble = ["bend-mir", "bash", "/work/tools/assemble.sh", str(mounted / "program.antt")]
        if not options:
            container(*assemble, str(mounted / "program"))
            (work / "program").replace(ROOT / output)
            return
        container(*assemble, str(mounted / "program.numbers"), "mir")
        listing = (work / "program.numbers").read_text()
    no_hints = b"\0" + checksum(b"\0")
    rope = b"\1" + struct.pack("<Q", len(no_hints)) + no_hints + bytes(8)
    pages = [int(number) for number in re.findall(r"\d+", listing)]
    if not pages:
        raise SystemExit("the compiler refuses the program")
    data = b"".join(page.to_bytes(512, "little") for page in pages).rstrip(b"\0")
    payload = data[:-1] + rope
    mir = payload + checksum(payload)
    chosen = [option for option in options if option != "--default"]
    built = container("-i", "bend-mir", "/work/build/rattle/rattle/build/verified/verified", "compile",
                      "--unproved", *chosen, input=mir, stdout=subprocess.PIPE).stdout
    target = ROOT / output
    target.write_bytes(built)
    target.chmod(0o755)


if __name__ == "__main__":
    main()
