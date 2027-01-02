#!/usr/bin/env python3
"""compile_bend.py [--baseline | --default | -O3] FILE.bend OUTPUT [FUNCTION NUMBER...]

Compiles `main`, or a program whose exit status is the low byte of a call. AnTT checks the machine code, unless an option names one of
the optimizers in Rattle's `verified`, whose own proofs nobody has checked here.
"""
import hashlib, os, pathlib, re, struct, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CAPACITY = 2**29  # in words of 8 bytes


def terms_in(file):
    lines = (ROOT / "compiler/src" / file).read_text(encoding="utf8").splitlines()
    return dict(re.match(r'\s*\("([^"]+)", (.*)\) ∷', line).groups()
                for line in lines if re.match(r'\s*\("', line))


def base_terms():
    return terms_in("Base.antt")


# The local namespace in Bend 2.0.40 is relative to the entry file's real directory.
CLOCK_FILES = {
    "time.bend": "d355b7547b0cdd467a3ad0b79909413d3dd20d60f0e30881fd39afe1964a69c5",
    "effs/time.c": "61ae7d815984cacc340fddcaaad5b7c46ee3ae31c220c346ab937f251abdbc22",
    "effs/time.js": "c720fa2df363bed4f5f72ceb1f0d76a8bf07507a04cc9c2ac2dd38edccf16c29",
}


def local_clocks(source, export):
    root = pathlib.Path(source).resolve().parent
    names = re.findall(r"(?m)^opaque (\S+)_3a_(?:mono|wall)\.raw :", export.read_text(encoding="utf8"))
    for name in sorted(set(names)):
        path = re.sub(r"__|_(2d|2e|2f)_", lambda m: chr(int(m[1], 16)) if m[1] else "_", name)
        if not re.fullmatch(r"(?:\.\./)*(?:[A-Za-z_][A-Za-z0-9_-]*/)*time", path):
            continue
        folder = (root / path).parent
        if all((folder / file).is_file() and hashlib.sha256((folder / file).read_bytes()).hexdigest() == digest
               for file, digest in CLOCK_FILES.items()):
            yield name + "_3a_"


def checked_book(export, adapters=None, link=False, source=None):
    env = dict(os.environ, LEAN_PATH=str(ROOT / "build/kernel"), BENDTT_EXPORT=str(export))
    env.pop("BENDTT_ADAPTERS", None)
    env.pop("BENDTT_LINK", None)
    if link:
        env["BENDTT_LINK"] = env["LEAN_PATH"]
        env["BENDTT_CLOCKS"] = "\t".join(local_clocks(source, export)) if source else ""
    if adapters is not None:
        env["BENDTT_ADAPTERS"] = str(adapters)
    subprocess.run(["lean", str(ROOT / "kernel/Export.lean")], env=env, check=True)
    with open(str(export) + ".checked", encoding="utf8") as rows:
        return {k: (opaque == "true", kind, body) for k, opaque, kind, body in
                (line.rstrip("\n").split("\t") for line in rows)}


def library_names(source):
    definitions = re.findall(r"(?m)^def (\w+)\(", (ROOT / "bend" / source).read_text(encoding="utf8"))
    names = {name.replace("_", "__") for name in definitions}
    text = (ROOT / "build/kernel" / source).with_suffix(".bendtt").read_text(encoding="utf8")
    return "\t".join(k for k in re.findall(r"(?m)^(?:opaque )?(\S+) :", text)
                     if re.split(r"\.|_7e_", k)[0] in names)


def reachable(export, call, source=None):
    ours = base_terms() | terms_in("Effects.antt")
    manifest = ["\t".join(call), library_names("effects.bend"), library_names("f32.bend")]
    pathlib.Path(str(export) + ".link").write_text("\n".join(manifest), encoding="utf8")
    found = checked_book(export, link=True, source=source)
    terms = {}
    for name, (_, _, body) in found.items():
        if name not in ours:
            terms[name] = body
        elif body != ours[name]:
            raise SystemExit(f"{name} differs from the definition that the proofs use")
    return terms


def module(terms, projection, only_mir):
    entries = "".join(f'("{name}", {term}) ∷\n    ' for name, term in terms.items())
    return f"""from BendMir.LimbProgram use Output, divide, entry, left_by, literal, minus, modulo, more, narrow, output, preserve, program, right_by, times, total, twice_nat, word
from BendMir.LimbBook use limbs
from BendMir.Behaves use exit_term
from BendMir.Callback use op
from BendMir.Scope use closed
from Prim.Native.Nat use ℕ
from RattleLanguage.Syntax use Function
from RattleMini.Source use Source
from RattleLinuxInputs.Inputs use Inputs, are_possible
from BendMir.Source use Source as Execution
from std.Bool use true
from BendMir.Bend use
    Book, Evaluates, all, ann, app, efq, enu, eql, erased, get, lab, lam, lett, many, mat, min, once, prj, ref, rfl,
    rwt, sig, tup, typ, var
from BendMir.Effects use with_base
from BendMir.Emit use crate_of, main_from, main_of, routines_of, source_of
from BendMir.Mir use paged, payload
from std.List use List, [], ◌++◌, ◌∷◌
from std.Option use none, some
from std.Path use refl, ◌≡◌

abbrev pub user : Book
user =
    {entries}[]

abbrev pub book : Book
book = with_base user

{projection}
abbrev pub compiled_book : Book
compiled_book = with_base compiled_user

{MIR if only_mir else MACHINE_CODE}"""


# `is_compiled` has AnTT check that the compiler accepts the program.
MACHINE_CODE = f"""abbrev pub capacity : ℕ
capacity = {CAPACITY}

abbrev pub main : Function
main = elim (main_from compiled_book (routines_of compiled_book "io.start") capacity) [
  | some f ↦ f
  | none ↦ main_of [] [] 0
]

pub is_compiled : main_from compiled_book (routines_of compiled_book "io.start") capacity ≡ some main
is_compiled = refl

abbrev pub value : Source
value = source_of main
"""

# No numbers if the compiler refuses the program.
MIR = f"""abbrev pub mir : List ℕ
mir = elim (main_from compiled_book (routines_of compiled_book "io.start") {CAPACITY}) [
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
    return subprocess.run(["docker", "exec", "-e", "ANTT_PROCESS_MEMORY", "-e", "ANTT_LARGE_STACK", *command], check=True, **options)


def main():
    sys.set_int_max_str_digits(0)
    options = [word for word in sys.argv[1:] if word in ("--baseline", "--default", "-O3")]
    source, output, *call = [word for word in sys.argv[1:] if word not in options]
    if any(int(number) not in range(2**32) for number in call[1:]):
        raise SystemExit("an argument does not fit U32")
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as temp:
        work = pathlib.Path(temp)
        mounted = pathlib.Path("/work") / work.relative_to(ROOT)
        export = work / "program.bendtt"
        subprocess.run(["bend", source, "-o", str(export)], check=True)
        terms = reachable(export, call, source)
        projection = export.with_suffix(".bendtt.projection").read_text(encoding="utf8")
        (work / "program.antt").write_text(module(terms, projection, bool(options)), encoding="utf8")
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
