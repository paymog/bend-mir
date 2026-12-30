#!/usr/bin/env python3
"""Translates and proves the samples, compares them with Bend, and plants bugs that must be refused.

Needs the Rattle Foundation's rattle-x86_64-linux 0.1.0-preview.4 unpacked in .toolchain/, and:
docker run -d --name bend-mir --platform linux/amd64 -v "$PWD:/work" python:3.12-slim-bookworm sleep infinity
"""
import concurrent.futures
import pathlib
import subprocess
import tempfile

import translate

ROOT = pathlib.Path(__file__).resolve().parent
TOOL = "/work/.toolchain/rattle-x86_64-linux/cargo-rattle"
SAMPLES = ["spike", "shapes", "more", "long"]  # long: lists of up to 12.6 million items

BUGS = [
    ("wrong constant", "spike", "src/main.rt", "wrapping_mul(31u32)", "wrapping_mul(33u32)"),
    ("swapped arguments", "spike", "src/main.rt", "mix(x1, x2)", "mix(x2, x1)"),
    ("wrong comparison", "shapes", "src/main.rt", "if x < y {", "if x <= y {"),
    ("wrong item in a new list", "shapes", "src/main.rt", "x1.wrapping_add(1u32)", "x1"),
    ("memory leak", "shapes", "src/main.rt", "free_Tree(*x1);", ""),
    ("use after free", "shapes", "src/main.rt", "free_List(replace(hole, x1));", "free_List(x1); free_List(replace(hole, x1));"),
    ("children not swapped", "shapes", "src/main.rt", "Box::new(mirror(x3)), x2, Box::new(mirror(x1))",
     "Box::new(mirror(x1)), x2, Box::new(mirror(x3))"),
    ("wrong Bend-level spec", "shapes", "specs/Bend.antt", "(Node (mirror x3) x2 (mirror x1))",
     "(Node (mirror x1) x2 (mirror x3))"),
    ("wrong bit-level carry", "spike", "specs/Words.antt", "carry_bit true b c = or b c", "carry_bit true b c = and b c"),
]

LISTS = "xs: List<&1, U32>, ys: List<&1, U32>"
REFUSALS = [
    ("the type Nat", "def f(n: Nat) -> U32:\n  match n:\n    case 0n:\n      0\n    case 1n+p:\n      f(p)\n"),
    ("a function as a value", "def f(g: U32 -> U32) -> U32:\n  g(1)\n"),
    ("used more than once", "type T is Data:\n  A{}\n  B{t: T}\ndef pair(a: T, b: T) -> T:\n  match a:\n    case A{}:\n      b\n"
                            "    case B{t}:\n      B{pair(t, b)}\ndef f(+t: T) -> T:\n  pair(t, t)\n"),
    ("no parameter gets smaller", f"def f({LISTS}) -> U32:\n  match xs ys:\n    case Nil{{}} _:\n      0\n"
                                  "    case Con{h, t} Nil{}:\n      f(t, Con{h, Con{1, Nil{}}})\n"
                                  "    case Con{h, t} Con{i, u}:\n      f(Con{h, t}, u)\n"),
    ("U32.div", "def f(a: U32, b: U32) -> U32:\n  (a / b : U32)\n"),
]


def inside(folder, *command):
    where = "/work/" + str(folder.relative_to(ROOT))
    return subprocess.run(["docker", "exec", "-w", where, "bend-mir", *command], capture_output=True, text=True)


def scratch():
    return pathlib.Path(tempfile.mkdtemp(dir=ROOT / "build"))


def sample(name):
    folder = scratch()
    translate.translate(ROOT / f"bend/{name}.bend", folder)
    proof = inside(folder, TOOL, "prove", "--no-cache", "-q")
    assert proof.returncode == 0, proof.stderr
    ran = inside(folder, f"target/prove/bin/{name}")
    native = folder / "native"
    subprocess.run(["bend", f"bend/{name}.bend", "-o", str(native)], cwd=ROOT, check=True, capture_output=True)
    want = subprocess.run([str(native)], check=True, capture_output=True, text=True).stdout
    assert (ran.returncode, ran.stdout) == (0, want), (name, ran, want)
    return f"proved, and prints what Bend prints: {name}: {' '.join(want.split())}"


def bug(case):
    name, program, file, old, new = case
    folder = scratch()
    translate.translate(ROOT / f"bend/{program}.bend", folder)
    text = (folder / file).read_text()
    assert old in text, name
    (folder / file).write_text(text.replace(old, new, 1))
    proof = inside(folder, TOOL, "prove", "-q", "--no-unfold")
    first = next((line for line in proof.stderr.splitlines() if line.startswith("error")), "")
    assert proof.returncode == 101 and first, (name, proof)
    return f"refused by the prover: {name}: {first[:90]}"


def refusal(case):
    reason, text = case
    source = scratch() / "program.bend"
    source.write_text("import Base\n\n" + text)
    try:
        translate.translate(source, source.parent)
    except translate.Refused as why:
        assert reason in str(why) and "does not accept" not in str(why), (reason, str(why))
        return f"refused by the translator: {why}"
    raise AssertionError(f"not refused: {reason}")


def changed_base():
    home, translate.HERE = translate.HERE, scratch()
    (translate.HERE / "lib").mkdir()
    pinned = (home / "lib/pinned.bendtt").read_text()
    (translate.HERE / "lib/pinned.bendtt").write_text(pinned.replace("(Bool.not (Bool.xor x0 x1))", "(Bool.xor x0 x1)"))
    try:
        translate.translate(ROOT / "bend/spike.bend", scratch())
    except translate.Refused as why:
        return f"refused by the translator: {why}"
    finally:
        translate.HERE = home
    raise AssertionError("a changed Base was not refused")


def main():
    (ROOT / "build").mkdir(exist_ok=True)
    for case in REFUSALS:
        print(refusal(case))
    print(changed_base())
    for name in SAMPLES:
        print(sample(name), flush=True)
    with concurrent.futures.ThreadPoolExecutor(3) as pool:
        for line in pool.map(bug, BUGS):
            print(line, flush=True)


if __name__ == "__main__":
    main()
