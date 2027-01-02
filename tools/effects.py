#!/usr/bin/env python3
"""effects.py EXPORT: writes `Effects.antt` from the output of `bend bend/effects.bend -o EXPORT`."""
import re, subprocess, sys, tempfile
from pathlib import Path
from compile_bend import ROOT, base_terms, checked_book

def library(checked, source, prefix):
    ours = {name.replace("_", "__") for name in re.findall(r"(?m)^def (\w+)\(", source.read_text(encoding="utf8"))}

    def prefixed(name):
        return prefix + name if re.split(r"\.|_7e_", name)[0] in ours else name

    def rename(ref):
        return f'(ref "{prefixed(ref[1])}")'

    return {prefixed(name): re.sub(r'\(ref "([^"]+)"\)', rename, body)
            for name, (opaque, _, body) in checked.items() if not opaque}


def main():
    with tempfile.TemporaryDirectory() as tmp:
        checked = checked_book(sys.argv[1], ROOT / "kernel/Adapters.bendtt")
        floats = ROOT / "bend/f32.bend"
        export = Path(tmp) / "floats.bendtt"
        subprocess.run(["bend", floats, "-o", export], check=True)
        fp = library(checked_book(export), floats, "fp.")
    base = base_terms()
    found = library(checked, ROOT / "bend/effects.bend", "io.")
    for name, body in fp.items():
        if found.setdefault(name, body) != body:
            raise SystemExit(f"inconsistent shared definition: {name}")
    with open(sys.argv[1] + ".bindings", encoding="utf8") as bindings:
        aliases = {name: f'(ref "{target}")' for name, target in
                   (line.rstrip("\n").split("\t") for line in bindings)}
    found.update(aliases)
    terms, waiting = {}, ["io.emit", "io.finish", "io.status", "io.exit", "io.tell", "io.answer", "io.linux",
                          *aliases, "io.monotonic", "io.wall", "io.schedule", "io.mail__send", "io.mail__recv", "io.mail__try__send", "io.mail__try__recv"]
    while waiting:
        name = waiting.pop(0)
        if name not in terms and name not in base and name not in ("DriverPayload", "DriverPayload.arms"):
            if name not in found:
                raise SystemExit(f"no checked effect body or adapter for {name}")
            terms[name] = found[name]
            waiting += re.findall(r'\(ref "([^"]+)"\)', terms[name])
    lines = " ∷\n".join(f'    ("{name}", {term})' for name, term in terms.items())
    used = sorted({word for term in terms.values() for word in re.findall(r"[a-z]+", re.sub(r'"[^"]*"', "", term))})
    (ROOT / "compiler/src/Effects.antt").write_text(f"""-- Bend's effects as requests to the driver, and what they use. `tools/effects.py` wrote this file.

from BendMir.Bend use Book, {", ".join(used)}
from BendMir.Base use base
from std.List use [], ◌++◌, ◌∷◌

abbrev pub effects : Book
effects =
{lines} ∷ []

abbrev pub with_base : (user : Book) → Book
with_base user = base ++ (effects ++ user)
""", encoding="utf8")


if __name__ == "__main__":
    main()
