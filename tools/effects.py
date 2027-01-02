#!/usr/bin/env python3
"""effects.py EXPORT: writes `Effects.antt` from the output of `bend bend/effects.bend -o EXPORT`."""
import re, subprocess, sys, tempfile
from pathlib import Path
from compile_bend import ROOT, base_terms, checked_book

# The requests to the driver. `io.finish` turns the value of a whole program into one.
WRAPPERS = {
    "io.emit": "λx0 => (.Emit, (x0, ()))",
    "io.finish": "λ{(,): λ{.Emit: λx0 => (.Exit, (io.zero, ())); λ{.Exit: λ{(,): λx0 => λx1 => (io.status x0)}; "
                 "λ{.Halt: λ{(,): λx0 => λ{(,): λx1 => λx2 => (io.tell (io.utf8 x1 io.line) λx3 => (io.status x0))}}; "
                 "λx0 => λx1 => (x0, x1)}}}}",
    "io.status": "λ+x0 => (io.exit (U32.is__lt x0 io.statuses) x0)",
    "io.exit": "λ{(,): λ{.True: λx0 => λx1 => (.Exit, (x1, ())); λ{.False: λx0 => λx1 => "
               "(io.tell io.refusal λx2 => (.Exit, (io.first, ()))); λ{}}}}",
    "io.tell": "λx0 => λx1 => (.io.linux, (io.zero, (io.second, (io.zero, (io.zero, (io.zero, (x0, (x1, ()))))))))",
    "io.answer": "λx0 => λ{(,): λx1 => λ{(,): λx2 => λx3 => (io.finish (x0 (.Reply, (x1, (x2, (x3, ()))))))}}",
    "io.linux": "λx0 => λx1 => λx2 => λx3 => λx4 => λx5 => λ-x6 => λx7 => "
                "(.io.linux, (x0, (x1, (x2, (x3, (x4, (x5, ((io.answer x7), ()))))))))",
    "File": "U32",
    "Socket": "U32", "Listener": "U32",
}
# Bend's names for the effects in `bend/effects.bend`, as the export writes them.
EFFECTS = {
    "IO.print": "print", "IO.write": "write", "IO.print__err": "print__err", "IO.now": "now",
    "IO.random__u32": "random__u32", "IO.sleep": "sleep",
    "TCP.listen": "listen", "TCP.connect": "connect", "TCP.accept": "accept",
    "TCP.send": "send", "TCP.send__bytes": "send__bytes", "TCP.recv": "recv", "TCP.recv__bytes": "recv__bytes",
    "UDP.bind": "udp__bind", "Socket.close": "close", "Listener.close": "close",
    "IO.args": "args", "IO.args__bytes": "args__bytes", "IO.get__env": "get__env",
    "File.open": "open", "File.open__bytes": "open__bytes", "File.read": "read",
    "File.read__line": "read__line", "File.read__bytes": "read__bytes", "File.read__at": "read__at",
    "File.size": "size", "File.write": "write__text", "File.write__bytes": "write__bytes",
    "File.write__at": "write__at", "File.close": "close",
}


FLOATS = {
    "bits": "raw", "abs": "absolute", "neg": "neg",
    "to__u32": "integer", "from__nat": "from__nat",
    **{op: op for op in ("add", "sub", "mul", "div", "mod", "floor", "ceil", "trunc", "sqrt")},
    **{f"is__{op}": op for op in ("eq", "ne", "lt", "le", "gt", "ge")},
}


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
        adapters = Path(tmp) / "adapters"
        adapters.write_text("\n".join(f"{k}\t{v}" for k, v in WRAPPERS.items()), encoding="utf8")
        checked = checked_book(sys.argv[1], adapters)
        wrappers = dict(line.split("\t") for line in adapters.with_suffix(".terms").read_text(encoding="utf8").splitlines())
        floats = ROOT / "bend/f32.bend"
        export = Path(tmp) / "floats.bendtt"
        subprocess.run(["bend", floats, "-o", export], check=True)
        fp = library(checked_book(export), floats, "fp.")
    base = base_terms()
    found = library(checked, ROOT / "bend/effects.bend", "io.")
    for name, body in fp.items():
        if found.setdefault(name, body) != body:
            raise SystemExit(f"inconsistent shared definition: {name}")
    aliases = {name: f'(ref "io.{target}")' for name, target in EFFECTS.items()}
    aliases.update({f"F32.{name}": f'(ref "fp.{target}")' for name, target in FLOATS.items()})
    aliases["U32.to__f32"] = '(ref "fp.from__word")'
    found |= wrappers | aliases
    terms, waiting = {}, [*WRAPPERS, *aliases, "io.monotonic", "io.wall"]
    while waiting:
        name = waiting.pop(0)
        if name not in terms and name not in base:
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
