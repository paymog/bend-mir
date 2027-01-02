#!/usr/bin/env python3
"""effects.py EXPORT: writes `Effects.antt` from the output of `bend bend/effects.bend -o EXPORT`."""
import re, sys

import book
from compile_bend import ROOT, base_terms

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


def main():
    text = open(sys.argv[1], encoding="utf8").read()
    found, base = book.bodies(text), base_terms()
    source = (ROOT / "bend/effects.bend").read_text(encoding="utf8")
    ours = {name.replace("_", "__") for name in re.findall(r"(?m)^def (\w+)\(", source)}
    is_ours = lambda name: re.split(r"\.|_7e_", name)[0] in ours
    prefixed = lambda word: f"io.{word[0]}" if is_ours(word[0]) else word[0]
    found = {re.sub(r"^.*$", prefixed, name): re.sub(r"(?<![.\w])[A-Za-z_][\w.]*", prefixed, body)
             for name, body in found.items()}
    found |= WRAPPERS | {name: f"io.{ours}" for name, ours in EFFECTS.items()}
    terms, waiting = {}, [*WRAPPERS, *EFFECTS, "io.monotonic", "io.wall"]
    while waiting:
        name = waiting.pop(0)
        if name not in terms and name not in base:
            terms[name] = book.body(found, name)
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
