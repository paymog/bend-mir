#!/usr/bin/env python3
"""effects.py EXPORT: writes `Effects.antt` from the output of `bend bend/effects.bend -o EXPORT`."""
import re, sys

import book
from compile_bend import ROOT, base_terms

# Each effect as a request that holds what to do next. `io.finish` turns the value of a whole program into one.
WRAPPERS = {
    "io.emit": "λx0 => (.Emit, (x0, ()))",
    "io.finish": "λ{(,): λ{.Emit: λx0 => (.Exit, (io.zero, ())); λ{.Exit: λ{(,): λx0 => λx1 => (io.status x0)}; "
                 "λ{.Halt: λ{(,): λx0 => λ{(,): λx1 => λx2 => "
                 "(.io.write, (io.second, ((io.utf8 x1 io.line), (λx3 => (io.status x0), ()))))}}; "
                 "λx0 => λx1 => (x0, x1)}}}}",
    "io.status": "λ+x0 => (io.exit (U32.is__lt x0 io.statuses) x0)",
    "io.exit": "λ{(,): λ{.True: λx0 => λx1 => (.Exit, (x1, ())); λ{.False: λx0 => λx1 => "
               "(.io.write, (io.second, (io.refusal, (λx2 => (.Exit, (io.first, ())), ())))); λ{}}}}",
    "io.next": "λx0 => λx1 => (io.finish (x0 (.Unit, ())))",
    "io.out": "λx0 => λx1 => λx2 => (.io.write, (x0, (x1, ((io.next x2), ()))))",
    "io.time": "λx0 => λ{(,): λx1 => λ{(,): λx2 => λx3 => "
               "(io.finish (x0 (.Tuple, (x1, ((.Tuple, (x2, (x3, ()))), ())))))}}",
    "io.clock": "λx0 => λx1 => (.io.clock, (x0, ((io.time x1), ())))",
    "IO.write": "λx0 => λ-x1 => λx2 => (io.out io.first (io.utf8 x0 (.Nil, ())) x2)",
    "IO.print": "λx0 => λ-x1 => λx2 => (io.out io.first (io.utf8 x0 io.line) x2)",
    "IO.print__err": "λx0 => λ-x1 => λx2 => (io.out io.second (io.utf8 x0 io.line) x2)",
    "io.monotonic": "λ-x0 => λx1 => (io.clock io.first x1)",
    "io.wall": "λ-x0 => λx1 => (io.clock io.zero x1)",
}
HELPERS = "zero first second line bits three two one above letter utf8 statuses refusal".split()


def main():
    text = open(sys.argv[1], encoding="utf8").read()
    found, base = book.bodies(text), base_terms()
    for name in HELPERS:
        found = {key: re.sub(rf"(?<![.\w]){name}(?![.\w])", f"io.{name}", body) for key, body in found.items()}
        found[f"io.{name}"] = found.pop(name)
    found |= WRAPPERS
    terms, waiting = {}, list(WRAPPERS)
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
