#!/usr/bin/env python3
"""book.py FILE.bendtt NAME...: writes the bodies of the named definitions as AnTT terms."""
import re, sys

sys.setrecursionlimit(1_000_000)

TOKEN = re.compile(r"\s+|=>|->|<&>|==|λ\{|\(\)|[(){}<>,:;=λ∀Σ!%*+-]|\d+|\.?[A-Za-z_][\w.]*")
QUANTITY = {"-": "erased", "": "once", "+": "many"}


class Parser:
    def __init__(self, text):
        self.at, self.tokens, place = 0, [], 0
        while place < len(text):
            found = TOKEN.match(text, place)
            if not found:
                raise SystemExit(f"unknown text: {text[place:place + 40]!r}")
            if not found[0].isspace():
                self.tokens.append(found[0])
            place = found.end()

    def peek(self):
        return self.tokens[self.at] if self.at < len(self.tokens) else ""

    def take(self, wanted=None):
        token = self.peek()
        if wanted and token != wanted:
            raise SystemExit(f"expected {wanted!r}, found {token!r}")
        self.at += 1
        return token

    def quantity(self):
        return QUANTITY[self.take() if self.peek() in ("+", "-") else ""]

    def term(self, names):
        token = self.take()
        if token == "λ":
            quantity, name = self.quantity(), self.take()
            self.take("=>")
            return f"(lam {quantity} {self.term([name] + names)})"
        if token == "λ{":
            if self.peek() == "}":
                self.take()
                return "efq"
            if self.peek() == "(":
                for wanted in "(,)":
                    self.take(wanted)
                self.take(":")
                inner = self.term(names)
                self.take("}")
                return f"(prj {inner})"
            label = self.take()
            self.take(":")
            hit = self.term(names)
            self.take(";")
            miss = self.term(names)
            self.take("}")
            return f'(mat "{label.removeprefix(".")}" {hit} {miss})'
        if token == "(":
            quantity = self.quantity()
            first = self.term(names)
            if self.peek() == ",":
                self.take()
                second = self.term(names)
                self.take(")")
                return f"(tup {quantity} {first} {second})"
            if self.peek() == "<&>":
                self.take()
                second = self.term(names)
                self.take(")")
                return f"(min {first} {second})"
            if quantity != "once":
                raise SystemExit("a quantity before the head of a call")
            while self.peek() != ")":
                quantity = self.quantity()
                first = f"(app {quantity} {first} {self.term(names)})"
            self.take()
            return first
        if token == "{":
            if self.peek() == "==":
                self.take()
                self.take("}")
                return "rfl"
            inner = self.term(names)
            if self.peek() == "==":
                self.take()
                other = self.term(names)
                self.take(":")
                kind = self.term(names)
                self.take("}")
                return f"(eql {inner} {other} {kind})"
            self.take(":")
            kind = self.term(names)
            self.take("}")
            return f"(ann {inner} {kind})"
        if token == "!":
            quantity, name = self.quantity(), self.take()
            self.take("=")
            value = self.term(names)
            self.take(";")
            return f"(lett {quantity} {value} {self.term([name] + names)})"
        if token in ("∀", "Σ"):
            quantity, name = self.quantity(), self.take()
            self.take(":")
            domain = self.term(names)
            self.take("->")
            former = "all" if token == "∀" else "sig"
            return f"({former} {quantity} {domain} {self.term([name] + names)})"
        if token == "*":
            if self.peek() in ("1", "2"):
                return f'(typ (lab "Q{self.take()}"))'
            return f"(typ {self.term(names)})"
        if token == "<":
            labels = []
            while self.peek() != ">":
                labels.append(self.take().removeprefix("."))
                if self.peek() == ",":
                    self.take()
            self.take()
            return "(enu [" + ", ".join(f'"{label}"' for label in labels) + "])"
        if token == "%":
            proof = self.term(names)
            self.take(":")
            end = self.take()
            self.take(",")
            path = self.take()
            self.take("=>")
            motive = self.term([path, end] + names)
            self.take(";")
            return f"(rwt {proof} {motive} {self.term(names)})"
        if token == "()" or token.startswith("."):
            return f'(lab "{token.removeprefix(".")}")'
        if token in names:
            return f"(var {names.index(token)})"
        if re.match(r"[A-Za-z_]", token):
            return f'(ref "{token}")'
        raise SystemExit(f"an unknown form: {token!r}")


def entries(text):
    for entry in re.split(r"\n\s*\n", text):
        head = re.match(r"(opaque )?(\S+) : (.*?) =\n  (.*)", entry.strip(), re.S)
        if head:
            yield head[2], head[1] is not None, head[3], head[4]


def bodies(text):
    return {name: body for name, _, _, body in entries(text)}


def opaque(text):
    """The types of the definitions whose bodies Bend doesn't give, such as C effects."""
    return {name: kind for name, is_opaque, kind, _ in entries(text) if is_opaque}


def body(found, name):
    parser = Parser(found[name])
    term = parser.term([])
    if parser.peek():
        raise SystemExit(f"text after {name}: {parser.peek()!r}")
    return term


if __name__ == "__main__":
    found = bodies(open(sys.argv[1], encoding="utf8").read())
    for name in sys.argv[2:]:
        print(f'("{name}", {body(found, name)}) ∷')
