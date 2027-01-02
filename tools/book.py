#!/usr/bin/env python3
"""book.py FILE.bendtt NAME...: write checked definitions as AnTT terms."""
import sys
from compile_bend import checked_book

if __name__ == "__main__":
    found = checked_book(sys.argv[1])
    for name in sys.argv[2:]:
        opaque, _, body = found[name]
        if opaque:
            raise SystemExit(f"{name} is opaque")
        print(f'("{name}", {body}) ∷')
