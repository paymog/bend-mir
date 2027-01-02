"""Compare the binary with AnTT's words and emit a proof about the bytes read from disk."""
import re
import struct
from pathlib import Path


IMPORTS = """from Build.CheckedLayout use value as hints
from Build.Reduction use backend
from Build.Statics use value as statics
from Build.Whole use value
from Prim.Native.Nat use suc, zero, ℕ, ◌<◌
from Rattle.object.specs.Code use little_endian
from RattleLemmas.Lists use flat_map
from RattleMini.Linker use piece_count
from RattleMini.Program use piece
from RattleMiniProof.Link.Claim use file_from
from RattleMiniProof.Theorem use AreComputed
from native.List use get_or, length
from std.List use List, [], ◌∷◌
from std.Option use some
from std.Path use refl, ◌≡◌
"""


def check_image():
    count = int(Path('Count').read_text())
    with open('program', 'rb') as binary, open('src/Image.antt', 'w', encoding='utf8') as proof:
        proof.write(IMPORTS)
        for index in range(count):
            piece = Path(f'Piece{index}').read_text().strip()
            if not re.fullmatch(r'some (?:\[\]|\((?:[0-9]+ ∷ )+\[\]\))', piece):
                raise SystemExit(f'invalid normal form for piece {index}')
            for word in re.finditer('[0-9]+', piece):
                if binary.read(8) != struct.pack('<Q', int(word[0])):
                    raise SystemExit(f'executable differs from piece {index} at byte {binary.tell() - 8}')
            proof.write(f"""
abbrev words{index} : List ℕ
words{index} = {piece.removeprefix('some ')}

found{index} : piece value statics hints {index} ≡ some words{index}
unfolding backend
found{index} = refl
""")
        if binary.read(1):
            raise SystemExit('trailing executable bytes')

        proof.write(f"""
abbrev pub pieces : List (List ℕ)
pieces = [ {', '.join(f'words{i}' for i in range(count))} ]

each : (i : ℕ) → i < length pieces → piece value statics hints i ≡ some (get_or pieces i [])
""")
        for i in range(count):
            proof.write(f"each {'(suc ' * i}zero{')' * i} _ = found{i}\n")
        proof.write(f"""each {'(suc ' * count}n{')' * count} outside = absurd (omega only outside)

pub computed : AreComputed value statics hints pieces
unfolding piece_count backend
computed = record {{ count = refl; each = each }}

abbrev pub image : List ℕ
image = flat_map (λ chunk. chunk) [
""")
        # Keep the literal lists shallow even when a program has a large text section.
        binary.seek(0)
        separator = ''
        while chunk := binary.read(256):
            proof.write(f"{separator}  [ {', '.join(map(str, chunk))} ]")
            separator = ',\n'
        proof.write(""" ]

pub reconstructed : file_from pieces ≡ image
unfolding little_endian
reconstructed = refl
""")


if __name__ == '__main__':
    check_image()
