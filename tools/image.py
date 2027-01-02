"""Check the file against AnTT's ordered piece normal forms, independently of the assembler."""
import re
import struct
from pathlib import Path


def check_image():
    with open('program', 'rb') as binary:
        for index in range(int(Path('Count').read_text())):
            piece = Path(f'Piece{index}').read_text().strip()
            if not re.fullmatch(r'some (?:\[\]|\((?:[0-9]+ ∷ )+\[\]\))', piece):
                raise SystemExit(f'invalid normal form for piece {index}')
            for word in re.finditer('[0-9]+', piece):
                if binary.read(8) != struct.pack('<Q', int(word[0])):
                    raise SystemExit(f'executable differs from piece {index} at byte {binary.tell() - 8}')
        if binary.read(1):
            raise SystemExit('trailing executable bytes')


if __name__ == '__main__':
    check_image()
