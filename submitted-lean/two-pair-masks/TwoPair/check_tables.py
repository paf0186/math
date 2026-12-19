"""Regenerate the data in Tables.lean from Austin Schumer's ancillary files.

By default use the unmodified copies in data/. To compare against the
source archive from https://hexagonmath.org/src/2612.04079v2 run
    python3 TwoPair/check_tables.py schumer.zip
Add --emit to print the Lean declarations instead of comparing them. Lean
checks the decoded tables independently of this optional provenance check.
"""

import argparse
import json
from contextlib import nullcontext
from itertools import permutations, product
from pathlib import Path
from zipfile import ZipFile


def relabel(data):
    """Find the first pair of permutations preserving pair membership in every cell."""
    edges = {
        ("1234".index(e), "1234".index(o))
        for row, col in zip(data["even"], data["odd"])
        for e, o in zip(row, col)
    }
    for even, odd in product(permutations(range(4)), repeat=2):
        if all(even[e] // 2 == odd[o] // 2 for e, o in edges):
            return even, odd
    raise ValueError("No compatible relabelling")


def encode(data, even, odd):
    """Pack one cell per byte, with column zero in the low byte."""
    n = 4 * data["t"]
    words = []
    for i in range(n):
        word = 0
        for j in range(n):
            e = even["1234".index(data["even"][i][j])]
            o = odd["1234".index(data["odd"][i][j])]
            a, b, c, d = ("+-".index(data[key][i][j]) for key in "ABCD")
            # The four signs multiply to -1. The direction is A times D.
            if a ^ b ^ c ^ d != 1:
                raise ValueError(f"Wrong sign product at ({i}, {j})")
            byte = e | (o << 2) | (a << 4) | (c << 5) | ((a ^ d) << 6)
            word |= byte << (8 * j)
        words.append(f"0x{word:0{2*n}x}")
    return f"def raw{n} : List Nat :=\n  [" + ",\n   ".join(words) + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, nargs="?", help="original Schumer source ZIP")
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    folder = Path(__file__).with_name("data")
    with (ZipFile(args.archive) if args.archive else nullcontext()) as archive:
        for t in (5, 7):
            name = f"coupled{8*t}.json"
            raw = archive.read(f"anc/{name}") if archive else (folder / name).read_bytes()
            data = json.loads(raw)
            if data["t"] != t or data["order"] != 8 * t:
                raise ValueError(f"Unexpected parameters in {name}")
            even, odd = relabel(data)
            decl = encode(data, even, odd)
            if args.emit:
                print(decl, end="\n\n")
            else:
                if decl not in Path(__file__).with_name("Tables.lean").read_text():
                    raise SystemExit(f"Mismatch in raw{4*t}")
                print(f"Verified raw{4*t} with even labels {even} and odd labels {odd}")


if __name__ == "__main__":
    main()
