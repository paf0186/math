"""Compare the Lean bits with both printed versions of the order 16 seed."""

import re
import sys
from pathlib import Path


def read_lean():
    src = Path(__file__).with_name("OddPart").joinpath("Seed.lean").read_text()
    for name in "UPCF":
        numbers = src.split(f"def {name}row ", 1)[1].split("![", 1)[1].split("]", 1)[0]
        yield [int(word) for word in numbers.split(",")]


def row(word, diagonal):
    return "".join("." if j == diagonal else "+" if word >> j & 1 else "-"
                   for j in range(16))


def main(papers):
    archive = (papers / "arxiv-2612.27940" / "main.tex").read_text()
    text = (papers / "2612.10047" / "hadamard-orders-eight.tex").read_text()
    table = archive.split(r"\label{sub:seeds}", 1)[1].split(r"\end{verbatim}", 1)[0]
    lines = [s.split() for s in table.splitlines() if re.match(r"^[.+-]{16} ", s)]
    if len(lines) != 16 or any(len(line) != 4 for line in lines):
        raise ValueError("Verma table dimensions")
    young = text.split(r"\label{sec:skew}", 1)[1].split(r"\end{tabular}", 1)[0]
    for k, (name, words) in enumerate(zip("UPCF", read_lean(), strict=True)):
        rows = young.split(f"\n{name} & ", 1)[1].splitlines()[:2]
        hexes = re.findall(r"\b[0-9a-f]{4}\b", " ".join(rows))
        if len(words) != 16 or len(hexes) != 16:
            raise ValueError(f"{name} table dimensions")
        for i, (number, hexword) in enumerate(zip(words, hexes)):
            diagonal = i if name == "U" else None
            bits = int(f"{int(hexword, 16):016b}"[::-1], 2)
            if not row(number, diagonal) == row(bits, diagonal) == lines[i][k]:
                raise ValueError(f"Mismatch in {name}, row {i}")
        print(f"{name} agrees in all 16 rows")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
