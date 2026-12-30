"""Check every certificate and the full set of row choices."""
from pathlib import Path
from collections import Counter
import sys

ROOT = Path(__file__).resolve().parent


def read(path):
    return [list(map(int, line.split())) for line in path.read_text().splitlines()]


def mul(x, mat):
    return [sum(a*b for a, b in zip(x, col, strict=True)) for col in zip(*mat, strict=True)]


def main(path):
    header, *rows = read(ROOT/'pair3.txt')
    assert header == [9, 3, 16389, 9669, 8032, 6220]
    v, u = rows[:18], rows[18:]
    assert len(u) == 18
    for mat, k in ((v, 10), (u, 8)):
        for i, row in enumerate(mat):
            assert len(row) == 18 and mul(row, list(zip(*mat))) == [
                k*(i == j) for j in range(18)]
            assert all(abs(x)+abs(y) == 1 for x, y in zip(v[i], u[i]))
    all_bits = (1 << 18)-1
    seen = bytearray(1 << 18)
    summary = Counter()
    for a, b, *e in read(path):
        assert len(e) == 18 and a == sum(1 << i for i, t in enumerate(e) if t % 8)
        assert b == (b & a)
        t = mul(e, u)
        assert all(x % 8 == 0 for x in t) and sum(t) % 16 == 8
        for d in (b, a ^ b):
            c = mul([(-x if d >> i & 1 else x) for i, x in enumerate(e)], v)
            norm = sum(((x-y+8) % 16-8)**2 for x, y in zip(t, c))
            assert norm <= 80
            summary[norm] += 1
            free = all_bits ^ a
            f = free
            while True:
                seen[d | f] = 1
                if not f:
                    break
                f = (f-1) & free
    assert all(seen)
    print('Patterns by squared norm, counting both signs', sorted(summary.items()))
    print('Choices covered', sum(seen))


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT/'residues.txt')
