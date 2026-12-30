#!/usr/bin/env python3
"""Check the finite cover independently of the witness generator."""
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def dot(r, s):
    return sum(a*b for a, b in zip(r, s, strict=True))


def check(table):
    data = (HERE / 'pair15.txt').read_text().splitlines()
    assert data[0] == '8 15 11 11 11 17' and len(data) == 33
    v, u = ([list(map(int, row.split())) for row in data[i:i+16]] for i in (1, 17))
    for m, k in ((v, 9), (u, 7)):
        for i, r in enumerate(m):
            assert len(r) == 16
            for j, s in enumerate(m):
                assert dot(r, s) == k*(i == j)
    assert all(abs(a)+abs(b) == 1 for r, s in zip(v, u) for a, b in zip(r, s))
    all_masks = set()
    weights = Counter()
    for row in table.read_text().splitlines():
        supp, base, *w = map(int, row.split())
        assert len(w) == 16 and all(x % 2 == 1 for x in w) and dot(w, w) == 56
        y = [dot(r, w) for r in v]
        assert supp == sum(1 << i for i, t in enumerate(y) if t % 7)
        assert not base & ~supp
        z = [t * (-1 if base >> i & 1 else 1) for i, t in enumerate(y)]
        assert all(dot(r, z) % 7 == 0 for r in zip(*u))
        weights[supp.bit_count()] += 1
        free = 65535 ^ supp
        bits = free
        while True:
            all_masks.update([bits | base, 65535 ^ (bits | base)])
            if not bits:
                break
            bits = (bits-1) & free
    assert all_masks == set(range(65536))
    print('certificates by support size', sorted(weights.items()))
    print('covered choices', len(all_masks))


if __name__ == '__main__':
    check(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / 'odd-witnesses.txt')
