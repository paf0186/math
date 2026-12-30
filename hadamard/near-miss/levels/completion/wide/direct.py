#!/usr/bin/env python3
"""Find added sign rows by matching the two halves of their dot products."""
from collections import defaultdict
from pathlib import Path
import sys


def additions(v, u, mask):
    m = len(v)
    assert len(u) == m

    def half(i, sign):
        a = [v[i][j]+sign*u[i][j] for j in range(m)]
        assert all(abs(t) == 1 for t in a)
        return sum(int(t < 0) << j for j, t in enumerate(a))

    left = [half(i, 1 - 2*((mask >> i) & 1)) for i in range(m)]
    right = [half(i, -1 + 2*((mask >> i) & 1)) for i in range(m)]
    chosen = [a | (b << m) for a, b in zip(left, right)]
    table = defaultdict(list)
    for x in range(1 << (m-1)):
        table[tuple(m - 2*(x ^ b).bit_count() for b in left)].append(x)
    extra = []
    for y in range(1 << m):
        key = tuple(2*(y ^ b).bit_count() - m for b in right)
        extra.extend((y << m) | x for x in table.get(key, ()))
    words = chosen + extra
    assert all((a ^ b).bit_count() == m for i, a in enumerate(words) for b in words[:i])
    return extra


def read(f):
    header = list(map(int, f.readline().split()))
    if not header:
        return None
    q, idx, *_ = header
    m = 2*q

    def matrix():
        return [list(map(int, f.readline().split())) for _ in range(m)]

    v, u = matrix(), matrix()
    for mat, k in ((v, q+1), (u, q-1)):
        assert all(len(r) == m for r in mat)
        for i, r in enumerate(mat):
            for j, s in enumerate(mat):
                assert sum(x*y for x, y in zip(r, s)) == k*(i == j)
    return q, idx, v, u


def check(data, records):
    with data.open() as stream:
        for line in records.read_text().splitlines():
            q, idx, *rest = map(int, line.split(','))
            best, mask, count, *hist = rest[4:]
            assert len(hist) == 2*q+1 and sum(hist) == 1 << (2*q-1)
            assert count == hist[-1] and best == max(i for i, t in enumerate(hist) if t)
            a, b, v, u = read(stream)
            assert (a, b) == (q, idx)
            if q <= 9:
                extra = additions(v, u, mask)
                assert len(extra) == best
                if q == 6:
                    assert best == 12
                print(q, idx, mask, *extra)
        assert read(stream) is None


if __name__ == '__main__':
    root = Path(sys.argv[1])
    for q in (6, 8, 9, 10):
        check(root / f'q{q}', root / f'r{q}')
