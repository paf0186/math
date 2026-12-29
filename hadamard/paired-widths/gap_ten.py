"""Necessary conditions for gap ten with the doubled tournament support."""

import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path

import numpy as np

from small import eye, partial, setup


def pair_bits(rows, i):
    # Parities on the internal column pairs for the half-row difference.
    v = rows[i]
    while v:
        if all((v & x).bit_count() % 2 == (i != j) for j, x in enumerate(rows)):
            yield v
        v = (v-1) & rows[i]


def cyclic_tournaments(u):
    for choice in product((1, -1), repeat=u//2):
        D = [i*s % u for i, s in enumerate(choice, 1)]
        yield tuple(sum(1 << ((i+d) % u) for d in D) for i in range(u))


def regular(rows):
    i = len(rows)
    if i == 9:
        yield rows
        return
    old = sum(1 << j for j, row in enumerate(rows) if not (row >> i & 1))
    if old.bit_count() <= 4:
        for new in combinations(range(i+1, 9), 4-old.bit_count()):
            yield from regular(rows+(old+sum(1 << j for j in new),))


def triples(rows):
    # Common neighbourhood of size three distinguishes each triple.
    parts = {tuple(j for j, y in enumerate(rows) if (x & y).bit_count() >= 3)
             for x in rows}
    assert len(parts) == 3 and sorted(sum(parts, ())) == list(range(9))
    for group in parts:
        assert len(group) == 3
        for i in group:
            assert sum(rows[i] >> j & 1 for j in group) == 1
        for other in parts-{group}:
            assert sum(rows[i] >> j & 1 for i in group for j in other) in (0, 9)


def tournament_test():
    total = passed = 0
    for rows in regular((30,)):
        total += 1
        if all(any(pair_bits(rows, i)) for i in range(9)):
            passed += 1
            triples(rows)
            for i in range(9):
                assert list(pair_bits(rows, i)) == [rows[i]]
    print('Fixed first neighbourhood, tested and passed', total, passed)
    assert (total, passed) == (46144, 64)


I = eye(2)
J = np.array([[0, 1], [-1, 0]])
SIGNS = [np.diag([a, b]) @ I[::c] for a, b, c in product((1, -1), repeat=3)]


def rank(M):
    # Fraction-free elimination on six columns with Python integers.
    piv = {}
    for row in M.tolist():
        for i in range(len(row)):
            v = row[i]
            if v:
                if i not in piv:
                    piv[i] = row
                    break
                a = piv[i]
                row = [a[i]*x-v*y for x, y in zip(row, a)]
    return len(piv)


def local():
    results = Counter()
    for a, b, c, d in product(SIGNS, repeat=4):
        R = np.block([[I, I, I], [I, a, b], [I, c, d]])
        G = R @ R.T
        if np.sum(G*G) < 90:
            results['trace'] += 1
        elif 6-rank(G-eye(6)) < 2*rank(R)-6:
            results['rank'] += 1
        elif rank(G-9*eye(6)) < 6:
            results['nine'] += 1
        else:
            results['left'] += 1
            assert rank(R) == 4
            # After permuting pairs there are two equal block rows
            # and two equal block columns, with one exceptional corner.
            def duplicates(M):
                same = [(i, j) for i, j in combinations(range(3), 2)
                        if np.array_equal(M[2*i:2*i+2], M[2*j:2*j+2])]
                assert len(same) == 1
                i, j = same[0]
                return [i, j, 3-i-j]
            x, y = duplicates(R), duplicates(R.T)
            A, B = [R[2*x[0]:2*x[0]+2, 2*j:2*j+2] for j in (y[0], y[2])]
            C, D = [R[2*x[2]:2*x[2]+2, 2*j:2*j+2] for j in (y[0], y[2])]
            assert any(np.array_equal(C @ A.T @ B @ H, D) for H in (J, -J))
    print('Local tests', dict(results))
    assert results['left'] == 18


def form(a, b, c, j):
    d = c @ a.T @ b @ j
    return np.block([[a, a, b], [a, a, b], [c, c, d]])


def global_test():
    A = form(I, I, I, J)
    Bs = [form(I, I, c, j) for c, j in product(SIGNS, (J, -J))]
    Cs = np.stack([form(a, b, c, j) for a, b, c, j in
                   product(SIGNS, SIGNS, SIGNS, (J, -J))])
    M = np.zeros((len(Cs), 18, 18), dtype=np.int64)

    def insert(i, X):
        g = slice(6*i, 6*i+6)
        h = slice(6*((i+1) % 3), 6*((i+1) % 3)+6)
        Y = X.swapaxes(-2, -1)
        M[:, g, g] = X @ Y
        M[:, g, h] = X
        M[:, h, g] = Y

    insert(0, A)
    insert(2, Cs)
    count = 0
    for B in Bs:
        insert(1, B)
        M2 = M @ M
        count += int(np.count_nonzero((M2 @ M-17*M2+70*M == 0).all((1, 2))))
    print('Cubic tests and passes', len(Bs)*len(Cs), count)
    assert count == 0


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    W2, mask = setup(13, 10)
    P = partial(mask)
    assert P is not None
    np.savez(args.directory / 'p13k10.npz', W2=W2, support=mask, partial=P)
    tournament_test()
    local()
    global_test()
