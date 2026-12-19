"""Construct the two matrices and check their exact row Gram matrices.

Without a file, run the two-pair examples. File input uses construction.py's
format. The verification here is deliberately separate from the Lean proof.
"""
from __future__ import annotations

import argparse
import json
from itertools import combinations
from pathlib import Path

from check_borders import cell_table, gram
from check_products import check_signs, permutation, shifts
from construction import Quad, cyclic25, extend, normalize, points, power, signs


def read_words(shape, words):
    if len(words) != 4 or any(set(s) - set('+-') for s in words):
        raise ValueError("expected four rows of + and -")
    cols = tuple(tuple(1 if c == '+' else -1 for c in site)
                 for site in zip(*words, strict=True))
    return Quad(tuple(shape), cols)


def examples():
    yield read_words((11,), ('+++-+--+-++', '+++--++--++', '+++++--+++-', '+++-+--+-+-'))
    cosets = ((1, 2, 8, 10), (2, 10), (4, 8, 10), (2, 5, 8))
    negatives = [{a*b % 19 for a in row for b in (1, 7, 11)} for row in cosets]
    yield Quad((19,), tuple(tuple(-1 if i in s else 1 for s in negatives) for i in range(19)))
    seed = cyclic25()
    yield signs(seed)
    yield extend(normalize(*power(1)), seed)


def check_profiles(q):
    reflect = permutation(q.shape, q.zero, True)
    masks = [{tuple(w[p[x]]*w[p[y]] for x, y in enumerate(reflect))
              for p in shifts(q.shape)} for w in q.words()]
    assert all(not (a & b & c) for a, b, c in combinations(masks, 3))


def blocks(q, h):
    """Precompute each possible row of a signed or unsigned channel block."""
    reverse = permutation(q.shape, h, True)
    even, odd = [], []
    for w in q.words():
        even.append(tuple((x+w[k])//2 for x, k in zip(w, reverse)))
        odd.append(tuple((x-w[k])//2 for x, k in zip(w, reverse)))
    return even, odd


def matrices(q, h, n, relabel=True):
    e, o = blocks(q, h)
    table = cell_table(n, relabel=relabel)
    vectors = {}
    for row in table:
        for cell in row:
            if cell not in vectors:
                i, j, a, c, _ = cell
                vectors[cell] = tuple(a*x+c*y for x, y in zip(e[i], o[j]))
    # For each row coordinate x, columns y run over the product group.
    # The table chooses between y-x and -y-x in each block.
    for row in table:
        for x in points(q.shape):
            neg = tuple(-t for t in x)
            shifts_x = {d: permutation(q.shape, neg, d == -1) for d in (-1, 1)}
            yield [v[y] for cell in row for v in (vectors[cell],) for y in shifts_x[cell[-1]]]


def string(row):
    return ''.join('+' if a == 1 else '-' for a in row)


def verify(q, h, folder, demo):
    m = len(q.columns)
    check_signs(q, h, strict=demo)
    if demo:
        check_profiles(q)
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
        inp = dict(shape=q.shape, reflection=h, words=list(map(string, q.words())))
        (folder / f'words-{m}.json').write_text(json.dumps(inp, indent=2) + '\n')
    for n in (20, 28):
        rows = list(matrices(q, h, n))
        assert len(rows) == n*m
        gram(rows)
        if folder:
            (folder / f'H{n*m}.txt').write_text(''.join(string(row) + '\n' for row in rows))
        message = f'length {m}, order {n*m}, {n*m*(n*m-1)//2:,} row pairs checked'
        if demo:
            # Identity assignment is a negative control. The same words no
            # longer give sign matrices, even though correlations still cancel.
            count = sum(abs(v) != 1 for row in matrices(q, h, n, False) for v in row)
            assert count > 0
            message += f', {count:,} invalid entries before relabelling'
        print(message, flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', type=Path, nargs='?', help='JSON from construction.py')
    ap.add_argument('--out', type=Path, help='also save one sign string per matrix row')
    args = ap.parse_args()
    if not __debug__:
        ap.error("run without -O to enable exact checks")
    if args.input is None:
        for q in examples():
            verify(q, q.zero, args.out, True)
        return
    data = json.loads(args.input.read_text())
    q = read_words(data['shape'], data['words'])
    if data['reflection'] is None:
        ap.error("a terminal Yang output need not be paired")
    h = tuple(data['reflection'])
    if len(h) != len(q.shape):
        ap.error("one reflection value is needed per coordinate")
    verify(q, h, args.out, False)


if __name__ == '__main__':
    main()
