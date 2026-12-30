#!/usr/bin/env python3
"""Use only direct sign row tests on every transversal through order twenty."""
from collections import Counter
import csv
import gzip
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ORDERS = [8, 12, 16, 20]


def matching(rows):
    n = len(rows)
    pairs = []
    for i, r in enumerate(rows):
        neighbors = [(j, (r ^ s).bit_count()) for j, s in enumerate(rows)
                     if j != i and (r ^ s).bit_count() != n//2]
        if len(neighbors) != 1 or abs(neighbors[0][1] - n//2) != 2:
            return []
        j = neighbors[0][0]
        if i < j:
            pairs.append((i, j))
    assert sorted(k for pair in pairs for k in pair) == list(range(n))
    return pairs


def transpose(rows):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows))
            for j in range(len(rows))]


def classes():
    with gzip.open(ROOT.parent / 'census/classes.csv.gz', 'rt') as stream:
        for record in csv.DictReader(stream):
            n = int(record['n'])
            if int(record['E']) != 16*n:
                continue
            word = record['X']
            x = [int(word[i:i+n//4], 16) for i in range(0, len(word), n//4)]
            pairs = matching(x)
            assert bool(pairs) == bool(matching(transpose(x)))
            if pairs:
                yield n, x, pairs


def cliques(rows, m):
    # Count cliques of every size. Each extension is ordered by its row mask.
    counts = Counter()
    witness = []

    def extend(chosen, rest):
        counts[len(chosen)] += 1
        if len(chosen) == m and not witness:
            witness.extend(chosen)
        for i, t in enumerate(rest):
            extend(chosen + [t], [u for u in rest[i+1:] if (u ^ t).bit_count() == m])

    extend([], rows)
    return max(counts), counts[m], witness


def run(n, x, pairs):
    m = n // 2
    # The top bit is zero, identifying a row with its negative.
    candidates = [set(i for i in range(1 << (n-1)) if (i ^ r).bit_count() == m)
                  for r in x]
    summary = Counter()
    first = None
    for mask in range(1 << m):
        keep = [pair[(mask >> k) & 1] for k, pair in enumerate(pairs)]
        free = sorted(set.intersection(*(candidates[i] for i in keep)))
        size, count, witness = cliques(free, m)
        summary[len(free), size, count] += 1
        if count and first is None:
            h = list(x)
            drop = sorted(set(range(n)) - set(keep))
            for i, r in zip(drop, witness, strict=True):
                h[i] = r
            assert all((h[i] ^ h[j]).bit_count() == m
                       for i in range(n) for j in range(i))
            first = mask, ''.join(f'{r:0{n//4}x}' for r in h)
    return summary, first


def main():
    seen = Counter()
    print('n,lines,maximum,completions,transversals')
    for n, x, pairs in classes():
        seen[n] += 1
        summary, first = run(n, x, pairs)
        for key, frequency in sorted(summary.items()):
            print(n, *key, frequency, sep=',')
        assert first is not None
        print(f'# n={n} first_mask={first[0]} witness={first[1]}')
    print('# classes', *(f'{n}={seen[n]}' for n in ORDERS))


if __name__ == '__main__':
    main()
