#!/usr/bin/env python3
"""Check orbits, distance witnesses and counts, then tabulate the census."""

from collections import Counter
import csv
from fractions import Fraction
from pathlib import Path
import sys


def read_matrix(n, word):
    assert len(word) == n*n//4
    return [int(word[i:i+n//4], 16) for i in range(0, len(word), n//4)]


def energy(rows):
    n = len(rows)
    return 2*sum((n-2*(a ^ b).bit_count())**2
                 for i, a in enumerate(rows) for b in rows[:i])


def verify(root):
    masses = Counter()
    classes = Counter()
    orbits = {}
    duals = {}
    examples = set()
    with (root / 'classes.csv').open() as records, (root / 'orbits').open() as groups:
        for record in csv.DictReader(records):
            n, e, p, q, rank, stall, lo, hi = (int(v) for v in list(record.values())[:8])
            order, word, aut, key, dual = groups.readline().split()
            assert int(order) == n and record['X'] == word
            x = read_matrix(n, word)
            h = read_matrix(n, record['H'])
            assert energy(x) == e and energy(h) == 0 and lo == hi
            assert sum((a ^ b).bit_count() for a, b in zip(x, h)) == lo
            assert (n, key) not in orbits
            orbits[n, key] = (e, p, q, rank, stall, lo, aut)
            duals[n, key] = dual
            if lo <= 3:
                masses[n, lo, e] += Fraction(1, int(aut))
            classes[n, e, lo, p, q, rank, stall] += 1
            if n >= 12 and 16*n < e < 32*(n-4) and lo != 3:
                examples.add((n, e, lo, word, record['H']))
        assert not groups.read()
    for (n, key), (e, p, q, rank, stall, d, aut) in orbits.items():
        dual = duals[n, key]
        assert duals[n, dual] == key
        assert orbits[n, dual] == (e, q, p, rank, stall, d, aut)
    expected = Counter()
    for line in (root / 'edits').read_text().splitlines():
        n, d, e, aut, count = map(int, line.split())
        expected[n, d, e] += Fraction(count, aut)
    assert masses == expected, (masses-expected, expected-masses)
    with (root / 'counts.csv').open('w') as out:
        writer = csv.writer(out, lineterminator='\n')
        writer.writerow('n,E,d,row_minority,col_minority,rank_two,single_stall,classes'.split(','))
        for key, count in sorted(classes.items()):
            writer.writerow((*key, count))
    with (root / 'far.csv').open('w') as out:
        writer = csv.writer(out, lineterminator='\n')
        writer.writerow(['n', 'E', 'd', 'X', 'H'])
        writer.writerows(sorted(examples))
    aggregate = Counter()
    for (n, e, d, *_), count in classes.items():
        aggregate[n, e, d] += count
    for (n, e, d), count in sorted(aggregate.items()):
        print(n, e, d, count)
    print('Orbit, transpose, witness and edit counts agree for', len(orbits), 'classes.')


if __name__ == '__main__':
    verify(Path(sys.argv[1]))
