#!/usr/bin/env python3
"""Check that each reported positive and negative count is reproduced."""
import csv
from itertools import groupby
from pathlib import Path
import sys


def read(path):
    with path.open() as stream:
        for row in csv.reader(stream):
            yield tuple(map(int, row))


def main(root):
    src = Path(__file__).resolve().parent
    for q in (6, 8, 9, 10):
        records = list(read(root / f'r{q}'))
        expected = list(read(src / f'order{4*q}.csv'))
        assert records == expected
        counts = sorted(x[6] for x in records)
        print(4*q, len(records), [(k, len(list(g))) for k, g in groupby(counts)])
    assert (root / 'direct').read_bytes() == (src / 'additions.txt').read_bytes()


if __name__ == '__main__':
    main(Path(sys.argv[1]))
