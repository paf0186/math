"""Build paired witnesses and complementary matchings for the skew tests."""
import argparse
import random
from collections import defaultdict
from itertools import combinations
from pathlib import Path

import numpy as np

from small import check, eye, pair_data


def graph(r, seed):
    rng = random.Random(seed)
    C = np.array([[0, 1, 1, 1], [-1, 0, 1, -1], [-1, -1, 0, 1], [-1, 1, -1, 0]])
    W = np.kron(eye(3*r), C)
    labels = []
    patterns = defaultdict(list)
    omitted = list(combinations(range(6), 2)) + [(0, 1), (2, 3), (4, 5)]*(r-5)
    for x, y in omitted:
        for z in range(6):
            if z not in (x, y):
                patterns[63-(1 << x)-(1 << y)-(1 << z)].append(len(labels))
                labels.append(z)
    match = []
    for x in sorted(patterns):
        if x < 32:
            rng.shuffle(patterns[63-x])
            match.extend(zip(patterns[x], patterns[63-x]))
    return W, match, labels


def cycle(n):
    I = eye(2*n)
    assert n == 5
    blocks = [np.ones((2, 2), dtype=np.int64), np.array([[1, -1], [-1, 1]])]
    Q = sum(np.kron(np.roll(eye(n), i, axis=1), B)
            for i, B in enumerate(blocks, 1))
    W = np.block([[I, Q], [Q.T, -I]])
    return W, [(i, 2*n+(i ^ 1)) for i in range(2*n)], list(range(2*n))*2


def repeats(n, r, seed):
    W, pairs, labels = cycle(n) if n == 5 else pair_data(5, 2)
    W = np.kron(eye(r), W)
    labels *= r
    rng = random.Random(seed)
    match = []
    for i, j in pairs:
        order = list(range(r))
        rng.shuffle(order)
        match.extend((i+4*n*t, j+4*n*s) for t, s in enumerate(order))
    return W, match, labels


def witness(n, r, seed):
    W, match, labels = graph(r, seed) if n == 3 else repeats(n, r, seed)
    check(W, n)
    assert sorted(x for pair in match for x in pair) == list(range(4*n*r))
    for i, j in match:
        assert sorted(labels[t] for row in (i, j) for t in np.flatnonzero(W[row])) == list(range(2*n))
    perm = sorted(range(len(labels)), key=labels.__getitem__)
    assert [labels[i] for i in perm] == [i//(2*r) for i in range(len(labels))]
    return W[:, perm], match


def write(path, n, r, seed):
    W, match = witness(n, r, seed)
    with path.open('w') as stream:
        print(n, r, file=stream)
        for row in W:
            print(*row, file=stream)
        for pair in match:
            print(*pair, file=stream)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    args.directory.mkdir(exist_ok=True, parents=True)
    for n, r in [(3, 5), (5, 3), (3, 7), (7, 3)]:
        write(args.directory / f'w{n}x{r}', n, r, 2 if r == 7 else 1)
