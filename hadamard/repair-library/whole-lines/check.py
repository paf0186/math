#!/usr/bin/env python3
"""Exact small completion checks modulo signed permutations of deleted lines."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
from random import Random


def walsh(n):
    if n < 4 or n & (n - 1):
        raise ValueError("Walsh order must be a power of two at least four")
    return [[(-1)**((i & j).bit_count() % 2) for j in range(n)] for i in range(n)]


def read_catalogue(path):
    for line in path.read_text().splitlines():
        words = [int(word, 16) for word in line.split()]
        if words:
            yield [[1 if (word >> j) & 1 else -1 for j in range(len(words))]
                   for word in words]


def transpose(matrix):
    return list(zip(*matrix))


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def check_hadamard(matrix):
    n = len(matrix)
    assert all(len(row) == n and all(x in (-1, 1) for x in row) for row in matrix)
    assert all(dot(a, b) == 0 for a, b in combinations(matrix, 2))


def closed(matrix, labels):
    return any(all(a * b * c * d == parity for a, b, c, d
                   in zip(*(matrix[i] for i in rows)))
               for rows in combinations(labels, 4) for parity in (-1, 1))


def row_reduce(matrix):
    """Return the reduced rows and tracking matrix for full row rank input."""
    m = len(matrix)
    if m == 0:
        return [], []
    n = len(matrix[0])
    augmented = [[Fraction(x) for x in row] +
                 [Fraction(i == j) for j in range(m)] for i, row in enumerate(matrix)]
    rank = 0
    for j in range(n):
        pivot = next((i for i in range(rank, m) if augmented[i][j]), None)
        if pivot is None:
            continue
        augmented[rank], augmented[pivot] = augmented[pivot], augmented[rank]
        entry = augmented[rank][j]
        row = [x / entry for x in augmented[rank]]
        augmented[rank] = row
        for i in range(m):
            if i != rank and augmented[i][j]:
                factor = augmented[i][j]
                augmented[i] = [x - factor * y for x, y in zip(augmented[i], row)]
        rank += 1
        if rank == m:
            return [r[:n] for r in augmented], [r[n:] for r in augmented]
    raise ValueError("A restricted border lost row rank")


def orthogonal_bases(border):
    """Return coefficient matrices up to independent signs and row permutations."""
    m = len(border)
    if m == 0:
        return 1, [()]
    reduced, transform = row_reduce(border)
    denom = lcm(*(x.denominator for row in (reduced + transform) for x in row))
    columns = transpose([[int(x * denom) for x in row] for row in reduced])
    original = transpose([[int(x * denom) for x in row] for row in transform])
    candidates = []
    for rest in product((-1, 1), repeat=m - 1):
        sign = (1, *rest)
        if not all(abs(dot(sign, col)) == denom for col in columns):
            continue
        weight = tuple(dot(sign, col) for col in original)
        if dot(weight, weight) == denom**2:
            candidates.append(weight)

    def extend(chosen, remaining):
        if len(chosen) == m:
            yield tuple(chosen)
            return
        for offset, row in enumerate(remaining):
            compatible = [other for other in remaining[offset + 1:] if dot(other, row) == 0]
            yield from extend([*chosen, row], compatible)

    return denom, list(extend([], candidates))


def completions(matrix, deleted_rows, deleted_cols):
    """Count inequivalent completions when both restricted borders have full rank."""
    n = len(matrix)
    row_set, col_set = set(deleted_rows), set(deleted_cols)
    row_border = [[matrix[i][j] for j in range(n) if j not in col_set]
                  for i in deleted_rows]
    col_border = [[matrix[i][j] for i in range(n) if i not in row_set]
                  for j in deleted_cols]
    corner = [[matrix[i][j] for j in deleted_cols] for i in deleted_rows]
    rdenom, row_bases = orthogonal_bases(row_border)
    cdenom, col_bases = orthogonal_bases(col_border)
    if not deleted_rows or not deleted_cols:
        return len(row_bases) * len(col_bases)
    count = 0
    for rows in row_bases:
        row_corner = [[dot(row, col) for col in transpose(corner)] for row in rows]
        for cols in col_bases:
            if all(abs(dot(row, col)) == rdenom * cdenom
                   for row in row_corner for col in cols):
                count += 1
    assert count >= 1
    return count


def hall_example(matrix):
    """Search for ambiguity from four minority columns and their four rows."""
    n = len(matrix)
    for rows in combinations(range(n), 4):
        if closed(matrix, rows):
            continue
        parities = [a * b * c * d for a, b, c, d in zip(*(matrix[i] for i in rows))]
        minority = 1 if sum(parities) < 0 else -1
        cols = tuple(j for j, t in enumerate(parities) if t == minority)
        if len(cols) != 4 or closed(transpose(matrix), cols):
            continue
        try:
            count = completions(matrix, rows, cols)
        except ValueError:
            continue
        if count > 1:
            return rows, cols, count
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--walsh", type=int)
    target.add_argument("--data", type=Path)
    parser.add_argument("--rows", type=int, default=4)
    parser.add_argument("--cols", type=int, default=4)
    parser.add_argument("--trials", type=int, default=100)
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--hall-example", action="store_true")
    args = parser.parse_args()

    rng = Random(args.seed)
    matrices = [walsh(args.walsh)] if args.walsh is not None else read_catalogue(args.data)
    for index, matrix in enumerate(matrices, 1):
        check_hadamard(matrix)
        n = len(matrix)
        if not (0 <= args.rows < n and 0 <= args.cols < n and args.trials >= 0):
            parser.error("Loss sizes must be smaller than the order and trials nonnegative")
        counters = Counter()
        tr = transpose(matrix)
        for _ in range(args.trials):
            rows = sorted(rng.sample(range(n), args.rows))
            cols = sorted(rng.sample(range(n), args.cols))
            obstruction = closed(matrix, rows) or closed(tr, cols)
            try:
                ambiguous = completions(matrix, rows, cols) > 1
            except ValueError:
                counters["rank-loss"] += 1
                continue
            counters[(obstruction, ambiguous)] += 1
            if obstruction and args.rows < n / 4 and args.cols < n / 4:
                assert ambiguous
        print(f"matrix {index} order {n}, (closed loss, ambiguous) {dict(counters)}")
        if args.hall_example:
            print(f"minority-column witness {hall_example(matrix)}")


if __name__ == "__main__":
    main()
