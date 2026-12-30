#!/usr/bin/env python3
"""Check the block trade construction of Farrell 2612.11583, Section 3."""

from itertools import product
from random import Random


def skew_hadamard(exponent):
    matrix = [[1]]
    for _ in range(exponent):
        transpose = list(map(list, zip(*matrix)))
        matrix = [left + left for left in matrix] + [
            [-entry for entry in right] + right for right in transpose
        ]
    return matrix


def check_hadamard(matrix):
    n = len(matrix)
    assert all(len(row) == n for row in matrix)
    assert all(entry in (-1, 1) for row in matrix for entry in row)
    for lines in (matrix, list(zip(*matrix))):
        for i, j in product(range(n), repeat=2):
            dot = sum(x * y for x, y in zip(lines[i], lines[j]))
            assert dot == (n if i == j else 0), (i, j, dot)


def walsh(i, j):
    return (-1) ** ((i & j).bit_count() % 2)


def check_embedding(log_l, log_a, log_b, rng):
    l, a, b = 2**log_l, 2**log_a, 2**log_b
    n = l * a * b
    indices = list(product(range(l), range(a), range(b)))
    skew = skew_hadamard(log_l)
    check_hadamard(skew)
    assert all(skew[i][j] + skew[j][i] == 2 * (i == j)
               for i, j in product(range(l), repeat=2))

    # Assign labels independently to the row and column tensor indices.
    row_labels = rng.sample(range(n), n)
    col_labels = rng.sample(range(n), n)
    row_index = dict(zip(indices, row_labels))
    col_index = dict(zip(indices, col_labels))
    first = [[0] * n for _ in range(n)]
    for row, col in product(indices, repeat=2):
        i, x, z = row
        j, u, y = col
        first[row_index[row]][col_index[col]] = skew[i][j] * walsh(x, u) * walsh(z, y)

    rows = [[row_index[i, x, 0] for x in range(a)] for i in range(l)]
    cols = [[col_index[j, 0, y] for y in range(b)] for j in range(l)]
    selected_rows = {r for group in rows for r in group}
    second = [row.copy() for row in first]
    expected = set()
    for row_group, col_group in zip(rows, cols):
        for i, j in product(row_group, col_group):
            expected.add((i, j))
            second[i][j] = -first[i][j]

    for i, j in product(range(l), repeat=2):
        for r, c in product(rows[i], cols[j]):
            assert first[r][c] == skew[i][j]
            assert second[r][c] == -skew[j][i]
    for r in set(range(n)) - selected_rows:
        for group in cols:
            assert sum(first[r][c] for c in group) == 0

    check_hadamard(first)
    check_hadamard(second)
    changes = {(i, j) for i, j in product(range(n), repeat=2) if first[i][j] != second[i][j]}
    assert changes == expected
    assert len(changes) == n


def main():
    rng = Random(261211583)
    for log_n in (4, 5):
        count = 0
        for log_l in range(log_n + 1):
            for log_a in range(log_n - log_l + 1):
                log_b = log_n - log_l - log_a
                check_embedding(log_l, log_a, log_b, rng)
                count += 1
        print(f"Order {2**log_n}: passed all {count} ordered triples (l, a, b).")


if __name__ == "__main__":
    main()
