"""Search signed permutations of a fixed Hadamard for mixed J8 repairs."""

import argparse
from pathlib import Path

import numpy as np
from scipy.optimize import linear_sum_assignment


def walsh(n):
    return np.array(
        [[(-1) ** ((i & j).bit_count() % 2) for j in range(n)] for i in range(n)],
        dtype=np.int64,
    )


def paley12():
    residues = {x * x % 11 for x in range(1, 11)}
    h = np.ones((12, 12), dtype=np.int64)
    for i in range(11):
        for j in range(11):
            h[i + 1, j + 1] = 1 if (j - i) % 11 in residues else -1
    return h


def factor(order):
    if order == 12:
        return paley12()
    if order > 0 and order & (order - 1) == 0:
        return walsh(order)
    raise ValueError("use a power of two or order 12")


def assignment(score):
    positions, originals = linear_sum_assignment(
        np.repeat(np.abs(score).T, 8, axis=0), maximize=True
    )
    signs = np.where(score[originals, positions // 8] >= 0, 1, -1)
    return originals, signs


def fit_rows(h, b, columns, signs):
    grouped = h[:, columns] * signs
    block_sums = grouped.reshape(len(h), len(b), 8).sum(axis=2)
    return assignment(block_sums @ b.T)


def score_matrix(h, b, rows, row_signs, columns, col_signs):
    w = row_signs[:, None] * h[np.ix_(rows, columns)] * col_signs
    return int((w * np.kron(b, np.ones((8, 8), dtype=int))).sum())


def search(b, rng, trials):
    t = len(b)
    h = np.kron(b, walsh(8))
    n = len(h)
    assert np.array_equal(h @ h.T, n * np.eye(n, dtype=int))
    best = 20 * t * t
    best_state = None
    for trial in range(trials):
        if best_state is None or trial % 5 == 0:
            columns = rng.permutation(n)
            col_signs = rng.choice([-1, 1], n)
        else:
            _, _, columns, col_signs = (value.copy() for value in best_state)
            size = min(n, rng.integers(2, 13))
            selected = rng.choice(n, size, replace=False)
            columns[selected] = rng.permutation(columns[selected])
            col_signs[selected] *= rng.choice([-1, 1], size)
        previous = -1
        for _ in range(25):
            rows, row_signs = fit_rows(h, b, columns, col_signs)
            columns, col_signs = fit_rows(h.T, b.T, rows, row_signs)
            score = score_matrix(h, b, rows, row_signs, columns, col_signs)
            if score > best:
                best = score
                best_state = rows.copy(), row_signs.copy(), columns.copy(), col_signs.copy()
                print(f"t={t} trial={trial} excess={best}", flush=True)
            if score <= previous:
                break
            previous = score
        if best == t * (4 * ((64 * t) // 12)):
            break
    return best, best_state


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("--trials", type=int, default=3000)
    parser.add_argument("--out", type=Path)
    arguments = parser.parse_args()
    b = factor(arguments.order)
    best, state = search(b, np.random.default_rng(1101), arguments.trials)
    print(f"t={len(b)} best excess={best}, separate excess={20 * len(b)**2}")
    if state is not None and arguments.out is not None:
        np.savez(arguments.out, rows=state[0], row_signs=state[1],
                 columns=state[2], col_signs=state[3])


if __name__ == "__main__":
    main()
