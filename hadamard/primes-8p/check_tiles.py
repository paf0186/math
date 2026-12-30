"""Exact checks of the tiled transfer. Run with Python 3 and NumPy."""

from math import isqrt

import numpy as np

F = np.array([[1, 1], [1, -1]], dtype=np.int64)


def prime(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def paley(p):
    """Border the quadratic character table, putting infinity first."""
    assert prime(p) and p % 2
    chi = np.full(p, -1, dtype=np.int64)
    chi[0] = 0
    for i in range(1, p):
        chi[i * i % p] = 1
    c = np.ones((p + 1, p + 1), dtype=np.int64)
    c[0, 0] = 0
    c[1:, 0] = chi[-1]
    a = np.arange(p)
    c[1:, 1:] = chi[(a[:, None] - a) % p]
    return c, int(np.where(chi == -1)[0][0])


def hadamard(n):
    if n == 1:
        return np.ones((1, 1), dtype=np.int64)
    if n % 4 == 0 and prime(n - 1):
        return np.eye(n, dtype=np.int64) + paley(n - 1)[0]
    if n % 4 == 0 and prime(n // 2 - 1) and n // 2 % 4 == 2:
        c = paley(n // 2 - 1)[0]
        i = np.eye(n // 2, dtype=np.int64)
        return np.block([[c+i, c-i], [c-i, -c-i]])
    if n % 2 == 0:
        return np.kron(hadamard(n // 2), F)
    raise ValueError(n)


def check(a, rows, cols):
    n = len(a)
    assert a.shape == (n, n) and a.dtype == np.int64
    assert np.all(np.abs(a) == 1)
    assert np.array_equal(a @ a.T, n * np.eye(n, dtype=np.int64))
    for pairs in rows, cols:
        assert sorted(pairs.ravel()) == list(range(n))
    cells = a[np.ix_(rows.ravel(), cols.ravel())].reshape(n // 2, 2, n // 2, 2)
    assert np.all(cells.prod(axis=(1, 3)) == -1)


def transfer(p, j):
    """Apply both Walsh operations after arranging the direct sum."""
    assert p % 4 == 1
    a = p - 1
    pairs = np.arange(a).reshape(-1, 2)
    check(j, pairs, pairs)
    c, d = paley(p)
    # The map x -> d/x interchanges zero and infinity.
    ordinary = []
    for i in range(1, p):
        k = d * pow(i, -1, p) % p
        if i < k:
            ordinary.extend([i + 1, k + 1])
    order = ordinary + [0, 1]
    assert sorted(order) == list(range(p + 1))
    c = c[np.ix_(order, order)]
    eye = np.eye(a, dtype=np.int64)
    w = np.zeros((4 * p, 4 * p), dtype=np.int64)
    b = p + 1
    w[:b, :b] = w[b:2*b, b:2*b] = c
    w[2*b:, 2*b:] = np.block([[j, eye], [eye, -j.T]])
    row, col = [], []
    for i in range(2 * a):
        side, point = divmod(i, a)
        row.extend([side*b + point, 2*b + (1-side)*a + point])
        col.extend([side*b + point, 2*b + i])
    for i in range(2):
        row.extend([a+i, b+a+1-i])
        col.extend([a+i, b+a+i])
    assert sorted(row) == sorted(col) == list(range(4 * p))
    blocks = w[np.ix_(row, col)].reshape(2*p, 2, 2*p, 2).swapaxes(1, 2)
    h = (F @ blocks @ F).swapaxes(1, 2).reshape(4*p, 4*p)
    # Consecutive points are projective partners. Toggle only the row bit.
    ids = np.arange(4*p).reshape(-1, 4)
    check(h, ids[:, [0, 3, 1, 2]].reshape(-1, 2),
          ids[:, [0, 2, 1, 3]].reshape(-1, 2))
    return d


if __name__ == "__main__":
    print("prime  nonsquare  order  cells")
    for r in (5, 17, 41, 73, 89, 97, 137, 193, 257):
        seed = np.kron(hadamard((r - 1) // 2), F)
        print(f"{r:5} {transfer(r, seed):10} {4*r:6} {4*r*r:7}")
