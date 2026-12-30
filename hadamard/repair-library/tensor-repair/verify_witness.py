"""Check the order 96 construction from its twelve fixed sign masks."""

import numpy as np


MASKS = ((194, 72, 42), (250, 52, 152), (205, 14, 80), (151, 137, 18))
CODES = ((1, 2, 3, 4), (-2, 1, -8, 7), (-3, 8, 1, -6), (-4, -7, 6, 1))


def location(p, q):
    """Return the sign, sequence, and argument of a Goethals-Seidel entry."""
    a, i = divmod(p, 3)
    b, j = divmod(q, 3)
    code = CODES[a][b]
    if a == b:
        residue = j - i
    elif abs(code) <= 4:
        residue = -i - j
    else:
        residue = i + j
    return (1 if code > 0 else -1), (abs(code) - 1) % 4, residue % 3


def matrices():
    b = np.empty((12, 12), dtype=np.int64)
    h = np.empty((96, 96), dtype=np.int64)
    for p in range(12):
        for q in range(12):
            sign, line, k = location(p, q)
            b[p, q] = sign * (-1 if line != 0 and k == 0 else 1)
            for i in range(8):
                for j in range(8):
                    h[8*p+i, 8*q+j] = sign * (1 - 2 * ((MASKS[line][k] >> (i ^ j)) & 1))
    return b, h


def two_tile_matrices(b):
    use_first = np.array([
        [location(p, q)[1:] in ((0, 0), (1, 0), (2, 1), (3, 1))
         for q in range(12)] for p in range(12)
    ])
    s, t = b * use_first, b * ~use_first
    a, c = [
        np.array([[1 - 2 * ((mask >> ((j-i) % 8)) & 1)
                   for j in range(8)] for i in range(8)])
        for mask in (17, 11)
    ]
    np.testing.assert_array_equal(s @ s.T, 4 * np.eye(12, dtype=np.int64))
    np.testing.assert_array_equal(t @ t.T, 8 * np.eye(12, dtype=np.int64))
    np.testing.assert_array_equal(s @ t.T + t @ s.T, np.zeros((12, 12), dtype=np.int64))
    np.testing.assert_array_equal(a @ c.T, c @ a.T)
    np.testing.assert_array_equal(a @ a.T + 2*(c @ c.T), 24 * np.eye(8, dtype=np.int64))
    np.testing.assert_array_equal(a.T @ a + 2*(c.T @ c), 24 * np.eye(8, dtype=np.int64))
    return np.kron(s, a) + np.kron(t, c)


def verify(b, h, label):
    np.testing.assert_array_equal(b @ b.T, 12 * np.eye(12, dtype=np.int64))
    np.testing.assert_array_equal(h @ h.T, 96 * np.eye(96, dtype=np.int64))
    target = np.repeat(np.repeat(b, 8, axis=0), 8, axis=1)
    normalized = (target * h).reshape(12, 8, 12, 8)
    for axis in (1, 3):
        sums = normalized.sum(axis=axis)
        assert np.count_nonzero(sums == 4) == 384
        assert np.count_nonzero(sums == 2) == 768
    edits = np.count_nonzero(target != h)
    assert edits == 3072
    print(label, "order 96:", edits, "edits,", 22 * 12**2, "for separate repairs")


def main():
    b, h = matrices()
    verify(b, h, "Four-word search")
    verify(b, two_tile_matrices(b), "Two-tile design")


if __name__ == "__main__":
    main()
