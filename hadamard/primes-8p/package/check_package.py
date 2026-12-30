"""Check examples from counting.md, quantitative.md and transfers.md.

The calculations use integer and Gaussian integer entries. The small
examples keep every matrix product exact in double precision. Run
this file with NumPy and Python assertions enabled.
"""

from collections import Counter
import numpy as np


def forbidden(n, residue):
    while n > 0 and n % 4 == 0:
        n //= 4
    return n % 8 == residue


def safe(n):
    return (
        n % 4 == 3 or (n % 8 == 5 and n % 32 != 5) or n % 16 == 9 or n % 64 in (33, 49)
    )


def residues():
    counts = {}
    for m in range(1, 64, 2):
        allowed = set()
        for r in range(1, 64, 8):
            n = m * pow(r, -1, 64) % 64
            assert n == m * (66 - r) % 64
            gaps = [i + 1 - n for i in range(64, 8 * 64 + 1, 64)]
            assert safe(n) == all(not forbidden(k, 7) for k in gaps)
            if safe(n):
                allowed.add(r)
        counts[m] = len(allowed)
        assert len(allowed) == (8 if m % 4 == 3 else 6)
        assert any(set(range(r, 64, 16)) <= allowed for r in (1, 9))
    print("Safe divisors by odd m modulo 64", Counter(counts.values()))
    for A in range(1, 13):
        modulus = 2 ** (A + 3)
        for m in range(3, modulus, 2):
            if (m - 1) % (2 ** (A + 1)):
                assert forbidden(modulus + 1 - m, 7) == forbidden(m - 1, 1)
    print("Unconditional exclusions agree for cutoffs 1 through 12")


def gram(A, w):
    assert A.shape[0] == A.shape[1]
    assert np.array_equal(A @ A.conj().T, w * np.eye(len(A)))


def quaternary(A):
    gram(A, len(A))
    assert np.all(A**4 == 1)


def chi(x, p):
    y = pow(int(x), (p - 1) // 2, p)
    return -1 if y == p - 1 else y


def conf(p):
    """Paley conference from Farrell 2612.11821, Section 8."""
    C = np.ones((p + 1, p + 1), int)
    for i in range(p):
        for j in range(p):
            C[i, j] = chi(i - j, p)
    C[p, p] = 0
    gram(C, p)
    return C


def projective(p):
    """Pair projective points as in Young 2612.10047, Section 4.4."""
    c = next(c for c in range(1, p) if chi(c, p) == -1)
    vec = []
    seen = set()
    for x, y in [(x, 1) for x in range(p)] + [(1, 0)]:
        if (x, y) in seen:
            continue
        vec.extend([(x, y), (c * y, x)])
        seen.add(((c * y * pow(x, -1, p)) % p, 1) if x else (1, 0))
    C = np.array([[chi(x * t - y * z, p) for z, t in vec] for x, y in vec])
    gram(C, p)
    return C


F = np.array([[1, 1], [1, -1]])


def walsh(n):
    if n == 1:
        return np.ones((1, 1), int)
    assert n % 2 == 0
    return np.kron(F, walsh(n // 2))


rng = np.random.default_rng(1234)


def seed(n):
    """Permute and phase the axes independently to test the adjoints."""
    A = walsh(n) if n % 3 else np.kron(walsh(n // 6), conf(5) + 1j * np.eye(6))
    A = A[rng.permutation(n)] * rng.choice([1, -1, 1j, -1j], n)
    A = A[:, rng.permutation(n)] * rng.choice([1, -1, 1j, -1j], (n, 1))
    quaternary(A)
    return A


def determinant(p):
    """Apply Walsh operations to the direct sum and inspect every cell."""
    a = p - 1
    C = projective(p)
    Y = seed(a // 2)
    # The blocks on 1 and i have determinant +2.
    J = np.kron(Y.real, np.array([[1, 1], [-1, 1]])) + np.kron(
        Y.imag, np.array([[-1, 1], [-1, -1]])
    )
    gram(J, a)
    W = np.zeros((4 * p, 4 * p))
    W[: a + 2, : a + 2] = C
    off = a + 2
    W[off : 2 * off, off : 2 * off] = C
    W[2 * off :, 2 * off :] = np.block([[J, np.eye(a)], [np.eye(a), -J.T]])
    gram(W, p)
    rows = [(s * off + i, 2 * off + (1 - s) * a + i) for s in (0, 1) for i in range(a)]
    cols = [(s * off + i, 2 * off + s * a + i) for s in (0, 1) for i in range(a)]
    rows.extend([(a + i, off + a + 1 - i) for i in (0, 1)])
    cols.extend([(a + i, off + a + i) for i in (0, 1)])
    D = np.kron(np.eye(2 * p), F)
    H = D @ W[np.ix_(np.ravel(rows), np.ravel(cols))] @ D
    gram(H, 4 * p)
    assert np.all(H**2 == 1)

    def order(flip):
        return [
            2 * (i + u) + (d ^ (flip * u))
            for i in range(0, 2 * p, 2)
            for d in (0, 1)
            for u in (0, 1)
        ]

    B = H[np.ix_(order(1), order(0))]
    det = B[::2, ::2] * B[1::2, 1::2] - B[1::2, ::2] * B[::2, 1::2]
    assert np.all(det == -2)
    quaternary((B[::2, ::2] + 1j * B[1::2, ::2]) / (1 + 1j))
    print("determinant", p, Counter(det.ravel()))


def scale(p, s):
    """Pair complementary supports and fill each label with a Walsh matrix."""
    a = p - 1
    J = seed(s * a)
    U = np.kron(J, np.eye(s))
    V = np.kron(np.eye(s * a), walsh(s))
    Z = np.block([[U, V], [V.conj().T, -U.conj().T]])
    gram(Z, s * p)
    C = np.kron(conf(p), walsh(s))
    W = np.zeros((4 * s * s * p, 4 * s * s * p), complex)
    labels = []
    k = 0
    for side in range(2):
        for _ in range(s):
            W[k : k + len(C), k : k + len(C)] = C
            labels.extend(
                [
                    (side * a + z if z < a else a + z, i)
                    for z in range(a + 2)
                    for i in range(s)
                ]
            )
            k += len(C)
    W[k:, k:] = Z
    labels.extend(
        [(z, i ^ h) for z in range(2 * a) for h in range(s) for i in range(s)]
    )
    gram(W, p * s)
    full = set(labels)
    assert len(full) == 2 * s * p and set(Counter(labels).values()) == {2 * s}
    unmatched = {}
    A = []
    for row in W:
        lab = frozenset(labels[i] for i in np.flatnonzero(row))
        assert len(lab) == p * s
        mate = frozenset(full - lab)
        if unmatched.get(mate):
            other = unmatched[mate].pop()
            A.extend([row + other, row - other])
        else:
            unmatched.setdefault(lab, []).append(row)
    assert len(A) == len(W)
    H = np.array(A)[:, sorted(range(len(W)), key=labels.__getitem__)]
    H = H @ np.kron(np.eye(2 * s * p), walsh(2 * s))
    quaternary(H)
    print("scale", p, s, "Q", len(H))


if __name__ == "__main__":
    residues()
    for p in (5, 13, 17):
        determinant(p)
    for p in (3, 5, 7, 13, 17):
        for s in (1, 2):
            scale(p, s)
