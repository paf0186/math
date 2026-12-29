"""Exact small cases of 2612.10590 Section 6 and 2612.10589 Lemma 1."""

import argparse
import hashlib
from itertools import product
from math import isqrt
from pathlib import Path
import subprocess

import numpy as np


def eye(n):
    return np.eye(n, dtype=np.int64)


def square(n):
    return np.ones((n, n), dtype=np.int64)


def check(W, weight):
    assert np.max(abs(W)) == 1
    assert np.array_equal(W @ W.T, weight * eye(len(W)))


def circ(n, support):
    return np.array([[int((j-i) % n in support) for j in range(n)] for i in range(n)])


def prime_power(x):
    if x < 2:
        return False
    for p in range(2, isqrt(x)+1):
        if x % p == 0:
            while x % p == 0:
                x //= p
            return x == 1
    return True


def conference(p):
    # Enumerate the first row subject to symmetry and T^t C T = -C.
    a, b = p+1, (p+1)//2
    for half in product((1, -1), repeat=b):
        f = [0, *half] + [(-1)**(i+1)*half[i-1] for i in range(b-1, 0, -1)]
        C = np.array([[(-1)**i * (1 if j >= i else -1) * f[(j-i) % a]
                       for j in range(a)] for i in range(a)])
        if np.array_equal(C @ C.T, p*eye(a)):
            assert np.array_equal(C, C.T)
            return C
    raise ValueError(p)


def shift(a, d):
    M = np.zeros((a, a), dtype=np.int64)
    for j in range(a):
        q, i = divmod(j+d, a)
        M[i, j] = (-1)**q
    return M


def first(p, k):
    a, b = p+1, (p+1)//2
    C = conference(p)
    T = shift(a, 1)
    assert np.array_equal(T.T @ C @ T, -C)
    if k == 2:
        V = Vp = eye(a) + shift(a, b)
        perm = [i+b*t for i in range(b) for t in range(2)]
    elif k == 4 or (k == 8 and p == 9):
        # Reflection and Golay doubling, 2612.10590 Section 6.2.
        J = np.column_stack([(-1)**j*shift(a, 1-j)[:, 0] for j in range(a)])
        Y = -shift(a, 2)
        f = g = eye(a)
        h = 1
        while 2*h < k:
            term = np.linalg.matrix_power(Y, h) @ g
            f, g, h = f+term, f-term, 2*h
        V, Vp = f+g@J, f.T+g@J
        perm = list(range(a))
    elif k in (8, 10):
        # Order seven, 2612.10589 Lemma 2 and 2612.10590 Section 6.6.
        assert a % 14 == 0
        J = shift(a, b)
        A = sum(shift(a, -2*a//7*d) for d in (1, 2, 4))
        if k == 8:
            F = A-eye(a)
            V, Vp = (eye(a)+J) @ F, (eye(a)+J) @ F.T
        else:
            B = 2*A-sum(shift(a, -2*a//7*d) for d in range(7))
            V, Vp = A+J@B, A.T+J@B.T
        perm = [(r+2*a//7*x+b*t) % a
                for r in range(a//14) for x in range(7) for t in range(2)]
    else:
        raise ValueError((p, k))
    assert sorted(perm) == list(range(a))
    C, V, Vp = [M[np.ix_(perm, perm)] for M in (C, V, Vp)]
    check(C, p)
    check(V, k)
    check(Vp, k)
    assert np.array_equal(C @ Vp.T, V @ C)
    assert np.array_equal(abs(Vp), abs(V.T))
    W2 = np.block([[C, V], [Vp, -C]])
    check(W2, p+k)
    return W2, abs(Vp)


def gap_two(p):
    v = (p+3)//2
    if v == 10:
        C = conference(9)
    else:
        q = v-1
        residues = {i*i % q for i in range(1, q)}
        C = square(v)-eye(v)
        C[1:, 1:] = 2*circ(q, residues)-square(q)+eye(q)
    check(C, v-1)
    return np.kron(C, np.array([[1, 1], [1, -1]]))


def gap_eight():
    # h = 1, with X,Y,X,Y in 2612.10589 Section 3.
    D = circ(7, {1, 2, 4})
    X, Y = D, 2*D-square(7)
    P = np.block([[X, Y, X, Y], [-Y, X, -Y, X],
                  [-X, Y, X, -Y], [-Y, -X, Y, X]])
    perm = [7*(i+2*t)+x for i in range(2) for x in range(7) for t in range(2)]
    return P[np.ix_(perm, perm)]


def setup(p, k):
    W2, ZA = first(p, k)
    a, u = p+1, k-1
    if k == 8:
        Q = circ(7, {1, 2, 4})
    elif k == 10:
        Q = circ(9, {1, 4, 6, 7})
    else:
        Q = circ(u, range(1, k//2))
    assert np.array_equal(Q+Q.T, square(u)-eye(u))
    E = np.kron(Q, square(2))
    S = E + eye(2*u)
    assert np.all(S + S.T[np.arange(2*u) ^ 1] == 1)
    mask = square(a+2*u)
    mask[:a, :a] -= ZA
    mask[a:, a:] = E
    assert np.all(mask.sum(axis=0) == p+k-1)
    assert np.all(mask.sum(axis=1) == p+k-1)
    assert not np.any((mask @ mask.T) % 2)
    assert not np.any((mask.T @ mask) % 2)
    return W2, mask


def partial(mask):
    """Solve the two linear Gram systems modulo four, or stop at contradiction."""
    w = len(mask)
    piv = {}
    for transpose in (False, True):
        U = mask.T if transpose else mask
        for i in range(w):
            for j in range(i):
                overlap = np.flatnonzero(U[i]*U[j]).tolist()
                eq = (len(overlap)//2) % 2
                for t in overlap:
                    for h in (i, j):
                        bit = w*t+h if transpose else w*h+t
                        eq |= 1 << (bit+1)
                while eq > 1:
                    top = eq.bit_length()-1
                    if top not in piv:
                        piv[top] = eq
                        break
                    eq ^= piv[top]
                if eq == 1:
                    return None
    solution = 1
    for top, eq in sorted(piv.items()):
        solution |= ((eq & solution).bit_count() % 2) << top
    P = mask.copy()
    for i in range(w*w):
        if solution >> (1+i) & 1:
            P.flat[i] *= -1
    assert np.array_equal(abs(P), mask)
    for Q in (P, P.T):
        assert not np.any((Q @ Q.T-int(mask[0].sum())*eye(w)) % 4)
    return P


def pair_data(p, k):
    W2, mask = setup(p, k)
    P = gap_two(p) if k == 2 else gap_eight()
    assert np.array_equal(abs(P), mask)
    check(P, p+k-1)
    a, w, m = p+1, len(P), p+k
    W = np.zeros((4*m, 4*m), dtype=np.int64)
    W[:2*w, :2*w] = np.block([[P, eye(w)], [eye(w), -P.T]])
    W[2*w:, 2*w:] = W2
    check(W, m)
    pairs = ([(i, 2*w+a+i) for i in range(a)] +
             [(w+i, 2*w+i) for i in range(a)] +
             [(i, w+(i ^ 1)) for i in range(a, w)])
    other = [*range(2*w, 2*w+a), *range(w+a, 2*w), *range(2*w+a, 4*m)]
    labels = list(range(2*m)) + [other.index(i) for i in range(2*m, 4*m)]
    return W, pairs, labels


def expand(W, pairs, labels):
    H = W.copy()
    for i, j in pairs:
        H[i], H[j] = W[i]+W[j], W[i]-W[j]
    for l in range(len(W)//2):
        i, j = [x for x, label in enumerate(labels) if label == l]
        H[:, i], H[:, j] = H[:, i]+H[:, j], H[:, i]-H[:, j]
    check(H, len(H))
    return H


def verify(H, directory, verifier):
    n = len(H)
    path = directory / f'h{n}.int8'
    path.write_bytes(H.astype('i1').tobytes())
    subprocess.run([verifier.resolve(), str(n), path], check=True, stdout=subprocess.PIPE)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def survey(directory, verifier):
    directory.mkdir(exist_ok=True, parents=True)
    for m in range(1, 22, 2):
        cases = []
        for p in range(5, m, 4):
            k = m-p
            if not prime_power(p) or not 2 <= k <= p+1:
                continue
            if not any(isqrt(k-i*i)**2 == k-i*i for i in range(isqrt(k)+1)):
                cases.append((p, k, 'two squares fail'))
                continue
            if k == p+1:
                cases.append((p, k, 'full V impossible'))
                continue
            W2, mask = setup(p, k)
            signs = partial(mask)
            if k == 4 or (p, k) == (9, 8):
                inside = mask[p+1:, p+1:] if k == 4 else mask[:p+1, :p+1]
                assert np.all(inside.sum(axis=1) == 2)
                assert len({tuple(row) for row in inside}) == len(inside)//2 >= 3
                assert (len(mask)-len(inside)) % 4 == 2
                assert signs is None
                # Sign two disjoint rows orthogonally. No third can join them.
                signs = np.zeros_like(mask)
                start, stop = (p+1, len(mask)) if k == 4 else (0, p+1)
                outside = [j for j in range(len(mask)) if not start <= j < stop]
                signs[start:start+4:2] = mask[start:start+4:2]
                signs[start+2, outside[::2]] *= -1
                assert not signs[start] @ signs[start+2]
                cases.append((p, k, 'three disjoint rows'))
            else:
                assert signs is not None
                data = pair_data(p, k)
                signs = data[0][:len(mask), :len(mask)]
                H = expand(*data)
                cases.append((p, k, verify(H, directory, verifier)))
            np.savez(directory / f'p{p}k{k}.npz', W2=W2, support=mask, partial=signs)
        print(m, cases, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('directory', type=Path)
    parser.add_argument('verifier', type=Path)
    args = parser.parse_args()
    survey(args.directory, args.verifier)
