#!/usr/bin/env python3
"""Exact examples of the signed refinements of Young 2612.10047, Sections 4 to 7.

The two local groups use a symmetric omission mask constant on pairs.
No skew matrix for that mask or packet hypothesis at these sizes is assumed.
"""
from collections import Counter
from itertools import combinations, product
import numpy as np


def eye(n):
    return np.eye(n, dtype=np.int32)


def paley(p):
    def chi(x):
        return (0, 1, -1)[0 if x % p == 0 else 1 if pow(int(x), (p-1)//2, p) == 1 else 2]
    c = next(i for i in range(1, p) if chi(i) == -1)
    reps = [(x, 1) for x in range(p)] + [(1, 0)]
    C = np.array([[chi(x*v-y*u) for u, v in reps] for x, y in reps], dtype=np.int32)
    J = 0*C
    order = []
    for i, (x, y) in enumerate(reps):
        j = c*y*pow(x, -1, p) % p if x else p
        J[j, i] = chi(x if x else c*y)
        if i < j:
            order.extend([i, j])
    assert (C @ C.T == p*eye(p+1)).all()
    assert (J @ J == -eye(p+1)).all() and (J @ C == -C @ J).all()
    return C[np.ix_(order, order)], J[np.ix_(order, order)]


def channels(place):
    # A cyclic weighing sequence, reversed on one axis to make it symmetric.
    seq = [-1, 1, 1, 0, 1, 0, 0]
    W = np.array([[seq[(i+j) % 7] for i in range(7)] for j in range(7)], dtype=np.int32)
    assert (W @ W == 4*eye(7)).all()
    P = [W if i == place else eye(7) for i in (1, 2, 4)]
    A, B, D = P
    X = np.kron(eye(2), A)
    Y = np.block([[B, D], [D, -B]])
    assert (X == X.T).all() and (Y == Y.T).all()
    assert (X @ X + Y @ Y == 6*eye(14)).all()
    assert (X @ Y == Y @ X).all()
    return X, Y


def sparse(J, X, Y):
    size = len(J)
    V = np.kron(eye(size), X) + np.kron(J, Y)
    assert (abs(V) == abs(V.T)).all()
    labels = np.array([2*((i//2 + c) % (size//2)) + i % 2
                       for i in range(size) for c in range(14)])
    leaves = [frozenset(labels[np.flatnonzero(row)]) for row in V]
    assert all(len(S) == 6 for S in leaves)
    M = np.zeros((size, size), dtype=np.int32)
    for b, S in zip(labels, leaves):
        M[b, list(S)] += 1
    assert (M == M.T).all() and (M.diagonal() % 2 == 0).all()
    assert (M.sum(axis=0) == 14*6).all()
    return V, list(zip(labels, leaves)), M


def omissions(b, L):
    return frozenset(2*((b//2+i) % (L//2))+j for i in (-1, 0, 1) for j in range(2))


def degrees(g, size):
    d = np.zeros(size, dtype=np.int64)
    M = np.zeros((size, size), dtype=np.int64)
    for S, w in g.items():
        if w:
            ids = list(S)
            d[ids] += w
            M[np.ix_(ids, ids)] += w
    return d, M


def ordinary(X, Y):
    L = 40
    J = np.kron(eye(L//2), np.array([[0, 1], [-1, 0]], dtype=np.int32))
    V, B, M = sparse(J, X, Y)
    f = Counter({(b, omissions(b, L)): 14 for b in range(L)})
    f.subtract(B)

    def aggregate(f):
        g = Counter()
        for (_, S), w in f.items():
            g[S] += w
        return g

    def mixed(f):
        C = np.zeros_like(M)
        for (b, S), w in f.items():
            C[list(S), b] += w
        return C

    def joint(a, b, w):
        U = frozenset(i for i in range(1, 7) if i != a)
        U = frozenset(sorted(U)[:5])
        for x, j, t in [(a, b, 1), (0, b, -1), (a, 0, -1), (0, 0, 1)]:
            f[j, U | {x}] += t*w

    C = mixed(f)
    original = aggregate(f)
    assert (C == C.T).all() and not C.sum(axis=0).any()
    assert not (C.diagonal() % 2).any()
    d, pairs = degrees(original, L)
    assert not d.any() and not (pairs % 2).any()
    for i in range(1, L):
        for j in range(i, L):
            w = -int(C[i, j]) // (2 if i == j else 1)
            if w:
                joint(i, j, w)
                joint(j, i, w)
    assert not mixed(f).any() and aggregate(f) == original
    assert all(sum(w for (b, _), w in f.items() if b == i) == 0 for i in range(L))
    return np.count_nonzero(C % 2)


def exceptional(rows, M):
    J, L, v = 30, 40, 35
    Omega = frozenset(range(2*v))

    def tau(S):
        return frozenset((i+v) % (2*v) for i in S)

    def rho(S):
        return Omega - tau(S)

    def label(i, s):
        if i < J:
            return i + v*s
        return J + (i-J)//2 + v*(i % 2)

    def first(s):
        g = Counter()
        for b in range(L):
            S = frozenset(label(i, s) for i in range(L) if i not in omissions(b, L))
            g[S | {label(b, 1-s)}] += 14
        return g

    def difference(g):
        h = Counter(g)
        for S, w in g.items():
            h[rho(S)] -= w
        return h

    g = first(0)
    assert first(1) == Counter({tau(S): w for S, w in g.items()})
    for b, S in rows:
        g[frozenset(range(J)) - {b} | {i+v for i in S}] += 1
    assert all(len(S) == v for S in g)
    delta = difference(g)
    t = sum(g.values())
    d, pairs = degrees(g, 2*v)
    assert t == 14*(J+L) and (d[:v]+d[v:] == t).all()
    assert not (d % 2).any()
    assert not (pairs[:v,:v] % 2).any() and not (pairs[v:,v:] % 2).any()
    cross = pairs[:v,v:] % 2
    assert (cross[:J,:J] == M % 2).all() and (cross == cross.T).all()
    assert not cross.diagonal().any() and not (cross.sum(axis=1) % 2).any()
    for j in range(t//2):
        S = frozenset(i if j < d[i]//2 else i+v for i in range(v))
        assert rho(S) == S
        g[S] -= 2
    assert not degrees(g, 2*v)[0].any()
    for i, j in combinations(range(1, v), 2):
        if cross[i, j]:
            U = frozenset(sorted(Omega - {0, i, v, j+v})[:v-2])
            for a, b, w in [(i, j+v, 1), (0, j+v, -1), (i, v, -1), (0, v, 1)]:
                S = U | {a, b}
                g[S] -= w
                g[rho(S)] -= w
    d0, p0 = degrees(g, 2*v)
    assert not d0.any() and not (p0 % 2).any() and sum(g.values()) == 0
    assert difference(g) == delta
    # Actual relabelling acts on full patterns; the two extra labels stand
    # for the ordinary groups. Compute its defect without using rho.
    A, B = 2*v, 2*v+1
    all_labels = Omega | {A, B}
    full = Counter()
    for S, w in g.items():
        for T in (S | {A}, tau(S) | {B}):
            full[T] -= w
            full[all_labels - T] += w
    for S, w in delta.items():
        full[S | {A}] += w
        full[all_labels - (S | {A})] -= w
    assert not any(full.values())
    return np.count_nonzero(cross), sum(map(abs, g.values()))


def match():
    H = np.array([[1, 1], [1, -1]], dtype=np.int32)
    for a, b, swap in product([-1, 1], [-1, 1], [False, True]):
        S = np.diag([a, b])
        if swap:
            S = S[::-1]
        D = H @ S @ H
        assert not (D % 2).any()
        assert (abs(D//2).sum(axis=0) == 1).all() and (abs(D//2).sum(axis=1) == 1).all()
    for n in (1, 3, 5):
        universe = frozenset(range(2*n))
        sets = [frozenset(S) for S in combinations(universe, n)]
        def flip(S):
            return frozenset(i ^ 1 for i in S)
        for S in sets:
            assert S != flip(S)
            orbit = {S, flip(S), universe-S, universe-flip(S)}
            assert len(orbit) == (2 if flip(S) == universe-S else 4)


def main():
    C, J = paley(29)
    U = np.kron(C, eye(14))
    for slot in (1, 2, 4):
        X, Y = channels(slot)
        V, rows, M = sparse(J, X, Y)
        W = np.block([[U, V], [V, -U]])
        assert (W @ W.T == 35*eye(len(W))).all()
        half = len(U)
        assert np.array_equal(np.vstack([W[half:], -W[:half]]),
                              np.hstack([W[:,half:], -W[:,:half]]))
        odd = ordinary(X, Y)
        cross, cost = exceptional(rows, M)
        assert odd > 0 and cross > 0
        print(f'P{slot} weight 4, ordinary odd entries {odd}, exceptional odd entries {cross}, corrected norm {cost}')
    match()
    print('All checks passed.')


if __name__ == '__main__':
    main()
