"""Exact checks of the cubic prediction and erasure masks on small examples."""

from fractions import Fraction
from itertools import product
from random import Random

import numpy as np


def walsh(n):
    return np.array(
        [[(-1) ** ((i & j).bit_count() % 2) for j in range(n)] for i in range(n)],
        dtype=np.int64,
    )


def disagreements(x, h):
    return np.count_nonzero(x != h)


def is_hadamard(h):
    return np.array_equal(h @ h.T, len(h) * np.eye(len(h), dtype=np.int64))


def small_hadamards(n):
    rows = np.array(list(product((-1, 1), repeat=n)), dtype=np.int64)

    def visit(prefix):
        if len(prefix) == n:
            yield np.array(prefix)
            return
        for row in rows:
            if all(row @ earlier == 0 for earlier in prefix):
                yield from visit([*prefix, row])

    return list(visit([]))


def inferred_loads(x, d, budget):
    """Use complete small samples to test the load threshold rule exactly."""
    n = len(x)
    a = x @ x.T - n * np.eye(n, dtype=np.int64)
    scores = x @ d.T
    loads = np.count_nonzero(d, axis=1)
    t = int(loads.sum())
    c = Fraction(budget, n)
    b = 128 * c
    alpha = 1 / (32 * c * b)
    p0 = 1 / (128 * b * c)
    output = []
    for i, score in enumerate(scores):
        candidates = [
            (int(load), int(load))
            for k, load in enumerate(loads)
            if load > 0 and 2 * abs(int(score[k])) >= alpha * int(load)
        ]
        accepted = [
            h for h, _ in candidates
            if 2 * sum(weight for load, weight in candidates if load >= h) >= p0 * t
        ]
        direct = Fraction(int(a[i] @ a[i]), n) * 64 * b**2
        output.append(max(direct, 2 * b * max(accepted, default=0)))
    return np.array(output, dtype=object)


def checks(x, h, sample=None):
    n = len(x)
    changed = x != h
    d = np.where(changed, x, 0)
    r, c = changed.sum(axis=1), changed.sum(axis=0)
    load_product = np.outer(r, c)
    a = x @ x.T - n * np.eye(n, dtype=np.int64)
    remainder = d @ h.T @ d
    exact = x @ d.T @ x
    assert np.array_equal(a @ x, 2 * n * d + 2 * exact + 4 * remainder)
    assert np.all(np.abs(remainder) <= load_product)

    if sample is None:
        scaled_estimate = exact
        scale = 1
    else:
        scale = len(sample)
        scaled_estimate = int(changed.sum()) * sum(
            x[k, l] * np.outer(x[:, l], x[k, :]) for k, l in sample
        )
    assert np.all(8 * np.abs(scale * exact - scaled_estimate) <= scale * n)
    predicted = x * (scale * (a @ x) - 2 * scaled_estimate) > scale * n
    wrong = predicted != changed
    assert np.all(8 * np.abs(remainder[wrong]) >= n)

    budget = max(n, int(changed.sum()))
    intermediate = wrong & (load_product <= 4 * budget)
    u = inferred_loads(x, d, budget)
    v = inferred_loads(x.T, d.T, budget)
    assert np.all(u[intermediate.any(axis=1)] >= r[intermediate.any(axis=1)])
    assert np.all(v[intermediate.any(axis=0)] >= c[intermediate.any(axis=0)])
    first = 8 * np.outer(u, v) >= n
    union = predicted | first
    holes = 32 * np.outer(union.sum(axis=1), union.sum(axis=0)) >= n
    assert np.all(wrong <= holes)
    return np.where(predicted, -x, x), holes, int(wrong.sum())


def graph_trade_count(k):
    low = k // 2
    n = 1 << k
    w = walsh(n)
    repairs = set()
    basis = [1 << i for i in range(low)]
    for images in product(range(1 << (k - low)), repeat=low):
        generators = [v | (image << low) for v, image in zip(basis, images)]
        subspace = [0]
        for v in generators:
            subspace += [u ^ v for u in subspace]
        orthogonal = [
            u for u in range(n)
            if all((u & v).bit_count() % 2 == 0 for v in generators)
        ]
        h = w.copy()
        h[np.ix_(subspace, orthogonal)] *= -1
        assert is_hadamard(h) and disagreements(w, h) == n
        repairs.add(h.tobytes())
    assert len(repairs) == 1 << (low * (k - low))
    return len(repairs)


def main():
    rng = Random(307)
    centres = [np.ones((4, 4), dtype=np.int64), walsh(4)]
    for _ in range(10):
        centres.append(np.array(rng.choices((-1, 1), k=16)).reshape(4, 4))
    targets = small_hadamards(4)
    assert len(targets) == 768
    for x in centres:
        expected = {h.tobytes() for h in targets if disagreements(x, h) <= 4}
        actual = set()
        for h in targets:
            if disagreements(x, h) > 4:
                continue
            prediction, holes, _ = checks(x, h)
            actual.update(
                candidate.tobytes() for candidate in targets
                if np.array_equal(candidate[~holes], prediction[~holes])
                and disagreements(x, candidate) <= 4
            )
        assert actual == expected
    print(f"order 4: {len(centres)} centre lists checked against {len(targets)} targets")

    errors = 0
    for n in (8, 16, 32):
        for _ in range(20):
            h = walsh(n)
            x = h.copy()
            cells = rng.sample(list(product(range(n), repeat=2)), 2 * n)
            for k, l in cells:
                x[k, l] *= -1
            sampled = rng.choices(cells, k=8192)
            _, _, wrong = checks(x, h, sampled)
            errors += wrong

        # Reversing a Walsh trade gives a known target for which the
        # cubic rule with an exact middle term can leave wrong cells.
        h = walsh(n)
        x = h.copy()
        split = 1 << ((n.bit_length() - 1) // 2)
        x[:split, ::split] *= -1
        assert is_hadamard(x)
        errors += checks(x, h)[2]

    assert errors > 0
    print(f"orders 8, 16, 32: {errors} wrong cubic decisions, all erased")
    print("graph trades at orders 8, 16, 32:", [graph_trade_count(k) for k in (3, 4, 5)])


if __name__ == "__main__":
    main()
