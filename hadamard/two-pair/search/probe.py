"""Test large affine spaces without claiming exhaustive counts or solutions."""
from __future__ import annotations

import argparse
from collections import Counter
from random import Random

from paired import Cyclic, Pair, bits, degree_two, evaluate, linear, materialize


def prediction(space, coeffs, parameter):
    result, singles, mixed = coeffs
    move = space.point
    for j in bits(parameter):
        move ^= space.directions[j]
        result ^= singles[j]
        for i in bits(parameter & ((1 << j)-1)):
            result ^= mixed[j][i]
    return move, result


def direct(g, words):
    # Recompute the integer correlations by rotating the published word bit sets.
    return tuple(sum(g.m-2*(w ^ ((w << d) & g.all_sites | w >> (g.m-d))).bit_count()
                     for w in words) for d in g.reps)


def probe(m, h, seed, n, trials):
    rng = Random(seed)
    g = Cyclic(m, h)
    print(f"Length {m}, multiplier {h}, k={g.k}, degrees {g.cycles()}")
    assert g.inverse(1) is not None
    print(f"Paired bits {6*g.k}. At V=orbit 1 and D=E, {3*g.k} bits after mod 8.")
    hist = Counter()
    for _ in range(n):
        a = rng.randrange(g.limit)
        t = g.E ^ g.square(1) ^ g.mul(a, 1)
        b, s = a ^ g.E, t ^ 1
        assert g.det(a, b, s, t) == g.E
        left, right = Pair(g, a, s), Pair(g, b, t)
        space = linear(left, right)
        if space is None:
            hist[None] += 1
            continue
        d = len(space.directions)
        hist[space.rank, d] += 1
        coefficients = degree_two(left, right, space)
        for z in (0, (1 << d)-1, *(rng.randrange(1 << d) for _ in range(trials))):
            u, failed = prediction(space, coefficients, z)
            v = direct(g, materialize(left, right, u))
            assert evaluate(left, right, u) == v
            assert all(x % 16 == 0 for x in v)
            assert failed == sum(((x//16) & 1) << j for j, x in enumerate(v))
    print(f"Sampled {n} masks with seed {seed}. Inconsistent mod 16: {hist.pop(None, 0)}.")
    print("(rank, free orientation bits after gauge) and sample count")
    for (rank, d), count in sorted(hist.items()):
        print(f"  ({rank}, {d})  {count}")
    print(f"Verified {sum(hist.values())*(trials+2)} points directly. No exhaustive search.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--m", type=int, default=283)
    ap.add_argument("--h", type=int, default=44)
    ap.add_argument("--seed", type=int, default=19)
    ap.add_argument("--masks", type=int, default=32)
    ap.add_argument("--trials", type=int, default=16)
    args = ap.parse_args()
    probe(args.m, args.h, args.seed, args.masks, args.trials)
