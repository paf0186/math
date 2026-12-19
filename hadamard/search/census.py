"""Exact counts before quotienting by equivalence. Standard library only."""
from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from time import perf_counter

from paired import Cyclic, Pair, linear, materialize, solve


SMALL = [(3, 1), (5, 1), (7, 1), (9, 1), (11, 1), (13, 1),
         (19, 7), (21, 4), (31, 5)]


def check_words(m, h, words):
    """Verify a concrete candidate at every residue, with ordinary sign arrays."""
    assert len(words) == 4 and all(0 <= w < 1 << m for w in words)
    signs = [[1-2*((w >> i) & 1) for i in range(m)] for w in words]
    for f in signs:
        assert f[0] == 1 and all(f[i] == f[i*h % m] for i in range(m))
    for d in range(1, m):
        a, b, c, e = (f[d]*f[-d] for f in signs)
        assert a == b and c == e
        assert sum(f[x]*f[(x+d) % m] for f in signs for x in range(m)) == 0


def raw(m, h=1):
    """Independent word-first meet-in-the-middle check.

    Find the directed orbits from scratch. Classify full words by their
    measured reversal masks. Use no label equations or lifting formula.
    """
    free = set(range(1, m))
    orbits = []
    while free:
        x = min(free)
        orbit = 0
        while x in free:
            free.remove(x)
            orbit += 1 << x
            x = h*x % m
        orbits.append(orbit)
    reps = [i for i in range(1, m) if any((s & -s) == 1 << i for s in orbits)
            and i < min((s & -s).bit_length()-1 for s in orbits if s >> (m-i) & 1)]
    k = len(reps)
    assert len(orbits) == 2*k
    groups = defaultdict(list)
    for code in range(1 << (2*k)):
        word = sum(o for i, o in enumerate(orbits) if code >> i & 1)
        mask = tuple(((word >> x) ^ (word >> (m-x))) & 1 for x in reps)
        # A left cyclic shift, written independently of the search routine.
        a = tuple(m-2*(word ^ (((word << x) % (1 << m)) | (word >> (m-x)))).bit_count()
                  for x in reps)
        groups[mask].append(a)
    assert len(groups) == 1 << k
    all_pairs = Counter()
    # Count exact matches with equal or opposite masks separately.
    equal = opposite = 0
    def matched(p, q):
        return sum(c*q[tuple(-x for x in v)] for v, c in p.items())
    def pairs(rows):
        counts = Counter()
        for i, j in combinations_with_replacement(range(len(rows)), 2):
            counts[tuple(a+b for a,b in zip(rows[i], rows[j]))] += 1 if i == j else 2
        return counts
    for mask, rows in groups.items():
        if mask[0]:
            continue
        p = pairs(rows)
        q = pairs(groups[tuple(1-x for x in mask)])
        equal += matched(p, p) + matched(q, q)
        opposite += 2*matched(p, q)
        all_pairs.update(p)
        all_pairs.update(q)
    count = {"exact": matched(all_pairs, all_pairs), "equal": equal, "opposite": opposite}
    for n in [8, 16, 32]:
        table = Counter()
        for v, c in all_pairs.items():
            table[tuple(x % n for x in v)] += c
        count[f"mod{n}"] = sum(c*table[tuple(-x % n for x in v)] for v,c in table.items())
    return count


def families(g, branch):
    if branch == "common-orbit":
        yield from g.labels(0, 1)
        return
    if branch == "unit-orbit":
        yield from g.prescribed_product(1)
        return
    V = (1,) if branch == "one-opposite" else range(g.limit)
    D = (g.E,) if branch in ("opposite", "one-opposite") else range(g.limit)
    for v, d in product(V, D):
        yield from g.labels(v, d)


def reduced(g, branch="all", validate=False):
    counts = dict.fromkeys(("mod8", "mod16", "mod32", "exact", "equal", "opposite",
                            "common_cut", "reversible", "cut_symmetric", "unit_difference",
                            "nonunit_exact", "nonunit_labels",
                            "classes16", "classes32", "classes_exact", "consistent"), 0)
    ranks = Counter()
    sample = {}
    @lru_cache(maxsize=65536)
    def table(a, s):
        p = Pair(g, a, s)
        if validate:
            p.verify()
        return p

    @lru_cache(maxsize=None)
    def unit(x):
        return g.inverse(x) is not None

    for a, b, s, t in families(g, branch):
        independent = not unit(s ^ t) and not unit(a ^ b)
        if validate:
            assert g.det(a,b,s,t) == g.E
        counts["mod8"] += g.limit**2
        counts["nonunit_labels"] += int(independent)
        left, right = table(a, s), table(b, t)
        space = linear(left, right)
        if space is None:
            continue
        counts["consistent"] += 1
        ranks[space.rank] += 1
        n, mult = 1 << len(space.directions), space.multiplicity
        assert n*mult == 1 << (2*g.k-space.rank)
        counts["mod16"] += n*mult
        counts["classes16"] += n
        for move, exact in solve(left, right, space, validate):
            counts["mod32"] += mult
            counts["classes32"] += 1
            if not exact:
                continue
            counts["classes_exact"] += 1
            counts["exact"] += mult
            counts["equal"] += mult * (a == b)
            counts["opposite"] += mult * (a ^ b == g.E)
            counts["common_cut"] += mult * (s == t)
            counts["cut_symmetric"] += mult * (s == t and (a == 0 or b == 0))
            counts["reversible"] += mult * ((s ^ t) in (0, a, b, a ^ b))
            counts["unit_difference"] += mult * unit(a ^ b)
            counts["nonunit_exact"] += mult * independent
            case = ("nonunit" if independent else "equal" if a == b else
                    "opposite" if a ^ b == g.E else "other")
            if case not in sample:
                w = materialize(left, right, move)
                check_words(g.m, g.h, w)
                sample[case] = dict(labels=[a,b,s,t], words=w)
    counts["labels"] = counts["mod8"] >> (2*g.k)
    counts["consistent_ranks"] = dict(sorted(ranks.items()))
    counts["examples"] = sample
    if branch == "all":
        # The action of reversing one word per pair on the fourfold product.
        assert counts["reversible"] == 4*counts["common_cut"] - 2*counts["cut_symmetric"]
        # Check the doubling-cycle formula using integer powers only.
        order = 1
        for degree in g.cycles():
            q = 1 << degree
            order *= q*(q*q-1)
        assert counts["labels"] == order
    return counts


def run(m, h, branch, validate, compare, verbose=False):
    start = perf_counter()
    g = Cyclic(m, h)
    info = dict(m=m, h=h, k=g.k, cycles=g.cycles(), branch=branch, raw=1 << (6*g.k))
    counts = reduced(g, branch, validate)
    info.update(counts)
    if verbose:
        print(f"reduced m={m} h={h} {perf_counter()-start:.3f}s", flush=True)
    if compare:
        if branch != "all":
            raise ValueError("direct census checks only the full search")
        direct_start = perf_counter()
        for k, v in raw(m,h).items():
            assert counts[k] == v, (m, h, k, v, counts[k])
        info["direct_check"] = True
        if verbose:
            print(f"direct  m={m} h={h} {perf_counter()-direct_start:.3f}s", flush=True)
    return info


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("cases", nargs="*", help="arguments are m or m:h with multiplier h")
    ap.add_argument("--branch", choices=["all","opposite","one-opposite","unit-orbit","common-orbit"], default="all")
    ap.add_argument("--validate", action="store_true", help="check all pair changes and quadratic predictions")
    ap.add_argument("--direct", action="store_true", help="also count by direct word matching")
    ap.add_argument("--time", action="store_true", help="show elapsed times")
    ap.add_argument("--out", help="save full census JSON including sample words")
    args = ap.parse_args()
    cases = [tuple(map(int, (c if ":" in c else c+":1").split(":"))) for c in args.cases]
    results = []
    for m, h in cases or SMALL:
        line = run(m,h,args.branch,args.validate,args.direct,args.time)
        print(*(f"{key}={line[key]}" for key in ("m","h","k","mod8","mod16","mod32",
               "exact","equal","opposite","nonunit_exact")), flush=True)
        results.append(line)
    if args.out:
        with open(args.out, "w") as f:
            json.dump(results, f, indent=2)
            f.write("\n")
