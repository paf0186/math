"""Check stored examples, the counting identities, and the full direct censuses.

The word-first direct count in census.raw does not invoke the modular generator.
This file also checks units independently by polynomial gcd in F_2[X].
"""
from __future__ import annotations

import argparse
import json
from math import prod
from pathlib import Path

from census import raw

DATA = Path(__file__).resolve().parent / "data"


def unit(m, poly):
    # A symmetric label is a unit in the parity-zero algebra exactly when its
    # polynomial has no common root with 1 + X + ... + X^(m-1).
    q = (1 << m)-1
    while poly:
        if q.bit_length() < poly.bit_length():
            q, poly = poly, q
        if poly:
            q ^= poly << (q.bit_length()-poly.bit_length())
    return q == 1


def partition(m, h):
    marked = set()
    groups = []
    for x in range(1, m):
        if x in marked:
            continue
        y, orbit = x, set()
        while y not in orbit:
            orbit.add(y)
            y = y*h % m
        assert y == x and len(orbit) % 2
        block = orbit | {m-y for y in orbit}
        assert len(block) == 2*len(orbit) and not marked & block
        groups.append(block)
        marked.update(block)
    assert len(marked) == m-1
    missing = set(range(1, m))
    degrees = []
    for block in groups:
        if min(block) in missing:
            other = block
            degree = 0
            while other <= missing:
                degree += 1
                missing -= other
                other = {2*x % m for x in other}
            assert other == block
            degrees.append(degree)
    assert not missing
    return groups, sorted(degrees)


def check_example(row, blocks, case, item):
    m, h = row["m"], row["h"]
    assert len(item["words"]) == 4 and all(0 <= w < 1 << m for w in item["words"])
    w = tuple(tuple(1-2*((n >> i) & 1) for i in range(m)) for n in item["words"])
    for word in w:
        assert word[0] == 1
        assert all(word[i] == word[i*h % m] for i in range(m))
    for i in range(m):
        signs = [v[i]*v[-i] for v in w]
        assert signs[0] == signs[1] and signs[2] == signs[3]
        assert sum(v[x]*v[(x+i) % m] for x in range(m) for v in w) == (0 if i else 4*m)
    def code(fn):
        return sum((fn(min(block)) < 0) << i for i, block in enumerate(blocks))
    a = code(lambda j: w[0][j]*w[0][-j])
    b = code(lambda j: w[2][j]*w[2][-j])
    s = code(lambda j: w[0][j]*w[1][j])
    t = code(lambda j: w[2][j]*w[3][j])
    assert [a, b, s, t] == item["labels"]
    v, d = s ^ t, a ^ b
    def invertible(k):
        return unit(m, sum(1 << j for i, block in enumerate(blocks) if k >> i & 1 for j in block))
    nonunit = not invertible(v) and not invertible(d)
    all_bits = (1 << row["k"])-1
    assert case == ("nonunit" if nonunit else "equal" if not d else
                    "opposite" if d == all_bits else "other")
    if v in (0, a, b, d):
        assert invertible(d)
    if row["branch"] == "unit-orbit":
        assert v == 1 and invertible(v)
    if row["branch"] == "one-opposite":
        assert v == 1 and d == all_bits
    if row["branch"] == "common-orbit":
        assert v == 0 and d == 1 and invertible(d)


def verify(row, direct):
    m, h, k = row["m"], row["h"], row["k"]
    blocks, cycles = partition(m, h)
    assert (k, row["cycles"]) == (len(blocks), cycles)
    r = 1 << k
    assert row["raw"] == r**6
    assert row["mod8"] == r*r*row["labels"] <= row["raw"]
    assert 0 <= row["exact"] <= row["mod32"] <= row["mod16"] <= row["mod8"]
    assert row["equal"] + row["opposite"] <= row["exact"]
    assert row["common_cut"] <= row["reversible"] <= row["unit_difference"]
    assert row["unit_difference"] + row["nonunit_exact"] <= row["exact"]
    ranks = row["consistent_ranks"]
    assert row["consistent"] == sum(ranks.values()) <= row["labels"]
    assert row["mod16"] == sum((r*r >> int(rank))*n for rank, n in ranks.items())
    assert row["classes_exact"] <= row["classes32"] <= row["classes16"]
    for key in ("16", "32", "_exact"):
        count = row["exact" if key == "_exact" else "mod"+key]
        assert row["classes"+key] <= count <= 64*row["classes"+key]
    if row["branch"] == "all":
        u = prod((1 << i)-1 for i in cycles)
        pairs = prod((1 << (2*i))-1 for i in cycles)
        assert row["labels"] == r*pairs
        assert row["nonunit_labels"] == r*(pairs - 2*u*r + u*u)
        assert row["reversible"] == 4*row["common_cut"] - 2*row["cut_symmetric"]
        assert row["direct_check"]
        if direct:
            for key, x in raw(m, h).items():
                assert x == row[key], (m, h, key, x, row[key])
    elif row["branch"] in ("common-orbit", "one-opposite"):
        assert row["labels"] == r
        key = "common_cut" if row["branch"] == "common-orbit" else "opposite"
        assert row["exact"] == row[key]
    else:
        assert row["branch"] == "unit-orbit" and row["labels"] == r*r
    assert bool(row["examples"]) == bool(row["exact"])
    for case, item in row["examples"].items():
        check_example(row, blocks, case, item)
    return len(row["examples"])


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--fast", action="store_true", help="skip the 11 direct enumerations")
    ap.add_argument("--data", type=Path, default=DATA)
    args = ap.parse_args()
    cases, count = {}, 0
    for name, n in {"basic": 9, "larger": 2, "opposite": 13, "common": 13, "restrict": 8}.items():
        rows = json.loads((args.data/(name+".json")).read_text())
        assert len(rows) == n
        for row in rows:
            key = row["m"], row["h"], row["branch"]
            assert key not in cases
            count += verify(row, not args.fast)
            cases[key] = row
    for (m, h, branch), row in cases.items():
        if branch == "unit-orbit":
            assert row["opposite"] == cases[m, h, "one-opposite"]["exact"]
    print("Checked", len(cases), "censuses and", count, "examples at every shift.")
    if not args.fast:
        print("Direct word matching reproduced all 11 full censuses through mod 32 and exactness.")


if __name__ == "__main__":
    main()
