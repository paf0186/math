"""Independent integer checks of the input products and the recoverability census."""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import prod

from construction import (Extension, Quad, compose, extend, five, join, nine, points,
                          power, signs, cyclic25, normalize, reorient, tower)


@lru_cache(maxsize=128)
def small_grid(shape):
    grid = tuple(points(shape))
    index = {x: i for i, x in enumerate(grid)}
    return grid, index


def permutation(shape, offset, reverse=False):
    """Mixed radix permutation. Independent of the array constructor."""
    grid, index = small_grid(shape)
    sign = -1 if reverse else 1
    return tuple(index[tuple((t+sign*x) % n for x, t, n in zip(p, offset, shape))]
                 for p in grid)


@lru_cache(maxsize=24)
def shifts(shape):
    return tuple(permutation(shape, d) for d in points(shape))


def correlations(q, sample=None):
    n = len(q.columns)
    words = q.words()
    if sample is not None:
        moves = (permutation(q.shape, t) for t in sample)
    elif n <= 60:
        moves = shifts(q.shape)
    else:
        moves = (permutation(q.shape, t) for t in points(q.shape))
    for shift in moves:
        yield tuple(sum(a*w[j] for a, j in zip(w, shift)) for w in words)


def check_signs(q, h=None, *, common=False, strict=False, defect=False, sample=None):
    assert all(len(x) == 4 and all(y in (-1, 1) for y in x) for x in q.columns)
    if h is not None:
        r = permutation(q.shape, h, True)
        assert q.reflect(h) == r
        unequal = False
        for x, y in zip(q.columns, r):
            a, b, c, d = (s*t for s, t in zip(x, q.columns[y]))
            assert a == b and c == d
            unequal |= a != c
            if common:
                assert prod(x) == 1
        if strict:
            assert unequal
    for i, t in enumerate(correlations(q, sample)):
        target = (4*len(q.columns) if not i else -4 if defect else 0)
        assert sum(t) == target, (q.shape, i, t)


def check_sparse(q, *, flat=False, strict=False, sample=None):
    n = len(q.columns)
    assert q.columns[0] == (1, 1, 1, 1)
    assert all(sorted(map(abs, x)) == [0, 0, 0, 2] for x in q.columns[1:])
    if flat:
        assert all(q.columns[i] == x for i, x in
                   zip(permutation(q.shape, q.zero, True), q.columns))
    for i, (a, b, c, d) in enumerate(correlations(q, sample)):
        assert a+b == c+d == (0 if i else 2*n)
        if flat:
            assert a == b == c == d
    w = signs(q)
    check_signs(w, q.zero, strict=strict, sample=sample)
    assert all(prod(x) == -1 for x in w.columns[1:])
    if strict and n < 100:
        # Test all centres, even though the product forces the unique centre.
        for h in points(q.shape):
            r = permutation(q.shape, h, True)
            assert any(len({a*b for a, b in zip(x, w.columns[j])}) > 1
                       for x, j in zip(w.columns, r))


def check_field(p, variant):
    e = Extension(p)
    a, b = e.axes(variant)
    for u, k in ((a, p), (b, -p)):
        for s in u:
            def matrix(t):
                if s is None or t is None:
                    return int(s != t)
                return e.chi(e.sub(t, s))
            assert sum(matrix(t)*u[t] for t in u) == k*u[s]
    f = e.plane(variant)
    check_sparse(f, flat=True)
    assert list(map(sum, f.words())) == [p*p]*4


def check_axis(flat, split):
    r = join(flat, split)
    m = len(split.columns)
    assert r.columns[:m] == split.columns and r.columns[::m] == flat.columns
    check_sparse(r, strict=True)
    return r


def normalized(m):
    """All paired ordered sign words at zero, with four positive central entries."""
    by_corr = defaultdict(list)
    for tail in product((1, -1), repeat=m-1):
        a = (1,)+tail
        for side in product((1, -1), repeat=m//2):
            cut = (1,)+side+side[::-1]
            b = tuple(x*y for x, y in zip(a, cut))
            key = tuple(sum(s[i]*s[(i+d) % m] for i in range(m) for s in (a, b))
                        for d in range(1, 1+m//2))
            by_corr[key].append((a, b))
    for key, first in by_corr.items():
        for (a, b), (c, d) in product(first, by_corr.get(tuple(-x for x in key), ())):
            yield Quad((m,), tuple(zip(a, b, c, d)))


def recovery(w):
    # A match of two translated profiles is necessary and sufficient.
    n = len(w.columns)
    opposite = permutation(w.shape, w.zero, True)
    prof = []
    for word in w.words():
        table = {}
        for shift in shifts(w.shape):
            translated = tuple(word[j] for j in shift)
            mask = tuple(translated[i]*translated[opposite[i]] for i in range(n))
            table.setdefault(mask, translated)
        prof.append(table)
    for i, j, k in ((1, 2, 3), (2, 1, 3), (3, 1, 2)):
        t = next((x for x in prof[0] if x in prof[i]), None)
        s = next((x for x in prof[j] if x in prof[k]), None)
        if t and s:
            return Quad(w.shape, tuple(zip(prof[0][t], prof[i][t], prof[j][s], prof[k][s])))
    return None


def check_recovery(n):
    left = list(normalized(3))
    right = [q for q in normalized(n) if all(prod(x) == 1 for x in q.columns)]
    for u in left:
        check_signs(u, u.zero)
    for v in right:
        check_signs(v, v.zero, common=True)
    found = 0
    for u, v in product(left, right):
        z = compose(u, u.zero, v, v.zero)
        check_signs(z)
        rev = permutation(z.shape, z.zero, True)
        for i in (1, 2, 3):
            assert any(x[0]*z.columns[j][0] != x[i]*z.columns[j][i]
                       for x, j in zip(z.columns, rev))
        recovered = recovery(z)
        if recovered:
            check_signs(recovered, recovered.zero)
            if not found:
                t, h = power(1)
                check_signs(compose(recovered, recovered.zero, t, h))
            found += 1
    cases = len(left)*len(right)
    print(f"3 x {n}: recovered {found}/{cases} by translations and permutations")
    assert (found, cases) == {3: (136, 160), 5: (1856, 1920)}[n]


def lift(w):
    rows = ((1, 3, 2, 2, -3), (2, -4, -1, -1, 4),
            (3, 4, -2, 2, 4), (4, -3, -1, 1, -3))
    return Quad((5,)+w.shape, tuple(tuple(x[abs(i)-1] if i > 0 else -x[-i-1] for i in row)
                                    for row in zip(*rows) for x in w.columns))


def check_five():
    q = Quad((1,), ((1, 1, 1, 1),))
    for _ in range(2):
        q = lift(q)
        check_signs(q, q.zero, strict=True)
    assert any(sum(c) for c in list(correlations(lift(q)))[1:])
    # A symmetric input with four distinct positions per row allowed.
    for w in normalized(5):
        if all(t[1:] == t[:0:-1] for t in w.words()):
            z = lift(w)
            check_signs(z, z.zero, strict=True)


def folded(q, m):
    """Product over the leading coordinates, of combined cardinality m."""
    n = len(q.columns)//m
    return tuple(tuple(prod(z[i] for z in q.columns[y::n]) for i in range(4))
                 for y in range(n))


def test_obstruction(q, tweak):
    """Explicit translated profile intersections. Every pair of centres is tested."""
    assert len(q.columns) % 2 == 1
    for d in (1, -1) if tweak else (1,):
        altered = Quad(q.shape, ((d,)*4,)+q.columns[1:])
        r = permutation(q.shape, q.zero, True)
        def profiles(word):
            return {tuple(word[p[j]]*word[p[t]] for j, t in enumerate(r))
                    for p in shifts(q.shape)}
        a, b, c, e = map(profiles, altered.words())
        assert not a & e and not b & c


def check_resistant():
    seed = cyclic25()
    test_obstruction(signs(seed), True)
    q = tower(j=1, resistant=True)
    test_obstruction(signs(q), True)
    for r in (nine(), Extension(3).plane()):
        w = signs(join(r, seed))
        assert folded(w, len(r.columns)) == signs(seed).columns
    for u in normalized(5):
        # Test all 16 reversal choices independently of the two-bit test.
        def ok(b):
            return all(prod(u.columns[-j if b >> i & 1 else j][i] for i in range(4)) == 1
                       for j in range(5))
        v = reorient(u, u.zero)
        assert (v is not None) == any(ok(i) for i in range(16))
        if v is not None:
            check_signs(v, u.zero, common=True)
    for k in (1, 2, 3, 4):
        u, h = power(k)
        u = normalize(u, h)
        check_signs(u, u.zero, common=True)
        f = extend(u, seed)
        check_signs(f, f.zero, strict=True)
        test_obstruction(f, False)
        collapsed = folded(f, len(u.columns))
        a, b, c, e = (prod(row) for row in u.words())
        assert a == b and c == e
        for x, y, z in zip(seed.columns[1:], signs(seed).columns[1:], collapsed[1:]):
            scale = a if x[0] or x[1] else c
            assert z == tuple(scale*t for t in y)
    print("Checked the resistant seed, projected masks, rotations and reversal test.")


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--large", action="store_true", help="also check p=7 and a composite base")
    args = ap.parse_args()
    check_five()
    check_resistant()
    check_recovery(3)
    check_recovery(5)
    for z in (five(), cyclic25()):
        check_sparse(z, strict=True)
        assert any(len(set(t)) != 1 for t in correlations(z))
    check_sparse(nine(), flat=True)
    check_axis(nine(), check_axis(nine(), five()))
    check_axis(nine(), cyclic25())
    for k in range(4):
        u, h = power(k)
        check_signs(u, h, common=True)
        for q in (five(), nine(), cyclic25()):
            w = extend(u, q)
            check_signs(w, h+q.zero)
            assert [prod(x) for x in w.columns] == (
                [1]+[-1]*(len(q.columns)-1))*len(u.columns)
    for k, j, l in ((1, 0, 1), (0, 1, 0), (2, 1, 1), (3, 0, 2)):
        u, h = power(k)
        v, b = power(l)
        q = tower(1, j)
        w = extend(u, q)
        z = compose(w, h+q.zero, v, b)
        check_signs(z)
        assert len(z.columns) == (2**k+1)*(9**j*5)*(2**l+1)
    print("Passed the fivefold lift, split examples, repeated products and two cuts.")
    for p, variant in [(3, 0), (3, 1), (5, 0)]+([(7, 2)] if args.large else []):
        check_field(p, variant)
        print(f"Checked every shift in dimension four over F_{p} with variant {variant}.")
    check_sparse(tower(3), strict=True)
    if args.large:
        q = tower(15)
        shifts_to_test = (q.zero, (1,)*len(q.shape), (0,)*4+(1,)*4+(0,),
                          (0,)*(len(q.shape)-1)+(1,))
        check_sparse(q, strict=True, sample=shifts_to_test)
        print(f"Composite base 15: all {len(q.columns)} sites and four sampled shifts.")


if __name__ == "__main__":
    main()
