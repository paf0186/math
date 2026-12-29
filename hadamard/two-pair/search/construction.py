"""Executable versions of the recursive constructions. Standard library only.

A group of shape (r,s) is Z/r x Z/s with the last axis changing fastest.
The four entries of a column all belong to the same group element.
Use check_products.py to compare these formulas with direct correlations.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
import json
from math import prod

Shape = tuple[int, ...]
Column = tuple[int, int, int, int]


def points(shape: Shape):
    return product(*(range(r) for r in shape))


def move(shape: Shape, offset: Shape, direction: int = 1) -> tuple[int, ...]:
    """Index permutation x -> offset + direction*x."""
    result = (0,)
    assert len(shape) == len(offset)
    for n, a in zip(shape, offset):
        shifts = [(a + direction*i) % n for i in range(n)]
        result = tuple(n*j+i for j in result for i in shifts)
    return result


@dataclass(frozen=True)
class Quad:
    shape: Shape
    columns: tuple[Column, ...]

    def __post_init__(self):
        if any(n < 1 for n in self.shape) or len(self.columns) != prod(self.shape):
            raise ValueError("invalid group shape")

    @property
    def zero(self):
        return (0,)*len(self.shape)

    def reflect(self, h=None):
        return move(self.shape, self.zero if h is None else h, -1)

    def words(self):
        return tuple(zip(*self.columns))


def symbol(k: int) -> Column:
    """0 denotes the central (1,1,1,1). A signed label ±i selects entry i."""
    if not k:
        return (1, 1, 1, 1)
    assert 1 <= abs(k) <= 4
    return tuple((2 if k > 0 else -2) if j == abs(k) else 0 for j in range(1, 5))


def decode(x: Column) -> Column:
    n = sum(x)
    assert n % 2 == 0
    return tuple(n//2 - y for y in x)


def signs(q: Quad):
    return Quad(q.shape, tuple(decode(x) for x in q.columns))


def five():
    return Quad((5,), tuple(map(symbol, (0, -1, -3, 4, 2))))


def cyclic25():
    # A nonsymmetric split input on the cyclic group, independent of the plane family.
    pairs = [
        ((6, 22), (1, 3, 9, 16, 23, 24)), ((19, 20), (2, 5)),
        ((8, 15), (7, 10, 12, 13, 14, 18)), ((4, 17), (11, 21)),
    ]
    cols = {0: symbol(0)}
    for i, (positive, negative) in enumerate(pairs, 1):
        for x in positive+negative:
            assert x not in cols
            cols[x] = symbol(i if x in positive else -i)
    return Quad((25,), tuple(cols[i] for i in range(25)))


def nine():
    def site(x, y):
        if x == y == 0:
            return symbol(0)
        k, = (i for i, z in enumerate((x, y, x+y, x-y), 1) if z % 3 == 0)
        return symbol(-k)
    return Quad((3, 3), tuple(site(x, y) for x, y in points((3, 3))))


@lru_cache(maxsize=81)
def combine(u: Column, v: Column) -> Column:
    a, b, c, d = u
    x, y, z, t = v
    twice = (a*(x+z)+b*(x-z), a*(y-t)+b*(y+t),
             c*(z+x)+d*(z-x), c*(t-y)+d*(t+y))
    assert all(w % 2 == 0 for w in twice)
    return tuple(w//2 for w in twice)


def join(flat: Quad, split: Quad) -> Quad:
    return Quad(flat.shape+split.shape, tuple(combine(x, y)
                for x in flat.columns for y in split.columns))


def factorization(a: int):
    if a < 1 or a % 2 == 0:
        raise ValueError("the fourth-power parameter must be positive and odd")
    p = 3
    while p*p <= a:
        while a % p == 0:
            yield p
            a //= p
        p += 2
    if a > 1:
        yield a


class Extension:
    """The field with p² elements, represented by x + y*T with T² a nonsquare."""

    def __init__(self, p: int):
        if list(factorization(p)) != [p]:
            raise ValueError("an odd prime is required")
        self.p = p
        self.squares = {i*i % p for i in range(1, p)}
        self.nu = next(i for i in range(2, p) if i not in self.squares)
        self.values = tuple(points((p, p)))

    def norm(self, x):
        return (x[0]**2 - self.nu*x[1]**2) % self.p

    def chi(self, x):
        n = self.norm(x)
        return 0 if n == 0 else 1 if n in self.squares else -1

    def sub(self, x, y):
        return (x[0]-y[0]) % self.p, (x[1]-y[1]) % self.p

    def div(self, x, y):
        k = pow(self.norm(y), -1, self.p)
        return ((x[0]*y[0]-self.nu*x[1]*y[1])*k % self.p,
                (x[1]*y[0]-x[0]*y[1])*k % self.p)

    def axes(self, variant=0):
        """Two sign eigenvectors, one per family of parallel subfield lines."""
        p = self.p
        a, b = next(x for x in self.values if self.chi(x) == -1)
        inv = pow(b, -1, p)
        A, B = {None: 1}, {None: -1}
        for x, y in self.values:
            # Coordinates in the basis (1, a+b*T).
            v = y*inv % p
            u = (x-a*v) % p
            A[x, y] = 1 if (v+variant) % p <= p//2 else -1
            B[x, y] = 1 if (u+2*variant) % p <= p//2 else -1
        return A, B

    def plane(self, variant=0) -> Quad:
        """Four columns of the plane construction, in sparse coordinates."""
        A, B = self.axes(variant)
        h = {i: int(A[i] != B[i]) for i in A}
        constant = {}
        for t in (0, 1):
            half = [i for i in A if h[i] == t]
            assert len(half) == (self.p**2+1)//2
            for j, i in enumerate(half):
                constant[i] = 1 if (j+variant) % len(half) <= len(half)//2 else -1

        def site(x, y):
            if x == (0, 0) and y == (0, 0):
                return symbol(0)
            slope = self.div(y, x) if x != (0, 0) else None
            r = self.chi(x if slope is not None else y)
            d = constant[slope]
            j = int(d != r*A[slope])
            return symbol(d*(1+2*h[slope]+j))
        return Quad((self.p,)*4, tuple(site(x, y) for x in self.values for y in self.values))


def tower(a=1, j=0, *, resistant=False) -> Quad:
    """A split input of size a^4 * 9^j times 5, or times 25 with no alignable triple."""
    if j < 0:
        raise ValueError("the exponent must be nonnegative")
    h = cyclic25() if resistant else five()
    for _ in range(j):
        h = join(nine(), h)
    for p in factorization(a):
        h = join(Extension(p).plane(), h)
    return h


def golay(k: int):
    if k < 0:
        raise ValueError("the exponent must be nonnegative")
    a = b = (1,)
    for _ in range(k):
        a, b = a+b, a+tuple(-x for x in b)
    return a, b


def power(k: int) -> tuple[Quad, Shape]:
    """Fold two Golay pairs of lengths 2^k and 1. Return words and reflection."""
    a, b = golay(k)
    rows = (a+(1,), a+(-1,), b+(1,), b+(-1,))
    return Quad((len(a)+1,), tuple(zip(*rows))), (len(a)-1,)


def normalize(u: Quad, h: Shape) -> Quad:
    """Centre an odd input and set the four central signs to +1."""
    if any(n % 2 == 0 for n in u.shape):
        raise ValueError("normalization here assumes odd length")
    half = tuple((t*pow(2, -1, n)) % n for t, n in zip(h, u.shape))
    order = move(u.shape, half)
    v = u.columns[order[0]]
    return Quad(u.shape, tuple(tuple(a*b for a, b in zip(v, u.columns[k])) for k in order))


def reorient(u: Quad, h: Shape):
    """Return a common cut if any independent reversal at h supplies one.

    The input must be paired. Whole-word negations are not included.
    """
    reflected = u.reflect(h)
    for b, c in product((False, True), repeat=2):
        def row(x, y):
            return (y[0] if b else x[0], x[1], y[2] if c else x[2], x[3])
        v = tuple(row(x, u.columns[i]) for x, i in zip(u.columns, reflected))
        if all(prod(z) == 1 for z in v):
            return Quad(u.shape, v)
    return None


def halves(a, b):
    return (a+b)//2, (a-b)//2


def extend(u: Quad, v: Quad) -> Quad:
    """Common cut u times split v. The result is paired at (centre(u),0)."""
    def site(x, y, ystar):
        a, c = halves(x[0], x[1])
        b, d = halves(x[2], x[3])
        return decode((a*y[0]-c*ystar[1], a*y[1]+c*ystar[0],
                       b*y[2]-d*ystar[3], b*y[3]+d*ystar[2]))
    pairs = tuple(zip(v.columns, (v.columns[t] for t in v.reflect())))
    return Quad(u.shape+v.shape, tuple(site(x, y, z) for x in u.columns for y, z in pairs))


def compose(u: Quad, h: Shape, v: Quad, k: Shape) -> Quad:
    """Periodic Yang product. This outputs a complementary sign quadruple."""
    def site(x, X, y, Y):
        a, c = halves(x[0], x[1])
        b, d = halves(x[2], x[3])
        A, C = halves(X[0], X[1])
        B, D = halves(X[2], X[3])
        f, e = halves(y[0], y[1])
        g, t = halves(y[2], y[3])
        F, _ = halves(Y[0], Y[1])
        G, T = halves(Y[2], Y[3])
        return (a*F+c*g-B*e+d*t, b*F+d*G+A*e-c*T,
                a*G-c*f-b*t-D*e, b*g-d*f+a*T+C*e)
    r, s = u.reflect(h), v.reflect(k)
    return Quad(u.shape+v.shape, tuple(site(x, u.columns[r[i]], y, v.columns[s[j]])
                for i, x in enumerate(u.columns) for j, y in enumerate(v.columns)))


def main():
    ap = argparse.ArgumentParser(description="Write the four sign words in row-major order")
    ap.add_argument("--a", type=int, default=1, help="positive odd fourth-power base")
    ap.add_argument("--j", type=int, default=0, help="power of nine")
    ap.add_argument("--k", type=int, help="extend with a common cut of size 2^k+1")
    ap.add_argument("--l", type=int, help="finish with a Yang factor of size 2^l+1")
    ap.add_argument("--resistant", action="store_true",
                    help="start with 25 and retain the independent-shift obstruction through --k")
    args = ap.parse_args()
    if args.resistant and args.k == 0:
        ap.error("use k >= 1 in the resistant family")
    v = tower(args.a, args.j, resistant=args.resistant)
    w, h = signs(v), v.zero
    if args.k is not None:
        u, c = power(args.k)
        if args.resistant:
            u, c = normalize(u, c), u.zero
        w, h = extend(u, v), c+v.zero
    if args.l is not None:
        t, b = power(args.l)
        w, h = compose(w, h, t, b), None
    print(json.dumps(dict(shape=w.shape, reflection=h,
                          words=[''.join('+' if x == 1 else '-' for x in r)
                                 for r in w.words()])))


if __name__ == "__main__":
    main()
