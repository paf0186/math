"""Generate normalized, paired sign quadruples on an odd cyclic group.

Binary labels, directions, and sets of shifts are little-endian bit masks.
Bit i corresponds to the i-th orbit in Cyclic.reps. Word bitsets instead
have one bit per residue, including the zero residue. A set bit means -1.
The multiplier group may have short orbits. No primality test is used.
"""
from __future__ import annotations

from dataclasses import dataclass
from math import gcd
from typing import Iterator


def bits(x: int) -> Iterator[int]:
    """Indices of set bits, from least to most significant."""
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b


def span(basis: tuple[int, ...]) -> Iterator[int]:
    """Traverse the binary span in reflected Gray order."""
    x = 0
    yield x
    for j in range(1, 1 << len(basis)):
        x ^= basis[(j & -j).bit_length() - 1]
        yield x


def eliminate(columns: list[tuple[int, int]], target: int):
    """Solve a binary system. Each column carries a distinct variable bit.

    Return one preimage, a basis of the kernel, and the rank. Return None
    for an inconsistent system. Pivot vectors carry their own preimages.
    """
    pivots = {}
    kernel = []
    for bit, col in columns:
        while col:
            lead = col.bit_length()
            if lead not in pivots:
                pivots[lead] = (bit, col)
                break
            b, v = pivots[lead]
            bit ^= b
            col ^= v
        else:
            kernel.append(bit)
    result = 0
    while target:
        lead = target.bit_length()
        if lead not in pivots:
            return None
        b, v = pivots[lead]
        result ^= b
        target ^= v
    return result, tuple(kernel), len(pivots)


class Cyclic:
    def __init__(self, m: int, h: int = 1):
        if m < 3 or m % 2 == 0 or gcd(h, m) != 1:
            raise ValueError("need odd m >= 3 and a unit multiplier")
        self.m, self.h = m, h % m
        group, y = [], 1
        while True:
            group.append(y)
            y = y * h % m
            if y == 1:
                break
        if len(group) % 2 == 0:
            raise ValueError("this search uses odd order multipliers")
        self.group = tuple(group)
        reps = []
        self.index = [-1] * m
        self.orientation = [0] * m
        positive, negative = [], []
        for x in range(1, m):
            if self.index[x] >= 0:
                continue
            plus = {x * a % m for a in group}
            minus = {m - a for a in plus}
            assert plus.isdisjoint(minus)
            for a in plus | minus:
                self.index[a] = len(reps)
                self.orientation[a] = int(a in minus)
            reps.append(x)
            positive.append(sum(1 << a for a in plus))
            negative.append(sum(1 << a for a in minus))
        self.reps = tuple(reps)
        self.pos, self.neg = tuple(positive), tuple(negative)
        self.k, self.limit = len(reps), 1 << len(reps)
        self.E = self.limit - 1
        self.all_sites = (1 << m) - 1
        self.bit = tuple(0 if i == -1 else 1 << i for i in self.index)
        self.square_map = tuple(self.bit[(2*x) % m] for x in reps)
        assert sum(self.square_map) == self.E
        self._basis = tuple(x | y for x, y in zip(self.pos, self.neg))
        self._mul = None
        if self.k <= 8:
            labels = [self.expand(i) for i in range(self.limit)]
            self._mul = [[self._convolve(x, y) for y in labels] for x in labels]

    def expand(self, a: int) -> int:
        return sum(self._basis[i] for i in bits(a))

    def word(self, a: int, u: int) -> int:
        """Negative sites of the first word of a pair, positive at 0."""
        return sum(self.pos[i] for i in bits(u)) | sum(self.neg[i] for i in bits(u ^ a))

    def rotate(self, x: int, d: int) -> int:
        return ((x >> d) | (x << (self.m-d))) & self.all_sites

    def corr(self, x: int, d: int) -> int:
        return self.m - 2 * (x ^ self.rotate(x, d)).bit_count()

    def _convolve(self, x: int, y: int) -> int:
        # y is symmetric. The coefficient at d is the parity of the intersection.
        return sum(((x & self.rotate(y, d)).bit_count() & 1) << i
                   for i, d in enumerate(self.reps))

    def mul(self, a: int, b: int) -> int:
        if self._mul is not None:
            return self._mul[a][b]
        return self._convolve(self.expand(a), self.expand(b))

    def square(self, a: int) -> int:
        return sum(self.square_map[i] for i in bits(a))

    def inverse(self, a: int):
        answer = eliminate([(1 << i, self.mul(a, 1 << i)) for i in range(self.k)], self.E)
        if answer is None:
            return None
        j, kernel, rank = answer
        assert not kernel and rank == self.k and self.mul(j, a) == self.E
        return j

    def bezout(self, v: int, d: int):
        cols = [(1 << i, self.mul(v, 1 << i)) for i in range(self.k)]
        cols += [(1 << (self.k+i), self.mul(d, 1 << i)) for i in range(self.k)]
        solution = eliminate(cols, self.E)
        if solution is None:
            return None
        point, kernel, rank = solution
        assert rank == len(kernel) == self.k
        return point & self.E, point >> self.k

    def labels(self, v: int, d: int):
        """All four-label solutions at prescribed V,D, without multiplicity."""
        if d == self.E:
            e = self.E ^ self.square(v)
            for a in range(self.limit):
                t = e ^ self.mul(a, v)
                yield a, a ^ d, t ^ v, t
            return
        coeffs = self.bezout(v, d)
        if coeffs is None:
            return
        p, q = coeffs
        for z in range(self.limit):
            a, t = v ^ p ^ self.mul(d, z), q ^ self.mul(v, z)
            yield a, a ^ d, t ^ v, t

    def prescribed_product(self, v: int):
        """Faster parametrization at a unit V. Both masks may now vary."""
        j = self.inverse(v)
        if j is None:
            raise ValueError("use labels(v,d) with a nonunit product")
        for d in range(self.limit):
            for t in range(self.limit):
                a = v ^ self.mul(j, self.E ^ self.mul(d, t))
                yield a, a ^ d, t ^ v, t

    def det(self, a: int, b: int, s: int, t: int) -> int:
        return self.mul(s, s ^ a) ^ self.mul(t, t ^ b)

    def slope(self, a: int, s: int, u: int) -> int:
        return (self.square(u) ^ self.mul(a | s, u)
                ^ self.mul(s, a & u) ^ self.mul(a, s & u))

    def class_sets(self, a: int, s: int) -> tuple[int, ...]:
        return (self.E ^ (a | s), s & ~a, a & ~s, a & s)

    def cycles(self) -> list[int]:
        """Doubling cycle lengths on the signed multiplier orbits."""
        seen = set()
        degrees = []
        for i in range(self.k):
            if i not in seen:
                n = 0
                while i not in seen:
                    seen.add(i)
                    n += 1
                    i = self.square_map[i].bit_length()-1
                degrees.append(n)
        return sorted(degrees)


class Pair:
    """Fixed labels for two words. Edge weights give exact integer changes."""
    def __init__(self, g: Cyclic, a: int, s: int):
        self.g, self.a, self.s = g, a, s
        f, h = self.words(0)
        self.base = tuple(g.corr(f, d)+g.corr(h, d) for d in g.reps)
        # A global flip is free on each occupied class other than (0,0).
        # Fix the first bit of that class. The omitted bits give a multiplicity.
        self.gauge = tuple(c for c in g.class_sets(a, s)[1:] if c)
        fixed = sum(c & -c for c in self.gauge)
        self.columns = [(1 << i, g.slope(a, s, 1 << i)) for i in bits(g.E ^ fixed)]
        orient, bit = g.orientation, g.bit
        groups = []
        for d in g.reps:
            edges = {}
            for x in range(g.m):
                y = (x+d) % g.m
                if not orient[(x+y) % g.m]:
                    continue
                if bool(bit[x] & a) != bool(bit[y] & a) or bool(bit[x] & s) != bool(bit[y] & s):
                    continue
                toggle = bit[x] ^ bit[y]
                if toggle:
                    sign = 1-2*(((f >> x) ^ (f >> y)) & 1)
                    edges[toggle] = edges.get(toggle, 0) + sign
            groups.append(tuple((t, w) for t, w in edges.items() if w))
        self.groups = tuple(groups)
        # Cache only the small pair tables. Large symbolic jobs evaluate on demand.
        self._values = {} if g.k <= 10 else None

    def words(self, u: int) -> tuple[int, int]:
        f = self.g.word(self.a, u)
        return f, f ^ self.g.expand(self.s)

    def vector(self, u: int) -> tuple[int, ...]:
        if self._values is not None:
            hit = self._values.get(u)
            if hit is not None:
                return hit
        result = tuple(b-8*sum(w for t, w in edges if (t & u).bit_count() & 1)
                       for b, edges in zip(self.base, self.groups))
        if self._values is not None:
            self._values[u] = result
        return result

    def verify(self):
        """Compare coefficients, symmetries and energy with direct word products."""
        for u in range(self.g.limit):
            f, h = self.words(u)
            v = tuple(self.g.corr(f, d)+self.g.corr(h, d) for d in self.g.reps)
            assert self.vector(u) == v
            for c in self.gauge:
                assert self.vector(u ^ c) == v
            binary = sum(((x-y)//8 & 1) << i for i, (x, y) in enumerate(zip(self.base, v)))
            assert binary == self.g.slope(self.a, self.s, u)


@dataclass(frozen=True)
class Affine:
    point: int
    directions: tuple[int, ...]
    rank: int
    multiplicity: int


def linear(left: Pair, right: Pair):
    g = left.g
    target = sum((((x+y)//8) & 1) << i for i, (x, y) in enumerate(zip(left.base, right.base)))
    columns = left.columns + [(bit << g.k, col) for bit, col in right.columns]
    result = eliminate(columns, target)
    if result is None:
        return None
    return Affine(*result, 1 << (len(left.gauge)+len(right.gauge)))


def evaluate(left: Pair, right: Pair, u: int) -> tuple[int, ...]:
    g = left.g
    return tuple(x+y for x, y in zip(left.vector(u & g.E), right.vector(u >> g.k)))


def materialize(left: Pair, right: Pair, u: int) -> tuple[int, ...]:
    g = left.g
    return left.words(u & g.E) + right.words(u >> g.k)


def degree_two(left: Pair, right: Pair, space: Affine):
    """Interpolate P/16 modulo 2 on the affine solution space of the linear test.

    Each coefficient is a bit mask with one bit per shift. Start at the
    particular solution. Move along single and paired basis directions.
    """
    def code(u):
        v = evaluate(left, right, u)
        assert all(x % 16 == 0 for x in v)
        return sum(((x // 16) & 1) << i for i, x in enumerate(v))

    p, dirs = space.point, space.directions
    b = code(p)
    terms = [b ^ code(p ^ x) for x in dirs]
    mixed = [[b ^ terms[i] ^ terms[j] ^ code(p ^ dirs[i] ^ dirs[j])
              for j in range(i)] for i in range(len(dirs))]
    return b, terms, mixed


def gray_values(space: Affine, coeffs):
    """Return (orientation bits, failed mod-32 equations) with incremental updates."""
    value, terms, mixed = coeffs
    now = space.point
    yield now, value
    y = 0
    for j in range(1, 1 << len(terms)):
        i = (j & -j).bit_length()-1
        value ^= terms[i]
        for t in bits(y & ~(1 << i)):
            value ^= mixed[i][t] if t < i else mixed[t][i]
        y ^= 1 << i
        now ^= space.directions[i]
        yield now, value


def solve(left: Pair, right: Pair, space: Affine, validate=False):
    """List gauge representatives passing mod 32, then test exact correlations."""
    for u, failed in gray_values(space, degree_two(left, right, space)):
        if validate:
            p = evaluate(left, right, u)
            assert all(x % 16 == 0 for x in p)
            assert failed == sum(((x//16) & 1) << j for j, x in enumerate(p))
        if not failed:
            yield u, not any(evaluate(left, right, u))
