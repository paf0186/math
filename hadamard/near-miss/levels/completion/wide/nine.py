"""Enumerate a family of complementary pairs of order eighteen."""
from collections import defaultdict
from functools import cache
from itertools import product
import sys

Q = 9
ALL = (1 << Q) - 1


def candidates():
    by_support = defaultdict(lambda: defaultdict(list))
    for a in product((-1, 0, 1), repeat=Q):
        if next((t for t in a if t), 1) < 0:
            continue
        mask = sum((x != 0) << j for j, x in enumerate(a))
        key = tuple(sum(x * a[(j+i) % Q] for j, x in enumerate(a)) for i in range(1, 5))
        by_support[mask][key].append(a)

    def mate(a, b):
        for key, left in by_support[a].items():
            right = by_support[b].get(tuple(-x for x in key), [])
            yield from product(left, right)

    for a in range(ALL+1):
        for b in range(a, ALL+1):
            if a.bit_count() + b.bit_count() != 8:
                continue
            for (u, w), (v, x) in product(mate(a, b), mate(ALL-a, ALL-b)):
                yield u, w, v, x


def positive(a):
    return min(a, tuple(-t for t in a))


@cache
def block(a, c, step):
    def change(u, shift):
        return positive(tuple(u[(step*i + shift) % Q] for i in range(Q)))
    return min((change(a, i), change(c, i)) for i in range(Q))


def reduce(a, b, c, d):
    return min(tuple(sorted((block(a, c, g), block(b, d, g)))) for g in (1, 2, 4, 5, 7, 8))


def square(a, b):
    for i in range(Q):
        yield [a[(j-i) % Q] for j in range(Q)] + [b[(j-i) % Q] for j in range(Q)]
    for i in range(Q):
        yield [-b[(i-j) % Q] for j in range(Q)] + [a[(i-j) % Q] for j in range(Q)]


def word(a):
    return sum((x+1)*3**i for i, x in enumerate(a))


def main():
    reps = sorted({reduce(*u) for u in candidates()})
    print(len(reps), 'representatives', file=sys.stderr)
    for idx, ((a, c), (b, d)) in enumerate(reps):
        print(Q, idx, *map(word, (a, b, c, d)))
        for mat in (square(c, d), square(a, b)):
            for row in mat:
                print(*row)


if __name__ == '__main__':
    main()
