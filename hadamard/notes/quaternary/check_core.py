"""Check the affine sign parametrization on all dephased order-six masks.

The first row and column are all ones. Rows are packed as binary words.
"""
from itertools import combinations, product
from pairs import signed

N = 5
J = (1 << N) - 1


def affine(b):
    # Choose off-diagonal entries on the first four vertices.
    for choice in range(64):
        f = [(row.bit_count() // 2 % 2) << i for i, row in enumerate(b)]
        for k, (i, j) in enumerate(combinations(range(N - 1), 2)):
            if choice >> k & 1:
                f[i] |= 1 << j
                f[j] |= 1 << i
        for i in range(N - 1):
            if f[i].bit_count() % 2:
                f[i] |= 1 << (N - 1)
                f[-1] |= 1 << i
        t = [J] * N
        for i, j in product(range(N), repeat=2):
            if f[i] >> j & 1:
                t[i] ^= b[j]
        yield tuple(t)


def balances(b, t):
    cols = [(1, 0)] * (N + 1)
    rows = [cols] + [[(1, 0)] + signed(x, y, N) for x, y in zip(b, t)]
    errors = []
    for lines in (rows, list(zip(*rows))):
        for u, v in combinations(lines, 2):
            errors.append(sum(a*c + d*e for (a, d), (c, e) in zip(u, v)))
            errors.append(sum(d*c - a*e for (a, d), (c, e) in zip(u, v)))
    return errors


def main():
    # Classify the row supports up to permutations of rows and columns.
    # A weight-four row misses one point. A triple of such rows is
    # incompatible with any weight-two row, which would need all three
    # missed points. Enumerate anyway to check the two shapes.
    candidates = [v for v in range(1, J) if v.bit_count() % 2 == 0]
    shapes = set()
    for b in combinations(candidates, N):
        if not all((i & j).bit_count() % 2 for i, j in combinations(b, 2)):
            continue
        shapes.add(tuple(sorted(x.bit_count() for x in b)))
    if shapes != {(4, 4, 4, 4, 4), (2, 2, 2, 2, 4)}:
        raise ValueError(shapes)
    # In the second case all four short rows contain the one missed point.
    for b in ([J ^ (1 << i) for i in range(N)], [17, 18, 20, 24, 15]):
        choices = set(affine(b))
        exact = 0
        for t in choices:
            errors = balances(b, t)
            if any(e % 4 for e in errors):
                raise ValueError((b, t))
            exact += not any(errors)
        if (len(choices), exact) != (64, 12):
            raise ValueError((b, len(choices), exact))
        print(b, len(choices), "pass modulo four,", exact, "are exact")


if __name__ == "__main__":
    main()
