"""Recheck the update's examples independently of the binary sign filter."""

from itertools import product

UNITS = (1, 1j, -1, -1j)


def sequences(m, support):
    base = [1j if j in support else 1 for j in range(m)]
    # Negating the whole sequence does not affect any autocorrelation.
    for tail in product((1, -1), repeat=m - 1):
        yield [base[0]] + [z * sign for z, sign in zip(base[1:], tail)]


def correlations(x):
    # All inputs, products and sums are small Gaussian integers.
    m = len(x)
    return tuple(sum(x[(j + h) % m] * z.conjugate() for j, z in enumerate(x))
                 for h in range(1, m // 2 + 1))


def matching_count(half):
    b = set(half) | {17 - j for j in half}
    left = {correlations(x) for x in sequences(17, b | {0})}
    return sum(tuple(-z for z in correlations(y)) in left
               for y in sequences(17, b))


def check_energy(x, y):
    m = len(x)
    p = 2 * sum((z.real ** 2 + z.imag ** 2)
                for z in (a + b for a, b in zip(correlations(x), correlations(y))))
    q = []
    for k in range(m):
        q.append([z[(j-k) % m] for z in (x, y) for j in range(m)])
    for k in range(m):
        q.append([e * z[(k-j) % m].conjugate()
                  for e, z in [(-1, y), (1, x)] for j in range(m)])
    h = []
    for row in q:
        real = [int(((1+1j)*z).real) for z in row]
        imag = [int(((1+1j)*z).imag) for z in row]
        h.append(real + [-v for v in imag])
        h.append(imag + real)
    error = sum(sum(a*b for a, b in zip(u, v)) ** 2
                for i, u in enumerate(h) for j, v in enumerate(h) if i != j)
    if error != 16*m*p or p % 8:
        raise ValueError((x, y, p, error))
    return int(p)


if __name__ == "__main__":
    for y, expected in [((-1, 1, 1), 8), ((1j, 1, 1), 32)]:
        if check_energy((1, 1, 1), y) != expected:
            raise ValueError(y)
    for pair in product(UNITS, repeat=6):
        check_energy(pair[:3], pair[3:])
    print("Energy identity checked for all 4096 pairs at length 3")
    for last, expected in [(4, 0), (6, 18)]:
        count = matching_count([1, 2, 3, last])
        if count != expected:
            raise ValueError((last, count))
        print("Last index", last, "normalized second sequences with a mate", count)
