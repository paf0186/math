"""Periodic fourth-root pairs on Z/m. Bit j means coefficient j."""

def star(a, m):
    return sum(((a >> j) & 1) << (-j % m) for j in range(m))


def mul(a, b, m):
    c = 0
    while a:
        bit = a & -a
        c ^= b << (bit.bit_length() - 1)
        a ^= bit
    return (c & ((1 << m) - 1)) ^ (c >> m)


def key(a, s, m):
    # Real and imaginary parts of each periodic autocorrelation.
    out = []
    for j in range(1, m // 2 + 1):
        def rotate(x):
            return (x >> j) | ((x & ((1 << j) - 1)) << (m - j))
        d = rotate(a) ^ a
        q = s ^ rotate(s)
        out.extend((m - d.bit_count() - 2 * (q & ~d).bit_count(),
                    d.bit_count() - 2 * ((q ^ a) & d).bit_count()))
    return tuple(out)


def witness(a, b, m):
    u, v = star(a, m), star(b, m)
    if mul(a, u, m) ^ mul(b, v, m) != 1:
        return None
    left = {}
    for s in range(0, 1 << m, 2):
        lam = mul(s, u, m)
        left.setdefault(lam ^ star(lam, m), {})[key(a, s, m)] = s
    for t in range(0, 1 << m, 2):
        lam = mul(t, v, m)
        d = left.get(lam ^ star(lam, m))
        if d:
            x = tuple(-z for z in key(b, t, m))
            if x in d:
                return d[x], t
    return None


def signed(a, s, m):
    return [((1, 0), (0, 1), (-1, 0), (0, -1))[
        ((a >> j) & 1) + 2 * ((s >> j) & 1)] for j in range(m)]


def verify(a, b, s, t, m):
    """Build the full 2m square and test every Gram entry independently."""
    x, y = signed(a, s, m), signed(b, t, m)
    rows = []
    for k in range(m):
        rows.append([z[(j-k) % m] for z in (x, y) for j in range(m)])
    for k in range(m):
        rows.append([(e*u, -e*v) for e, z in [(-1, y), (1, x)]
                     for j in range(m) for u, v in [z[(k-j) % m]]])
    for i, r in enumerate(rows):
        for j, q in enumerate(rows):
            re = sum(h*u + k*v for (h, k), (u, v) in zip(r, q))
            im = sum(k*u - h*v for (h, k), (u, v) in zip(r, q))
            if (re, im) != (2*m*(i == j), 0):
                raise ValueError((m, i, j, re, im))


def main():
    # a = b + 1 in F_2[C_m]. Each b is symmetric and omits zero.
    for m, b, s, t in [(9, 72, 404, 180), (11, 1542, 1434, 240),
                        (13, 7182, 7562, 588), (15, 28686, 11220, 5064),
                        (17, 116814, 47400, 27215), (19, 507966, 94056, 113112)]:
        verify(b ^ 1, b, s, t, m)
        print("Verified Q of order", 2*m, "with mask", b)
    for m, b in [(11, 1542), (17, 122910), (17, 116814)]:
        answer = witness(b ^ 1, b, m)
        if (answer is None) != (b == 122910):
            raise ValueError((m, b, answer))
        if answer is not None:
            verify(b ^ 1, b, *answer, m)
        print("Search", m, b, answer)


if __name__ == "__main__":
    main()
