"""Expand the bordered sign matrices and check each row Gram entry exactly."""
from itertools import product
import json
from pathlib import Path

from check_products import check_signs, correlations
from construction import Quad, compose, power

FOLDER = Path(__file__).resolve().parents[1] / 'TwoPair' / 'data'


def signs(rows):
    return Quad((len(rows[0]),), tuple(tuple(1 if c == '+' else -1 for c in site)
                                      for site in zip(*rows)))


EVEN = signs(('--++--++++', '+-+---+-++', '+---+--+++', '+-+-+--+-+'))
ODD = signs(('+-+',)*4)


def split(q):
    s = tuple(map(sum, q.words()))
    assert sum(x*x for x in s) == 4
    if len(q.columns) % 2:
        return s, tuple(-x for x in s)
    w = tuple(-1 if x < 0 else 1 for x in s)
    return w, tuple(x-y for x, y in zip(s, w))


def gram(rows):
    """For sign rows, the inner product is n minus twice the Hamming distance."""
    n = len(rows)
    packed = []
    for row in rows:
        assert len(row) == n and set(row) <= {1, -1}
        r = sum(1 << i for i, x in enumerate(row) if x < 0)
        for t in packed:
            assert 2*(r ^ t).bit_count() == n
        packed.append(r)


def border(n, m, side, corner, core):
    rows = []
    for i in range(n):
        rows.append([corner(i, j) for j in range(n)] +
                    [side(i, j) for j in range(n) for _ in range(m)])
    for i, x in product(range(n), range(m)):
        rows.append([side(i, j) for j in range(n)] +
                    [core(i, j, x, y) for j in range(n) for y in range(m)])
    gram(rows)
    return len(rows)


def cell_table(n, relabel=True):
    """Use the original four sign tables with the two independent relabellings."""
    data = json.loads((FOLDER / f'coupled{2*n}.json').read_text())
    E, O = {20: ((0, 2, 1, 3), (2, 0, 1, 3)),
            28: ((0, 2, 3, 1), (2, 3, 0, 1))}[n]
    if not relabel:
        E = O = tuple(range(4))
    def cell(i, j):
        a, c, d = (1 if data[z][i][j] == '+' else -1 for z in 'ACD')
        return E[int(data['even'][i][j])-1], O[int(data['odd'][i][j])-1], a, c, a*d
    return tuple(tuple(cell(i, j) for j in range(n)) for i in range(n))


def coupled(n, q):
    table = cell_table(n)
    def cell(i, j):
        return table[i][j]
    m = len(q.columns)
    def core(i, j, x, y):
        e, o, a, c, direction = cell(i, j)
        t = (direction*y-x) % m
        u, v = q.columns[t], q.columns[-t]
        return (a*(u[e]+v[e])+c*(u[o]-v[o]))//2
    def block(v):
        return lambda i, j: cell(i, j)[2]*v[cell(i, j)[0]]
    u, l = split(q)
    return border(n, m, block(u), block(l), core)


# Signed labels from the standard Goethals--Seidel array. Off-diagonal
# entries reverse the column, and the lower 3 by 3 transposes its off-diagonal blocks.
GS = ((1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1))


def gs(q, n, i, j, x, y):
    a, b = divmod(i, n)
    c, d = divmod(j, n)
    label = GS[a][c]
    w = GS[a][c] > 0
    direction = 1 if a == c else -1
    transpose = -1 if a and c and a != c else 1
    m = len(q.columns)//n
    r = (transpose*(direction*y-x)) % m
    s = (transpose*(direction*d-b)) % n
    return (1 if w else -1)*q.columns[r*n+s][abs(label)-1]


def axis(q, k):
    v, h = power(k)
    n = len(v.columns)
    z = compose(q, q.zero, v, h)
    m = len(q.columns)
    for t, a in enumerate(correlations(z)):
        assert sum(a) == (4*m*n if t == 0 else -4*n if t % n == 0 else 0)
    def small(w):
        return compose(Quad((1,), (w,)), (0,), v, h)
    u, l = map(small, split(q))
    check_signs(u)
    check_signs(l)
    # In odd inner length U is the fold itself. Otherwise the fold is U+L.
    for y, i in product(range(n), range(4)):
        folded = sum(z.columns[x*n+y][i] for x in range(m))
        assert folded == u.columns[y][i]+(0 if m % 2 else l.columns[y][i])
    return border(4*n, m, lambda i, j: gs(u, n, i, j, 0, 0),
                  lambda i, j: gs(l, n, i, j, 0, 0),
                  lambda i, j, x, y: gs(z, n, i, j, x, y))


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for q in (EVEN, ODD):
        check_signs(q, q.zero, defect=True)
        print(f"Length {len(q.columns)}. Verified bordered matrices at",
              [coupled(n, q) for n in (20, 28)], "and product matrices at",
              [axis(q, k) for k in (0, 1, 2)])


if __name__ == '__main__':
    main()
