"""Check the paper's finite identities by unpacked integer arithmetic.

Python 3.10+, standard library only. Run from any working directory.
The JSON files are from Schumer's v2 archive, see TwoPair/data/README.md.
"""
from itertools import combinations, product
import json
from pathlib import Path


LABELS = {
    5: ((0, 2, 1, 3), (2, 0, 1, 3)),
    7: ((0, 2, 3, 1), (2, 3, 0, 1)),
}

INCIDENCE = {
    5: [[0, 40, 60, 0], [40, 0, 0, 60], [0, 60, 40, 0], [60, 0, 0, 40]],
    7: [[0, 0, 140, 56], [140, 56, 0, 0], [56, 140, 0, 0], [0, 0, 56, 140]],
}


def coupled(t):
    data = json.loads((Path(__file__).parent / 'TwoPair' / 'data' /
                       f'coupled{8*t}.json').read_text())
    n = 4*t
    assert data['order'] == 2*n and data['t'] == t
    assert all(len(data[k]) == n and all(len(row) == n for row in data[k])
               for k in ['even', 'odd', 'A', 'B', 'C', 'D'])
    e, o = LABELS[t]
    counts = [[0]*4 for _ in range(4)]

    def cell(i, j):
        u, v = ('1234'.index(data[k][i][j]) for k in ['even', 'odd'])
        counts[u][v] += 1
        a, b, c, d = (1 - 2*'+-'.index(data[k][i][j]) for k in 'ABCD')
        assert b == -a*c*d and e[u]//2 == o[v]//2
        return e[u], o[v], a, c, a*d

    table = [[cell(i, j) for j in range(n)] for i in range(n)]
    assert counts == INCIDENCE[t]
    eps = [1]*4 + [-1]*4
    for i, k in product(range(n), repeat=2):
        plus, minus = ([[0]*8 for _ in range(8)] for _ in range(2))
        for (u, v, a, c, d), (r, s, b, f, g) in zip(table[i], table[k]):
            w = plus if d == g else minus
            w[u][r] += a*b
            w[u][s+4] += a*f
            w[v+4][r] += c*b
            w[v+4][s+4] += c*f
        for p, q in product(range(8), repeat=2):
            assert plus[p][q]+eps[p]*eps[q]*plus[q][p] == 2*t*(i == k and p == q)
            assert minus[p][q]+minus[q][p] == 0
    return table


def rows(table, words, border=False):
    m = len(words[0])
    if border:
        s = tuple(map(sum, words))
        u = s if m % 2 else tuple(-1 if x < 0 else 1 for x in s)
        l = tuple(-x for x in s) if m % 2 else tuple(x-y for x, y in zip(s, u))
        for row in table:
            yield ([a*l[e] for e, _, a, _, _ in row] +
                   [a*u[e] for e, _, a, _, _ in row for _ in range(m)])
    for row in table:
        for x in range(m):
            out = [a*u[e] for e, _, a, _, _ in row] if border else []
            for e, o, a, c, direction in row:
                for y in range(m):
                    w = (direction*y-x) % m
                    out.append((a*(words[e][w]+words[e][-w]) +
                                c*(words[o][w]-words[o][-w]))//2)
            yield out


def verify(words, tables, border=False):
    m = len(words[0])
    assert len(words) == 4 and all(len(w) == m and set(w) <= {1, -1} for w in words)
    profiles = []
    for w in words:
        profiles.append({sum(1 << (d-1) for d in range(1, m//2+1)
                             if w[(c+d) % m] != w[(c-d) % m]) for c in range(m)})
    if not border:
        assert all(not (x & y & z) for x, y, z in combinations(profiles, 3))
    mask = [tuple(w[x]*w[-x] for x in range(m)) for w in words]
    assert mask[0] == mask[1] and mask[2] == mask[3]
    for d in range(1, m):
        assert sum(w[x]*w[(x+d) % m] for w in words for x in range(m)) == -4*border
    for table in tables:
        order = len(table)*(m+border)
        packed = []
        for row in rows(table, words, border):
            assert len(row) == order and set(row) <= {1, -1}
            x = sum(1 << i for i, a in enumerate(row) if a == -1)
            assert all(2*(x ^ y).bit_count() == order for y in packed)
            packed.append(x)
        assert len(packed) == order
        print(f'Length {m}, border {border}, order {order}. Checked all entries and row pairs.')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    tables = [coupled(t) for t in (5, 7)]
    print('Both incidence matrices and both sets of coefficient identities hold.')
    verify([tuple(1-2*'+-'.index(x) for x in w)
            for w in ('+++-+--+-++', '+++--++--++', '+++++--+++-', '+++-+--+-+-')], tables)
    cosets = ((1, 2, 8, 10), (2, 10), (4, 8, 10), (2, 5, 8))
    negative = [{a*b % 19 for a in r for b in (1, 7, 11)} for r in cosets]
    verify([tuple(1-2*(x in r) for x in range(19)) for r in negative], tables)
    negative = [{0, 1, 4, 5}, {1, 3, 4, 5, 7}, {1, 2, 3, 5, 6}, {1, 3, 5, 6, 8}]
    verify([tuple(1-2*(x in r) for x in range(10)) for r in negative], tables, True)
    verify([(1, -1, 1)]*4, tables, True)


if __name__ == '__main__':
    main()
