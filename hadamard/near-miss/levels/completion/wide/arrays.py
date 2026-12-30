"""Test inputs for matching arrays, using the study's four.py."""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from four import array


def sequences(q):
    # One word per distinct periodic autocorrelation, then unordered tuples.
    ac = {}
    for x in range(1 << q):
        key = tuple(q - 2*(x ^ (((x << k) | (x >> (q-k))) % (1 << q))).bit_count()
                    for k in range(1, q//2+1))
        ac.setdefault(key, x)
    pairs = {}
    for x, y in itertools.combinations_with_replacement(ac, 2):
        pairs.setdefault(tuple(a+b for a, b in zip(x, y)), []).append((ac[x], ac[y]))
    forms = set()
    for k, u in pairs.items():
        for t in (-4, 4):
            v = pairs.get(tuple([-a for a in k[:-1]] + [t-k[-1]]), [])
            for x, y in itertools.product(u, v):
                forms.add(tuple(sorted(x+y)))
    return sorted(forms)


def pairing(x):
    n = len(x)
    p = []
    for i, r in enumerate(x):
        hits = [(j, sum(a*b for a, b in zip(r, s))) for j, s in enumerate(x) if i != j]
        ((j, z),) = [v for v in hits if v[1]]
        assert abs(z) == 4
        if j > i:
            p.append((i, j, z//4))
    return p


def factors(mask, q):
    x = [[1-2*((r >> j) & 1) for j in range(4*q)] for r in array(mask, q)]
    r, c = pairing(x), pairing(list(zip(*x)))
    v, u = [], []
    for i, k, s in r:
        for j, l, t in c:
            assert x[i][j] == s*t*x[k][l] and s*x[k][j] == t*x[i][l]
        v.append([(x[i][j]+t*x[i][l])//2 for j, l, t in c])
        u.append([(x[i][j]-t*x[i][l])//2 for j, l, t in c])
    return v, u


if __name__ == '__main__':
    q = int(sys.argv[1])
    for idx, mask in enumerate(sequences(q)):
        v, u = factors(mask, q)
        print(q, idx, *mask)
        for row in v + u:
            print(*row)
