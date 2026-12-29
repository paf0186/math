"""Additional algebraic inputs at the first positive four-circulant level."""
import csv
import itertools
import sys
from generate import packed, encode


def array(words, q):
    def row(i, j):
        # Section 9 of 2612.04791, Theorem 9.1. The signed index
        # selects a circulant. Use BR etc. above the first diagonal
        # block, -BR etc. below it, and switched order in the core.
        a, u = divmod(i, q)
        b, v = divmod(j, q)
        d = ((1, 2, 3, 4), (-2, 1, -4, 3),
             (-3, 4, 1, -2), (-4, -3, 2, 1))[a][b]
        if a != b:
            if a == 0 or b == 0:
                v = q-1-v
            else:
                u = q-1-u
        bit = (words[abs(d)-1] >> ((v-u) % q)) & 1
        return (1-2*bit) * (-1 if d < 0 else 1)
    return packed([[row(i, j) for j in range(4*q)] for i in range(4*q)])


def words(q):
    reps = {}
    for a in range(1 << q):
        ac = tuple(q - 2*(a ^ (((a << t) | (a >> (q-t))) % (1 << q))).bit_count()
                   for t in range(1, q))
        reps.setdefault(ac, a)
    levels = {}
    for acs in itertools.combinations_with_replacement(reps, 4):
        e = sum(sum(v)**2 for v in zip(*acs))
        if e:
            levels.setdefault(e, []).append(tuple(reps[a] for a in acs))
    return levels[min(levels)]


if __name__ == '__main__':
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['id', 'n', 'group', 'trial', 'class', 'x', 'target'])
    for q in range(2, 9):
        for i, a in enumerate(words(q)):
            x = array(a, q)
            out.writerow([100000*q+i, 4*q, 'four', i, -1, encode(x), '.'])


def gs_witness(x):
    """Optimize distances among displayed GS arrays with zero combined PAF."""
    n = len(x)
    q = n//4
    # Cost of one word is the distance in its block in the top block row.
    # Each word occurs four times, up to transposes and reversals.
    choices = []
    for j in range(4):
        best = {}
        target = (x[0] >> (j*q)) & ((1 << q)-1)
        if j:
            target = int(f'{target:0{q}b}'[::-1], 2)
        for a in range(1 << q):
            ac = tuple(q - 2*(a ^ (((a << t) | (a >> (q-t))) % (1 << q))).bit_count()
                       for t in range(1, q))
            c = ((a ^ target).bit_count(), a)
            best[ac] = min(best.get(ac, c), c)
        choices.append(best)
    optimum = (n*n+1, ())
    for a, b, c in itertools.product(*choices[:3]):
        d = tuple(-sum(v) for v in zip(a, b, c))
        if d in choices[3]:
            selected = [f[k] for f, k in zip(choices, (a, b, c, d))]
            optimum = min(optimum, (sum(v[0] for v in selected),
                                    tuple(v[1] for v in selected)))
    y = array(optimum[1], q)
    assert sum((u ^ v).bit_count() for u, v in zip(x, y)) == n*optimum[0]
    return y
