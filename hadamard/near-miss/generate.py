"""Make the independent starting matrices and controls in fixed order."""
import csv
import random
from pathlib import Path
import sys

COUNTS = [1, 1, 1, 5, 3, 60, 487, 128]
N_RANDOM = 256
N_NOISE = 64


def encode(rows):
    return ''.join(f'{r:0{len(rows)//4}x}' for r in rows)


def tensor(a, b):
    out = []
    for u in a:
        for v in b:
            word = 0
            for j in range(len(a)):
                w = v ^ (((1 << len(b))-1) if u >> j & 1 else 0)
                word |= w << (j*len(b))
            out.append(word)
    return out


def packed(a):
    return [sum((x < 0) << j for j, x in enumerate(row)) for row in a]


def skew(n):
    if n == 1:
        return [[1]]
    k = skew(n//2)
    return [r+r for r in k] + [[-x for x in r] + list(r) for r in zip(*k)]


def obstruction(q):
    k = skew(q)
    def block(i, j, fixed):
        a, u = divmod(i, q)
        b, v = divmod(j, q)
        if a != b:
            return (0, k[u][v] if not a else k[v][u])
        if u != v:
            return k[u][v], 0
        s = 1-2*a
        return (s, 0) if fixed else (0, s)

    def matrix(fixed):
        def entry(i, j):
            a, u = divmod(i, 2*q)
            b, v = divmod(j, 2*q)
            c, d = block(u, v, fixed)
            return d+c if a == b else d-c
        return packed([[entry(i, j) for j in range(4*q)] for i in range(4*q)])
    return matrix(False), matrix(True)


def library(n):
    # McKay gives 0 for minus. Negating every entry leaves a representative.
    rows = [list(map(lambda w: int(w, 16), line.split()))
            for line in Path(f'data/had{n}.txt').read_text().splitlines()]
    assert len(rows) == COUNTS[n//4-1]
    for h in rows:
        assert len(h) == n and all(0 <= r < 2**n for r in h)
        assert all((u ^ v).bit_count() == n//2
                   for i, u in enumerate(h) for v in h[:i])
    return rows


def generate(write):
    serial = 0
    for n in range(4, 33, 4):
        rng = random.Random(261211583 + n)
        reps = library(n)

        def emit(group, i, x, target=(), cls=-1):
            nonlocal serial
            serial += 1
            write([serial, n, group, i, cls, encode(x), encode(target) or '.'])

        for i in range(N_RANDOM):
            emit('start', i, [rng.getrandbits(n) for _ in range(n)])

        for rate in (5, 10, 14):
            for i in range(N_NOISE):
                c = rng.randrange(len(reps))
                h = reps[c]
                noise = [sum((rng.randrange(100) < rate) << j for j in range(n))
                         for _ in range(n)]
                emit(f'iid{rate}', i, [a ^ b for a, b in zip(h, noise)], h, c)

        for i in range(max(len(reps), 64)):
            c = i % len(reps)
            h = reps[c]
            def rectangle(group, rows, mask):
                emit(group, i, [a ^ (mask if j in rows else 0)
                                for j, a in enumerate(h)], h, c)

            a, b, d = rng.sample(range(n), 3)
            cols = rng.sample(range(n), n)
            def subset(k):
                return sum(1 << j for j in cols[:k])
            rectangle('one', [a], subset(1))
            rectangle('two', [a], subset(2))
            rectangle('strip', [a], subset(n//4))
            rectangle('pair', [a, b], subset(n//2))
            # Select one of the four sign patterns relative to row a.
            mask = ((1 << n)-1) ^ ((h[a] ^ h[b]) | (h[a] ^ h[d]))
            assert mask.bit_count() == n//4
            rectangle('triple', [a, b, d], mask)
            rectangle('square', rng.sample(range(n), n//4), subset(n//4))
            noisy = h.copy()
            for p in rng.sample(range(n*n), n//2):
                noisy[p//n] ^= 1 << (p % n)
            emit('spread', i, noisy, h, c)

        if n in (8, 16, 32):
            a = [84, 44, 30, 230, 133, 73, 111, 51]
            y = [84, 44, 31, 2, 133, 73, 103, 49]
            factor = packed(skew(n//8))
            emit('mark', 0, tensor(a, factor), tensor(y, factor))
            emit('family', 0, *obstruction(n//4))
        if n == 8:
            emit('farrell', 0, [0,171,207,100,244,90,60,150],
                 [0,170,204,102,240,90,60,150])
        if n == 12:
            emit('matching12', 0,
                 [int(w, 16) for w in '000 03f 1c7 2d9 36a 4ec 1b0 473 55c 58b 696 725'.split()])
        if n == 20:
            emit('stuck', 0, tensor([1 << i for i in range(5)],
                                    [1 << i for i in range(4)]))


if __name__ == '__main__':
    out = csv.writer(sys.stdout, lineterminator='\n')
    out.writerow(['id', 'n', 'group', 'trial', 'class', 'x', 'target'])
    generate(out.writerow)
