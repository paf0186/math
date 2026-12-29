"""Reproduce the open-order screen and verify each surviving cyclic pair."""

import argparse
from math import comb, isqrt
from pathlib import Path
import subprocess

import numpy as np

from gap_ten import cyclic_tournaments, pair_bits
from small import eye, prime_power


def candidates(m):
    for q in range(3, 20, 2):
        for k in range(2, 2*q, 2):
            p = m-k
            if p % 4 != 1 or (p+1) % (2*q) or not prime_power(p):
                continue
            if any(isqrt(k-i*i)**2 == k-i*i for i in range(isqrt(k)+1)):
                yield q, k


def cyclic_pair(line, q, k):
    a, b = line.split()
    assert len(a) == len(b) == q

    def circulant(word):
        v = [{'+' : 1, '-' : -1, '.' : 0}[x] for x in word]
        return np.array([np.roll(v, i) for i in range(q)])

    A, B = map(circulant, (a, b))
    assert np.array_equal(A@B.T, B@A.T)
    assert np.array_equal(A@A.T+B@B.T, k*eye(q))


def search(program, q, k):
    args = [program.resolve(), str(q), str(k)]
    lines = subprocess.check_output(args, text=True).splitlines()
    x, y, e, masks, tests, hits, supports = map(int, lines[0].split())
    assert (x, y) == (q, k) and len(lines) == supports+1
    assert len(set(line.replace('-', '+') for line in lines[1:])) == supports
    for line in lines[1:]:
        cyclic_pair(line, q, k)
    print(q, k, comb(2*q, k)*2**k, e, masks, tests, hits, supports)
    for line in lines[1:]:
        print(' ', line)
    return tests, hits


def paley_row(p):
    # F_2197 = F_13[t]/(t^3-2), with coefficients stored as base-13 digits.
    if p == 2197:
        assert 2 not in {x**3 % 13 for x in range(13)}

        def pack(a, b, c):
            return a % 13+13*(b % 13)+169*(c % 13)

        def unpack(x):
            return x % 13, x//13 % 13, x//169

        def add(x, y):
            a, b, c = unpack(x)
            d, e, f = unpack(y)
            return pack(a+d, b+e, c+f)

        def mul(x, y):
            a, b, c = unpack(x)
            d, e, f = unpack(y)
            return pack(a*d+2*(b*f+c*e), a*e+b*d+2*c*f, a*f+b*e+c*d)
    else:
        assert all(p % v for v in range(2, isqrt(p)+1))

        def add(x, y):
            return (x+y) % p

        def mul(x, y):
            return x*y % p

    residues = {mul(i, i) for i in range(1, p)}
    assert len(residues) == (p-1)//2
    D = next(i for i in range(2, p) if i not in residues)
    for g in range(1, p):
        x, y = 1, 0
        f = [0]
        for j in range(1, p+2):
            x, y = add(mul(g, x), mul(D, y)), add(x, mul(g, y))
            if y == 0:
                break
            f.append(1 if y in residues else -1)
        if len(f) == p+1 and x not in residues:
            # C_ij = (-1)^i f(j-i), with f antiperiodic.
            f = np.array(f, dtype=np.int64)
            assert np.array_equal(f[1:], f[:0:-1]*(-1)**np.arange(p))
            assert np.array_equal(np.correlate(np.r_[f, -f], f, 'valid'),
                                  np.r_[p, np.zeros(p, dtype=int), -p])
            return g, D
    raise ValueError(p)


def tournaments(u):
    passed = []
    for rows in cyclic_tournaments(u):
        if list(pair_bits(rows, 0)):
            passed.append(tuple(i for i in range(u) if rows[0] >> i & 1))
    print('Cyclic exceptional supports', u, 2**(u//2), len(passed), passed)
    return len(passed)


def main(program):
    orders = list(map(int, Path(__file__).with_name('orders.txt').read_text().split()))
    assert len(orders) == len(set(orders)) == 47
    cases = {v: list(candidates(v//4)) for v in orders}
    print('q k raw differences masks signed hits supports')
    counts = {pair: search(program, *pair)
              for pair in sorted({(7, 8)}.union(*cases.values()))}
    survivor = {pair for pair, (_, hits) in counts.items() if hits and pair != (7, 8)}
    assert survivor == {(7, 10), (13, 18)}
    assert tournaments(9) == 4 and tournaments(17) == 0
    print('Order m literal-words (q,k) signed-tests surviving-fields-(p,g,D)')
    for v, pairs in cases.items():
        m = v//4
        assert m*4 == v and m % 2
        assert (m+7) % 28 or not prime_power(m-8)
        equal = [u for u in range(3, m+1, 2)
                 if m % u == 0 and (m//u+1) % 4 == 0]
        for u in equal:
            k = u+1
            assert k == 4 or not prime_power(m-k) or not any(
                isqrt(k-i*i)**2 == k-i*i for i in range(isqrt(k)+1))
        fields = []
        for q, k in pairs:
            if counts[q, k][1]:
                p = m-k
                fields.append((p, *paley_row(p)))
                assert q > k//2 and (k-1) % q and all(q % i for i in range(2, q))
                assert (p+1)//q % 4 == 2
        print(v, m, 0, pairs, sum(counts[x][0] for x in pairs), fields,
              'equal factors', equal)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('program', type=Path)
    main(parser.parse_args().program)
