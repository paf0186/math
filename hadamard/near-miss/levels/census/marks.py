#!/usr/bin/env python3
"""Build the three Lean certificates from had20.txt and mark_generators."""
from itertools import combinations
from pathlib import Path
import sys


def generators(rows, lines):
    result = []
    for line in lines:
        if line.startswith('base'):
            result.append([])
            continue
        v = list(map(int, line.split()))
        r = [x//2 for x in v[:20]]
        c = [x//2 - 20 for x in v[20:]]
        a = [x%2 for x in v[:20]]
        b = [x%2 for x in v[20:]]
        h = rows[len(result)-1]
        assert all(((h[i] >> j) ^ (h[r[i]] >> c[j]) ^ a[i] ^ b[j]) % 2 == 0
                   for i in range(20) for j in range(20))
        if r != list(range(20)) or c != list(range(20)):
            result[-1].append((r, c, a, b))
    return result


def forest(h, gens):
    depth = {}
    for quad in combinations(range(20), 4):
        a, b, c, d = quad
        x = h[a] ^ h[b] ^ h[c] ^ h[d]
        if x.bit_count() == 16:
            x ^= (1 << 20) - 1
        if x.bit_count() == 4:
            for j in range(20):
                if (x >> j) & 1:
                    depth[quad, j] = None

    roots, edges = [], []
    for start in depth:
        if depth[start] is not None:
            continue
        roots.append(start)
        depth[start] = 0
        queue = [start]
        for u in queue:
            for i, (r, c, _, _) in enumerate(gens):
                v = tuple(sorted(r[x] for x in u[0])), c[u[1]]
                if depth[v] is None:
                    depth[v] = depth[u]+1
                    edges.append((u, i, v))
                    queue.append(v)
    return roots, depth, edges


def mark(s):
    return (s[1] << 20) + sum(1 << i for i in s[0])


def pack(p, bits):
    return sum(x << (bits*i) for i, x in enumerate(p))


def generator(g):
    r, c, a, b = g
    ri = [r.index(i) for i in range(20)]
    ci = [c.index(i) for i in range(20)]
    values = [pack(p, 5) for p in (r, ri, c, ci)] + [pack(a, 1), pack(b, 1)]
    return 'Gen.mk ' + ' '.join(map(str, values))


def ar(xs, n=6):
    lines = [','.join(map(str, xs[i:i+n])) for i in range(0, len(xs), n)]
    return '#[' + ',\n    '.join(lines) + ']'


def module(k, h, gens):
    roots, depth, edges = forest(h, gens)
    states = sorted(depth, key=lambda s: (mark(s) % (1 << 20), s[1]))
    index = {s: i for i, s in enumerate(states)}
    codes = {u: mark(u) + (i << 25) for i, u in enumerate(roots)}
    for u, i, v in edges:
        codes[v] = mark(v) + (index[u] << 25) + (i << 36) + (depth[v] << 40)
    assert len(codes) == len(states) == 1140
    return f'''module

public import Levels.HallCensus.Marks

/- A forest of signed automorphisms for the marked row sets. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 64000000

def base{k} : Array Nat := {ar(h,10)}
def generators{k} : Array Gen := {ar([generator(g) for g in gens],1)}
def forest{k} : Array Nat := {ar([codes[x] for x in states])}
def roots{k} : Array Nat := {ar([mark(x) for x in roots])}

theorem auto{k} : generators{k}.toList.all (Gen.valid base{k}) = true := by decide +kernel
theorem edges{k} : verified generators{k} roots{k} forest{k} = true := by decide +kernel
theorem cover{k} : marks base{k} = forest{k}.toList.map vertex := by decide +kernel
theorem size{k} : (marks base{k}).length = 1140 := by rw [cover{k}]; rfl

end NearMiss.Levels.HallCensus.Marked
'''


if __name__ == '__main__':
    bases, autos, out = map(Path, sys.argv[1:])
    rows = [[int(x, 16) for x in line.split()] for line in bases.read_text().splitlines()]
    gs = generators(rows, autos.read_text().splitlines())
    for k in range(3):
        (out / f'Base{k}.lean').write_text(module(k, rows[k], gs[k]))
