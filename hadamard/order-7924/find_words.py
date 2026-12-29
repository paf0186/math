#!/usr/bin/env python3
"""Small meet-in-the-middle search for Section 5 of H7924.tex.

Run python find_words.py. No packages are needed. The representatives
returned can differ by reversing the indices, multiplying the indices by
a unit, or choosing a different word with the same correlations.
"""
from collections import Counter, defaultdict
from itertools import product

classes = [0]*71
for i in range(70):
    classes[pow(7, i, 71)] = i % 10 + 1
subs = [dict(zip("XYyZz", vals)) for vals in ((1, 2, -2, 0, 0), (3, -1, 1, 7, -7))]
# Four of the five inequivalent nonzero shifts suffice for the search.
shifts = [pow(7, i, 71) for i in range(5)]


def corr(word, f, t):
    v = [f[word[k]] for k in classes]
    return sum(x*v[(i+t) % 71] for i, x in enumerate(v))


def permutations(counts, prefix):
    if len(prefix) == 11:
        yield prefix
    else:
        for c in counts:
            if counts[c]:
                counts[c] -= 1
                yield from permutations(counts, prefix+c)
                counts[c] += 1


def pool(first, nZ, y, z):
    nY = 10-nZ
    counts = Counter(Y=(nY+y)//2, y=(nY-y)//2, Z=(nZ+z)//2, z=(nZ-z)//2)
    result = {}
    for w in permutations(counts, first):
        if w[1:6] > w[6:]:  # reversal x -> -x swaps the two coset halves
            continue
        v = tuple(corr(w, f, t) for f in subs for t in shifts[:4])
        result[v] = w
    return result


def main():
    P, Q, R, S = (pool(*row) for row in [
        ("X", 0, 0, 0), ("Y", 2, 0, 0), ("X", 0, -2, 0), ("Y", 3, 1, 1)])
    print("Distinct correlation vectors", len(P), len(Q), len(R), len(S))
    lookup = defaultdict(list)
    for x, y in product(P, Q):
        lookup[tuple(a+b for a, b in zip(x, y))].append((x, y))
    from hadamard7924 import WORDS
    target = tuple(tuple(corr(w, f, t) for f in subs for t in shifts[:4]) for w in WORDS)
    matches = 0
    found = False
    example = None
    for x, y in product(R, S):
        for u, v in lookup.get(tuple(-a-b for a, b in zip(x, y)), ()):
            words = (P[u], Q[v], R[x], S[y])
            matches += 1
            if not example:
                example = words
            if (u, v, x, y) == target:
                found = True
    if not found:
        raise ValueError("Printed correlation quadruple missing")
    print("Matching quadruples of distinct profile choices", matches)
    print("Printed profile found. First example from search", *example)
    for words in (WORDS, example):
        for f, target_weight in zip(subs, (990, 1980)):
            got = [sum(corr(w, f, t) for w in words) for t in range(71)]
            if got != [target_weight] + [0]*70:
                raise ValueError("Failure of full verification")
    print("All 142 correlations verified for both examples.")


if __name__ == "__main__":
    main()
