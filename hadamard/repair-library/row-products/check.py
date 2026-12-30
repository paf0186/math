#!/usr/bin/env python3
"""Exact support counts and finite tests of the leave-one-column-out decoder."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random


def read_matrices(path):
    for line in path.read_text().splitlines():
        rows = tuple(int(word, 16) for word in line.split())
        if rows:
            yield rows


def check_hadamard(rows):
    n = len(rows)
    assert n >= 4 and n % 4 == 0
    assert all(0 <= word < 2**n for word in rows)
    assert all((left ^ right).bit_count() == n // 2
               for left, right in combinations(rows, 2))


def supports(rows):
    n = len(rows)
    return Counter(
        sum((first ^ second ^ third ^ fourth).bit_count() != n // 2
            for fourth in rows)
        for first, second, third in combinations(rows, 3)
    )


def transpose(rows):
    return tuple(sum(((word >> j) & 1) << i for i, word in enumerate(rows))
                 for j in range(len(rows)))


def switches(rows):
    """Negate one relative sign field of each closed row quadruple."""
    n = len(rows)
    for group in combinations(range(n), 4):
        a, b, c, d = (rows[i] for i in group)
        if (a ^ b ^ c ^ d) not in (0, (1 << n) - 1):
            continue
        equal_ab = ~ (a ^ b)
        equal_ac = ~ (a ^ c)
        fields = (equal_ab & equal_ac, equal_ab & ~equal_ac,
                  ~equal_ab & equal_ac, ~equal_ab & ~equal_ac)
        for field in fields:
            field &= (1 << n) - 1
            assert field.bit_count() == n // 4
            yield tuple(word ^ field if i in group else word
                        for i, word in enumerate(rows))


def observe(rows, p, rho, rng):
    observed = []
    positive = []
    error = (1 - rho) / 2
    for word in rows:
        mask = signs = 0
        for j in range(len(rows)):
            if rng.randrange(p.denominator) < p.numerator:
                mask |= 1 << j
                flip = rng.randrange(error.denominator) < error.numerator
                signs |= (((word >> j) & 1) ^ flip) << j
        observed.append(mask)
        positive.append(signs)
    return observed, positive


def decode(observed, positive, p, rho, sparsity, blocks):
    n = len(observed)
    threshold = n * (p * rho)**4 / (8 * sparsity)
    left_out = [[] for _ in range(n)]

    for i, a, b, k in combinations(range(n), 4):
        mask = observed[i] & observed[a] & observed[b] & observed[k]
        negative = (positive[i] ^ positive[a] ^ positive[b] ^ positive[k]) & mask
        total = mask.bit_count() - 2 * negative.bit_count()
        for j, entries in enumerate(left_out):
            omitted = ((mask >> j) & 1) - 2 * ((negative >> j) & 1)
            estimate = total - omitted
            if abs(estimate) >= threshold:
                entries.append(((i, a, b, k), estimate))

    result = [0] * n
    for j, entries in enumerate(left_out):
        # All statistics and group choices above use columns other than j.
        groups = [dict() for _ in range(n)]
        for quad, estimate in entries:
            for i in quad:
                others = [a for a in quad if a != i]
                for a, b in combinations(others, 2):
                    k = next(k for k in others if k != a and k != b)
                    groups[i].setdefault((a, b), []).append((k, estimate))

        signs = [((word >> j) & 1) * 2 - 1 if (mask >> j) & 1 else 0
                 for mask, word in zip(observed, positive)]
        for i, pairs in enumerate(groups):
            unused = set(range(n)) - {i}
            votes = []
            for a, b in combinations(sorted(unused), 2):
                terms = pairs.get((a, b), ())
                group = {a, b, *(k for k, _ in terms)}
                if group <= unused:
                    unused.difference_update(group)
                    votes.append(signs[a] * signs[b] *
                                 sum(weight * signs[k] for k, weight in terms))
            width = len(votes) // blocks
            if width == 0:
                raise ValueError("Too few groups for the requested number of blocks")
            sums = sorted(sum(votes[start:start + width])
                          for start in range(0, blocks * width, width))
            if sums[blocks // 2] >= 0:
                result[i] |= 1 << j
    return tuple(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--p", type=Fraction, default=Fraction(1))
    parser.add_argument("--rho", type=Fraction, default=Fraction(1))
    parser.add_argument("--seed", type=int, default=7)
    parser.add_argument("--trials", type=int, default=1)
    parser.add_argument("--blocks", type=int, default=1)
    args = parser.parse_args()
    if not (0 < args.p <= 1 and 0 < args.rho <= 1 and
            args.trials >= 1 and args.blocks > 0 and args.blocks % 2):
        parser.error("Need probabilities in (0, 1], positive trials and positive odd blocks")

    rng = Random(args.seed)
    for index, rows in enumerate(read_matrices(args.data), 1):
        check_hadamard(rows)
        histogram = supports(rows)
        switched = set(switches(rows))
        for other in switched:
            check_hadamard(other)
        switch_maxima = Counter(max(supports(other)) for other in switched)
        errors = []
        for _ in range(args.trials):
            z = observe(rows, args.p, args.rho, rng)
            answer = decode(*z, args.p, args.rho, max(histogram), args.blocks)
            errors.append(sum((x ^ y).bit_count() for x, y in zip(rows, answer)))
        print(f"matrix {index}, row support {dict(sorted(histogram.items()))}, "
              f"column support {dict(sorted(supports(transpose(rows)).items()))}, "
              f"one-switch maxima {dict(sorted(switch_maxima.items()))}, "
              f"cell errors {dict(sorted(Counter(errors).items()))}")


if __name__ == "__main__":
    main()
