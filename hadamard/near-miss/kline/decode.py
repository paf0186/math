"""Decode a sign matrix or a CSV batch using Kline 2612.07930, Part V."""

import argparse
import csv
import sys
from typing import NamedTuple

import numpy as np

from score import scores


def gram_error(x):
    a = np.asarray(x, dtype=np.int64)
    g = a @ a.T
    np.fill_diagonal(g, 0)  # For signs the diagonal is exactly n.
    return int(np.sum(g*g))


class Solution(NamedTuple):
    matrix: np.ndarray
    gap: float
    iterations: int


def maximize(c, limit=2048):
    """ADMM for the box and operator ball, with primal and dual bounds."""
    root = np.sqrt(len(c))
    penalty = max(.01, np.sqrt(np.mean(c*c)))
    scaled = c/penalty
    z = np.zeros_like(scaled)
    u = z.copy()
    best, lower, upper = z, 0., np.inf
    for step in range(1, limit+1):
        x = np.clip(z - u + scaled, -1, 1)
        a = 1.6*x - .6*z + u
        left, s, right = np.linalg.svd(a, full_matrices=False)
        z = (left*np.minimum(s, root)) @ right
        u = a - z
        if step % 8 and step != limit:
            continue
        # C = (C - penalty*u) + penalty*u. Bound each part by its
        # support function. The singular values of u are (s-root)_+.
        bound = np.abs(c - penalty*u).sum() + penalty*root*np.maximum(s-root, 0).sum()
        upper = min(upper, bound)
        feasible = z / max(1., np.abs(z).max())
        value = np.sum(c*feasible)
        if value > lower:
            best, lower = feasible, value
        signs = np.where(z >= 0, 1, -1)
        value = np.sum(c*signs)
        if value > lower and gram_error(signs) == 0:
            best, lower = signs, value
        if upper - lower <= .0002:
            break
    return Solution(best, float(max(0., upper-lower)), step)


def decode(x, seed=0, *, diagnostics=None):
    """Return a sign matrix, using no target, flip mask or rate."""
    x = np.asarray(x)
    if (x.ndim != 2 or not 1 <= len(x) <= 32 or x.shape[1] != len(x)
            or not np.all((x == 1) | (x == -1))):
        raise ValueError("expected a square sign matrix of order 1 through 32")
    x = x.astype(np.int64)
    if gram_error(x) == 0:
        return x
    candidates, valid = scores(x, np.random.default_rng(seed))
    best = x
    key = (gram_error(x), 0)
    for c in candidates:
        result = maximize(c)
        if diagnostics is not None:
            diagnostics.append(result)
        a = result.matrix
        y = np.where(a >= 0, 1, -1)
        error = gram_error(y)
        # Prefer exact candidates by validation. If none exist, include
        # the unchanged input and report the smallest Gram error.
        trial = (error, np.count_nonzero(y != (valid if error == 0 else x)))
        if trial < key:
            best, key = y, trial
    return best


def unpack(n, encoded):
    if (not 4 <= n <= 32 or n % 4 or len(encoded) != n*n//4
            or any(d not in "0123456789abcdef" for d in encoded)):
        raise ValueError("invalid order or packed sign matrix")
    width = n//4
    words = [int(encoded[i:i+width], 16) for i in range(0, len(encoded), width)]
    return 1 - 2*((np.array(words)[:, None] >> np.arange(n)) & 1)


def pack(x):
    words = (x < 0).astype(np.int64) @ (1 << np.arange(len(x)))
    return "".join(f"{word:0{len(x)//4}x}" for word in words)


def batch(source, destination, seed):
    writer = csv.writer(destination, lineterminator="\n")
    writer.writerow(["id", "y", "hadamard", "distance", "error_before", "error_after"])
    for row in csv.DictReader(source):
        i = int(row["id"])
        x = unpack(int(row["n"]), row["x"])
        y = decode(x, [seed, 2*abs(i) + (i < 0)])
        e = gram_error(y)
        writer.writerow([i, pack(y), int(e == 0), np.count_nonzero(x != y), gram_error(x), e])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"))
    parser.add_argument("-o", "--output", type=argparse.FileType("w"), default=sys.stdout)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    batch(args.input, args.output, args.seed)
