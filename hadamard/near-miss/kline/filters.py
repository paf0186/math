"""Moment projections in Kline 2612.07930, Part V, Section 1.1."""

from decimal import Decimal as D, localcontext
from functools import lru_cache
from typing import NamedTuple

import numpy as np


class Pair(NamedTuple):
    spectral: np.ndarray  # z times a polynomial in z^2
    entry: np.ndarray     # coefficient [i, j] of Z^i X^j
    s: float
    v_next: float


def constrained(gram, mean, linear):
    """Minimize c^T G c with c^T mean = 1 and c^T linear = 0.

    Solve for c and the two multipliers together. The first multiplier
    equals the minimum second moment, by taking the dot product with c.
    """
    size = len(mean)
    rows = [g + [-b, -l, D(0)] for g, b, l in zip(gram, mean, linear)]
    rows += [mean + [D(0), D(0), D(1)], linear + [D(0)] * 3]
    for k in range(size + 2):
        pivot = max(range(k, size + 2), key=lambda i: abs(rows[i][k]))
        rows[k], rows[pivot] = rows[pivot], rows[k]
        row = rows[k]
        for i in range(k + 1, size + 2):
            factor = rows[i][k] / row[k]
            for j in range(k + 1, size + 3):
                rows[i][j] -= factor * row[j]
    x = [D(0)] * (size + 2)
    for i in reversed(range(size + 2)):
        row = rows[i]
        x[i] = (row[-1] - sum(a*b for a, b in zip(row[i+1:], x[i+1:]))) / row[i]
    return x[:size], x[size] - 1


def spectral(v):
    m = [D(1)]
    for k in range(1, 27):
        m.append(m[-1] + v * sum(m[d-2]*m[k-d] for d in range(2, k+1, 2)))
    odd = range(1, 14, 2)
    gram = [[m[i+j] for j in odd] for i in odd]
    c, s = constrained(gram, [m[i] for i in odd], [m[i+1]-m[i] for i in odd])
    return np.array(c, dtype=float), s


def entry(s, theta, gamma):
    # Gaussian raw moments by integration by parts, and gauged report moments.
    z = [D(1), D(1)]
    for k in range(2, 19):
        z.append(z[-1] + (k-1)*s*z[-2])
    w = []
    for k in range(19):
        a = k + k % 2
        w.append(theta**a * (1 - gamma + gamma/(a+1)))
    powers = [(i, d-i) for d in range(1, 10, 2) for i in range(d+1)]
    gram = [[z[i+k]*w[j+l] for k, l in powers] for i, j in powers]
    mean = [z[i]*w[j] for i, j in powers]
    linear = [(z[i+1] - z[i])*w[j] for i, j in powers]
    c, v_next = constrained(gram, mean, linear)
    a = np.zeros((10, 10))
    for ij, coefficient in zip(powers, c):
        a[ij] = float(coefficient)
    return a, v_next


GAMMA = 0.001


@lru_cache(maxsize=None)
def path(theta):
    """Use the actual formal variances throughout, without rounding up."""
    with localcontext() as ctx:
        ctx.prec = 70
        theta, gamma = D(str(theta)), D(str(GAMMA))
        q = theta**2 * (1 - 2*gamma/3)
        v = (1-q)/q
        pairs = []
        for _ in range(8):
            a, s = spectral(v)
            b, v = entry(s, theta, gamma)
            pairs.append(Pair(a, b, float(s), float(v)))
            if v <= D("0.001"):
                break
        return float(q), pairs
