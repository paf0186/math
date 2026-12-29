"""Physical polynomial scores, splits and line weights (2612.07930, Part V)."""

import numpy as np

from filters import GAMMA, path

THETAS = (0.95, 0.90, 0.799, 0.76, 0.7155)
RHO = 1/64


def split(report, rng):
    swap = rng.random(report.shape) < RHO
    fair = 1 - 2*rng.integers(2, size=report.shape)
    return np.where(swap, fair, report), np.where(swap, report, fair)


def core(report, theta, rng):
    w = np.where(rng.random(report.shape) < GAMMA, rng.random(report.shape), 1.)
    sign = np.where(rng.random(report.shape) < (1-w)/2, -1, 1)
    return theta*w*sign*report


def spectral(y, coefficients, radius):
    root = np.sqrt(len(y))
    u, s, vt = np.linalg.svd(y / root, full_matrices=False)
    s = np.minimum(s, radius)
    values = s * np.polynomial.polynomial.polyval(s*s, coefficients)
    return (u * (root*values)) @ vt


def polynomial(x, q, pairs, radius):
    """One truncation level. The original observation x is never clipped."""
    y = x/q
    for a, b, _, v in pairs:
        z = spectral(y, a, radius)
        z = np.clip(z, -radius, radius)
        y = np.polynomial.polynomial.polyval2d(z, x, b)
    if v <= .001:
        for _ in range(2):
            z = spectral(y, [2*(1+v), -1], radius)
            z = np.clip(z, -radius, radius)
            s = v + 3*v*v + v**3
            y = 0.5*z*(3+3*s - z*z)
            v = 4.5*s*s + 1.5*s**3
    return y


def fallback(x, q, rng):
    a = np.sqrt(3*(1 - (1-q)/q))
    d = x/q + rng.uniform(-a, a, x.shape)
    # Combine the projection and the polynomial in the same SVD.
    p = np.array([11259, -11382, 4503, -785, 49]) * (.28/1351)
    p[0] += .72
    return spectral(d, p, 100.)


def weights(y0, y1, train, valid, theta):
    coeff = (1-theta**2)*(1-RHO)/(RHO*theta)
    observed = theta*train + coeff*valid
    loss = y0*y0 + 1 - 2*y0*observed
    delta = (y1-y0)**2
    # Two validation noise standard deviations for a line of unit RMS.
    e_scale = max(.25, 4*coeff/np.sqrt(len(train)))

    def lines(axis):
        e = loss.mean(axis=axis)
        q_line = np.sqrt(delta.mean(axis=axis))
        return np.clip(2-e/e_scale, 0, 1) * np.clip(2-q_line/.125, 0, 1)

    return np.outer(lines(1), lines(0))


def scores(report, rng):
    train0, valid0 = split(report, rng)
    result = []
    for theta in THETAS:
        train, valid = split(train0, rng)
        q, pairs = path(theta)
        x = core(train, theta, rng)
        y0 = polynomial(x, q, pairs, 4.)
        y1 = polynomial(x, q, pairs, 8.)
        omega = weights(y0, y1, train, valid, theta)
        c = omega*y1 + (1-omega)*fallback(x, q, rng)
        result.append(np.clip(c, -report.size, report.size))
    return result, valid0
