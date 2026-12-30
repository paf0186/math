"""Checks independent of the coefficient fit and the Monte Carlo estimates."""

import csv
import io
import math
from collections import defaultdict
import unittest

import numpy as np

from controls import TARGETS
from decode import batch, decode, gram_error, maximize, pack, unpack
from filters import GAMMA, path
from score import THETAS, fallback, spectral


def word_expansion(a, v):
    """Evaluate odd powers on words as in 2612.07930, Part V, Section 3.2."""
    power = {"": 1.0}
    total = defaultdict(float)
    for k in range(2*len(a) - 1):
        letter = "-" if k % 2 else "+"
        updated = defaultdict(float, power)
        for word, value in power.items():
            term = math.sqrt(v)*value
            updated[letter + word] += term
            if word and word[0] != letter:
                updated[word[1:]] += term
        power = updated
        if not k % 2:
            for word, value in power.items():
                total[word] += a[k//2]*value
    return total


def entry_moments(b, s, theta):
    """Quadrature exact for the required polynomial degrees in real arithmetic."""
    g, normal = np.polynomial.hermite_e.hermegauss(10)
    u, uniform = np.polynomial.legendre.leggauss(10)
    z = 1 + np.sqrt(s)*g[:, None]
    w = np.append((1+u)/2, 1.)*theta
    mass = np.append(uniform*GAMMA/2, 1-GAMMA)
    mass = np.concatenate((mass*(1+w)/2, mass*(1-w)/2))
    w = np.concatenate((w, -w))
    prob = np.outer(normal/math.sqrt(2*math.pi), mass)
    value = np.polynomial.polynomial.polyval2d(*np.broadcast_arrays(z, w), b)
    return [np.sum(prob*t) for t in (value, value*(z-1), (value-1)**2)]


class Filters(unittest.TestCase):
    def test_published_bounds(self):
        # 2612.07930, Part V, Section 1.1 gives upper bounds in millionths.
        q, pairs = path(.799)
        self.assertEqual(q, 956963099/1500000000)
        self.assertEqual(len(pairs), 4)
        for pair, s, v in zip(pairs, [980930, 502960, 220340, 43858],
                              [366545, 189479, 42466, 304]):
            self.assertLessEqual(pair.s*1e6, s)
            self.assertLessEqual(pair.v_next*1e6, v)

    def test_all_moments(self):
        for theta in THETAS:
            q, pairs = path(theta)
            v = (1-q)/q
            for pair in pairs:
                words = word_expansion(pair.spectral, v)
                self.assertAlmostEqual(words.pop(""), 1., places=10)
                self.assertAlmostEqual(words["+"], 0., places=10)
                self.assertAlmostEqual(sum(t*t for t in words.values()), pair.s, places=10)
                moments = entry_moments(pair.entry, pair.s, theta)
                np.testing.assert_allclose(moments, [1., 0., pair.v_next], rtol=0, atol=1e-10)
                v = pair.v_next

    def test_singular_scale_and_fallback(self):
        y = np.arange(16).reshape(4, 4)/10
        cubic = 2*y - y @ y.T @ y / len(y)
        np.testing.assert_allclose(spectral(y, [2, -1], 100), cubic, atol=1e-12)
        q = .75
        a = np.sqrt(3*(1-(1-q)/q))
        d = y/q + np.random.default_rng(42).uniform(-a, a, y.shape)
        g = d.T @ d / len(d)
        p = sum(c*d @ np.linalg.matrix_power(g, k)
                for k, c in enumerate([11259, -11382, 4503, -785, 49]))
        expected = .72*d + .28*p/1351
        np.testing.assert_allclose(fallback(y, q, np.random.default_rng(42)),
                                   expected, atol=1e-10)


class Optimization(unittest.TestCase):
    def test_objectives_and_feasibility(self):
        # All ones saturates the operator bound. A weighted sign
        # Hadamard attains the entrywise bound, as does the identity.
        h = unpack(4, "0a6c")
        self.assertEqual(gram_error(h), 0)
        for c, optimum in [(np.ones((4, 4)), 8.), (np.eye(4), 4.),
                           (h*np.arange(1, 17).reshape(4, 4), 136.)]:
            a, gap, _ = maximize(c)
            self.assertLessEqual(np.abs(a).max(), 1+1e-12)
            self.assertLessEqual(np.linalg.norm(a, 2), 2+1e-12)
            self.assertLessEqual(abs(optimum - np.sum(a*c)), gap + 1e-10)
            self.assertLessEqual(gap, .0002)


class Interface(unittest.TestCase):
    def test_encoding_and_input_checks(self):
        a = unpack(4, "1248")
        np.testing.assert_array_equal(a, 1-2*np.eye(4))
        self.assertEqual(pack(a), "1248")
        for invalid in ["124", "12489", "124z"]:
            with self.assertRaises(ValueError):
                unpack(4, invalid)
        for invalid in [[], [[1, 1]], [[0]], np.ones((33, 33))]:
            with self.assertRaises(ValueError):
                decode(invalid)

    def test_targets_and_batch(self):
        with TARGETS.open() as source:
            targets = list(csv.DictReader(source))
        for row in targets:
            n = int(row["n"])
            h = unpack(n, row["x"])
            np.testing.assert_array_equal(h @ h.T, n*np.eye(n))
            np.testing.assert_array_equal(decode(h), h)
            self.assertEqual(pack(h), row["x"])
        h = unpack(16, targets[0]["x"])
        x = h.copy()
        x[0, 0] *= -1
        self.assertEqual(gram_error(x), 8*15)

        def process(lines):
            result = io.StringIO()
            batch(io.StringIO("id,n,x\n" + "".join(lines)), result, 41)
            return {r["id"]: r for r in csv.DictReader(io.StringIO(result.getvalue()))}

        lines = [f"1,16,{pack(x)}\n", f"-2,8,{'0'*16}\n"]
        rows = process(lines)
        self.assertEqual(rows, process(reversed(lines)))
        self.assertEqual(rows["1"]["y"], pack(h))
        for key, matrix in [("1", x), ("-2", np.ones((8, 8)))]:
            row = rows[key]
            y = unpack(len(matrix), row["y"])
            err = int(np.sum((y @ y.T - len(y)*np.eye(len(y)))**2))
            self.assertEqual(int(row["distance"]), np.count_nonzero(matrix != y))
            self.assertEqual(int(row["hadamard"]), int(err == 0))
            self.assertEqual(int(row["error_before"]), gram_error(matrix))
            self.assertEqual(int(row["error_after"]), err)
            self.assertLessEqual(err, gram_error(matrix))


if __name__ == "__main__":
    unittest.main()
