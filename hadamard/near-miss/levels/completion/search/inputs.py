"""Read the stored GS inputs and normalize both matchings."""
import csv
import gzip
from pathlib import Path
import sys

import numpy as np


STUDY = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(STUDY))
from four import array, words
from generate import encode


def records():
    """Yield (record number, source words, X), in record order."""
    by_id = {}
    with gzip.open(STUDY / 'results/runs.csv.gz', 'rt') as source:
        for row in csv.DictReader(source):
            n = int(row['n'])
            if n in (24, 32) and row['group'] == 'four':
                by_id[int(row['id'])] = row['x']

    for q in (6, 8):
        for index, source_words in enumerate(words(q)):
            record = q * 100000 + index
            packed = array(source_words, q)
            assert by_id.pop(record) == encode(packed)
            x = 1 - 2 * ((np.array(packed, dtype=np.int64)[:, None]
                          >> np.arange(4 * q)) & 1)
            yield record, source_words, x
    assert not by_id


def split(x):
    """Check the Gram defects and return (V, U) in source pair order."""
    q = len(x) // 4
    half_block = q // 2
    indices = np.arange(len(x))
    partner = (indices // q) * q + (indices + half_block) % q
    # Check exactly the half-period matching on each axis, including its signs.
    row_gram, col_gram = x @ x.T, x.T @ x
    row_sign = row_gram[indices, partner] // 4
    col_sign = col_gram[indices, partner] // 4
    for gram, sign in ((row_gram, row_sign), (col_gram, col_sign)):
        assert np.all(np.abs(sign) == 1)
        target = len(x) * (indices[:, None] == indices[None, :])
        target[indices, partner] = 4 * sign
        assert np.array_equal(gram, target)
    first = indices[indices < partner]
    second = partner[first]
    f = x[np.ix_(first, first)]
    rs, cs = row_sign[first, None], col_sign[first]
    g = x[np.ix_(first, second)] * cs
    assert np.array_equal(x[np.ix_(second, first)] * rs, g)
    assert np.array_equal(x[np.ix_(second, second)] * rs * cs, f)
    v, u = (f + g) // 2, (f - g) // 2
    eye = np.eye(len(u), dtype=np.int64)
    assert np.array_equal(v @ v.T, (q + 1) * eye)
    assert np.array_equal(u @ u.T, (q - 1) * eye)
    return v, u


def signs(mask, size):
    return 1 - 2 * ((mask >> np.arange(size)) & 1)


def pack(bits):
    return sum(1 << i for i in np.flatnonzero(bits).tolist())


def verify_completion(v, u, s, c, d):
    """Verify the retained rows and the displayed additions as sign rows."""
    assert np.all(np.abs(c) + np.abs(d) == 1)
    assert np.array_equal(c @ v.T, -(d @ u.T) * s)
    su = s[:, None] * u
    h = np.vstack((np.hstack((v + su, v - su)),
                   np.hstack((c + d, c - d))))
    assert np.all(np.abs(h) == 1)
    assert np.array_equal(h @ h.T, 2 * len(u) * np.eye(len(h), dtype=np.int64))
