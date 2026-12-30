"""Find one short odd vector for each 800015 mask independently of the table."""
from collections import Counter
from itertools import combinations, product
import json

import numpy as np

from inputs import records, split


def survey(v, u):
    a = len(u) // 2 - 1
    m = len(u)
    assert a == 7 and m == 16
    masks = 2 * np.arange(1 << (m - 1))
    signed = 1 - 2 * ((masks[:, None] >> np.arange(m)) & 1)
    # Each row of U^T S V is in the lattice. Symmetry under w -> -w
    # lets the first nonzero coefficient be chosen among 1, 2 and 3.
    generator = ((u.T[None, :, :] * signed[:, None, :]) @ v).astype(np.int8)
    odd = np.array([7, 1, -5, 3, -3, 5, -1])
    norms = Counter()
    used_support = Counter()
    for k in range(1, 5):
        for support in combinations(range(m), k):
            for coeff in product(range(1, a), repeat=k):
                if coeff[0] > a // 2:
                    continue
                w = odd[(coeff @ generator[:, support, :]) % a]
                norm = (w * w).sum(axis=1)
                good = norm < a*m
                if not np.any(good):
                    continue
                tested = w[good]
                assert np.all(tested % 2 == 1)
                assert np.all((((tested @ v.T) * signed[good]) @ u) % a == 0)
                norms.update(norm[good].tolist())
                used_support[k] += int(good.sum())
                masks, signed, generator = masks[~good], signed[~good], generator[~good]
                if not len(masks):
                    return dict(masks=sum(norms.values()), squared_norms=norms,
                                generator_support=used_support)
    raise AssertionError(f'{len(masks)} masks have no short witness in the search')


if __name__ == '__main__':
    _, _, x = next(row for row in records() if row[0] == 800015)
    print(json.dumps(survey(*split(x)), sort_keys=True, indent=2))
