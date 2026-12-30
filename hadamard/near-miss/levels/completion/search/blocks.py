"""Verify the mixed-equation search and compare recovered factors."""
import argparse
from collections import Counter, deque
import json
from pathlib import Path
import subprocess

import numpy as np

from inputs import pack, records, split, verify_completion
from paths import factors, unit_sets


def relabel(v, u, blocks, transforms, period, defect_sign):
    h = len(u) // 4
    positions = np.array([(shift + direction * j) % period
                          for shift, direction in transforms for j in range(h)])
    indices = np.repeat(blocks, h) * h + positions % h
    v_signs = np.where(positions < h, 1, defect_sign)
    u_signs = np.where(positions < h, v_signs, -v_signs)
    assert sorted(indices.tolist()) == list(range(len(u)))
    return v[:, indices] * v_signs, u[:, indices] * u_signs, indices, v_signs, u_signs


def negative_cycle(ratios):
    """Find an inconsistent cycle, given a matrix of zero or signed edges."""
    m = len(ratios)
    graph = [(j + m, i, int(sign)) for i, row in enumerate(ratios)
             for j, sign in enumerate(row) if sign]
    adjacency = [[] for _ in range(2 * m)]
    for a, b, sign in graph:
        adjacency[a].append((b, sign))
        adjacency[b].append((a, sign))

    def ancestors(x):
        chain = [x]
        while parent[x] != x:
            x = parent[x]
            chain.append(x)
        return chain

    sign = [0] * (2 * m)
    parent = [-1] * (2 * m)
    for start in range(2 * m):
        if sign[start]:
            continue
        sign[start], parent[start] = 1, start
        queue = deque([start])
        while queue:
            x = queue.popleft()
            for y, edge in adjacency[x]:
                if not sign[y]:
                    sign[y], parent[y] = sign[x] * edge, x
                    queue.append(y)
                elif sign[y] != sign[x] * edge:
                    first = ancestors(x)
                    second = ancestors(y)
                    joint = next(z for z in first if z in second)
                    cycle = first[:first.index(joint)] + [joint]
                    cycle += second[:second.index(joint)][::-1]
                    result = []
                    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
                        i, j = sorted((a, b))
                        result.append([i, j - m, int(ratios[i, j - m])])
                    assert np.prod([edge[2] for edge in result]) == -1
                    return result
    raise AssertionError('the support signs factor')


def block_search(binary, v, u, period, defect_sign):
    m = len(u)
    args = [m, period, defect_sign, *v.ravel(), *u.ravel()]
    response = subprocess.run([binary], input=' '.join(map(str, args)),
                              check=True, capture_output=True, text=True)
    summary, *samples = response.stdout.splitlines()
    tested, equal_magnitudes, solutions = map(int, summary.split())
    assert tested == 24 * (2 * period) ** 4
    assert solutions <= equal_magnitudes <= tested
    result = dict(tested=tested, equal_magnitudes=equal_magnitudes,
                  factorizable=solutions)
    for sample in samples:
        kind, *rest = sample.split()
        args = list(map(int, rest))
        blocks = args[:4]
        transforms = list(zip(args[4:12:2], args[5:12:2]))
        v1, u1, indices, vs, us = relabel(v, u, blocks, transforms, period, defect_sign)
        vu, uv = v1 @ u, u1 @ v
        witness = dict(blocks=blocks, maps=transforms)
        assert np.array_equal(np.abs(vu), np.abs(uv))
        if kind == 'F':
            witness['negative_cycle'] = negative_cycle(np.sign(vu * uv))
            result['cycle_witness'] = witness
            continue
        assert kind == 'W'
        s = np.array(args[12:12+m])
        t = np.array(args[12+m:])[indices] * vs * us
        assert np.array_equal(v1.T @ (s[:, None] * u1), (u1 * t) @ v1.T)
        c, d = u1.T, -t[:, None] * v1.T
        verify_completion(v1, u1, s, c, d)
        # Undo the column relabelling and the representative swaps in X.
        c0, d0 = np.empty_like(c), np.empty_like(d)
        c0[:, indices], d0[:, indices] = c * vs, d * us
        verify_completion(v, u, s, c0, d0)
        witness.update(s=pack(s < 0), t=pack(t < 0))
        result['solution'] = witness
    assert ('solution' in result) == (solutions > 0)
    assert ('cycle_witness' in result) == (equal_magnitudes > solutions)
    return result


def factor_alignment(v, u, c, d):
    """Compare rows up to sign, for C,D separately and with a common label."""
    a = len(u) // 2 - 1
    dot_c = c @ u
    dot_d = d @ v
    exact_c = np.abs(dot_c) == a
    exact_d = np.abs(dot_d) == a + 2
    support = (np.abs(c) @ np.abs(u)) == a
    return dict(
        support=int(support.any(axis=1).sum()),
        c=int(exact_c.any(axis=1).sum()),
        d=int(exact_d.any(axis=1).sum()),
        common=int((exact_c & exact_d).any(axis=1).sum()),
    )


def compare_factors(v, u):
    """Summarize alignments over all full masks in the original labels."""
    sets = unit_sets(v, u)
    histogram = Counter(map(len, sets))
    full = [2 * i for i, lines in enumerate(sets) if len(lines) == len(u)]
    maxima = {key: dict(rows=-1) for key in ('support', 'c', 'd', 'common')}
    distribution = {key: Counter() for key in maxima}
    for mask in full:
        c, d = factors(v, u, mask, sets[mask >> 1])
        for key, value in factor_alignment(v, u, c, d).items():
            distribution[key][value] += 1
            if value > maxima[key]['rows']:
                maxima[key] = dict(rows=value, mask=mask)
    return dict(full_masks=len(full), first_full=next(iter(full), None), histogram=histogram,
                max_units=max(histogram),
                first_max=next(2*i for i, lines in enumerate(sets) if len(lines) == max(histogram)),
                maxima=maxima if full else {}, distribution=distribution)


def survey(binary):
    result = {}
    for record, words, x in records():
        v, u = split(x)
        h = len(u) // 4
        defect_sign = int((x.T @ x)[0, h] // 4)
        reduced = block_search(binary, v, u, h, 1)
        lifted = block_search(binary, v, u, 2 * h, 1)
        entry = dict(words=words, column_defect_sign=defect_sign,
                     reduced=reduced, lifted=lifted)
        if defect_sign < 0:
            entry['lifted_raw'] = block_search(binary, v, u, 2 * h, defect_sign)
        if not all(test['factorizable'] for test in (reduced, lifted)):
            entry['original_factor_comparison'] = compare_factors(v, u)
        result[record] = entry
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path, help='compiled blocks.cpp')
    args = parser.parse_args()
    print(json.dumps(survey(args.binary.resolve()), indent=2, sort_keys=True))
