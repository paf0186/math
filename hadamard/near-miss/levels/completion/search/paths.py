"""Exhaust the completion mask graphs of the two order-32 examples."""
from collections import Counter, deque
import heapq
from itertools import combinations, product
import json

import numpy as np

from inputs import records, signs, split, verify_completion


def canonical(mask, m):
    return mask ^ ((1 << m) - 1) if mask & 1 else mask


def patterns(weight):
    return np.array([(1, *tail) for tail in product((1, -1), repeat=weight - 1)])


def unit_sets(v, u):
    """Find all canonical c lines by joining the absolute row products."""
    m = len(v)
    a = m // 2 - 1
    left_patterns, right_patterns = patterns(a), patterns(m - a)
    digits = np.uint64(16) ** np.arange(m, dtype=np.uint64)
    assert max(a, m - a) < 16 and m <= 16
    bit = 1 << np.arange(m)
    sets = [set() for _ in range(1 << (m - 1))]
    universe = set(range(m))
    for support in combinations(range(m), a):
        complement = sorted(universe.difference(support))
        left = left_patterns @ v[:, support].T
        right = right_patterns @ u[:, complement].T
        left_keys = np.abs(left).astype(np.uint64) @ digits
        right_keys = np.abs(right).astype(np.uint64) @ digits
        order = np.argsort(right_keys)
        sorted_keys = right_keys[order]
        starts = np.searchsorted(sorted_keys, left_keys)
        ends = np.searchsorted(sorted_keys, left_keys, side='right')
        address = sum(1 << i for i in support)
        support_bits = bit[list(support)]
        for j in np.flatnonzero(starts != ends):
            line = address | (int((left_patterns[j] < 0) @ support_bits) << m)
            free = int((left[j] == 0) @ bit)
            for k in order[starts[j]:ends[j]]:
                # The other relative sign of d negates all signs of S.
                base = int((left[j] * right[k] > 0) @ bit)
                fixed = free
                while True:
                    index = canonical(base | fixed, m) >> 1
                    assert line not in sets[index]
                    sets[index].add(line)
                    if not fixed:
                        break
                    fixed = (fixed - 1) & free
    return sets


def factors(v, u, mask, lines):
    m = len(u)
    a = m // 2 - 1
    s = signs(mask, m)
    c = np.array([((line >> np.arange(m)) & 1)
                  * signs(line >> m, m) for line in sorted(lines)],
                 dtype=np.int64).reshape(-1, m)
    numer = -(c @ v.T * s) @ u
    assert np.all(numer % a == 0)
    d = numer // a
    assert np.all(np.sum(c * c, axis=1) == a)
    assert np.all(np.sum(d * d, axis=1) == a + 2)
    verify_completion(v, u, s, c, d)
    return c, d


def move_groups(m, radius):
    """An XOR offset on the quotient acts on the canonical mask divided by two."""
    groups = []
    offsets = set()
    for size in range(1, radius + 1):
        group = tuple(canonical(sum(1 << i for i in indices), m) >> 1
                      for indices in combinations(range(m), size))
        assert len(set(group)) == len(group) and not offsets.intersection(group)
        offsets.update(group)
        groups.append(group)
    return groups


def reverse_paths(sets, count, moves, target, preserve):
    """Record a next vertex for a shortest permitted path to a full mask."""
    roots = [x for x, k in enumerate(count) if k == target]
    todo = deque(roots)
    parents = [-1] * len(sets)
    for x in roots:
        parents[x] = x
    while todo:
        x = todo.popleft()
        units = sets[x]
        level = count[x]
        for move in moves:
            y = x ^ move
            if parents[y] < 0 and count[y] <= level:
                if preserve and not sets[y] <= units:
                    continue
                parents[y] = x
                todo.append(y)
    return parents


def edge_counts(sets, count, moves):
    """Classify directed nondecreasing edges by the fate of their old units."""
    keep = partial = replace = 0
    for x, old in enumerate(sets):
        for move in moves:
            y = x ^ move
            if count[x] <= count[y]:
                new = sets[y]
                if old <= new:
                    keep += 1
                elif old.isdisjoint(new):
                    replace += 1
                else:
                    partial += 1
    return dict(preserve=keep, partial_loss=partial, replace_all=replace)


def escape(sets, count, moves, target, mode):
    """Find the best path floor or the smallest upper bound on a single drop."""
    roots = [x for x, k in enumerate(count) if k == target]
    scores = [target + 1] * len(sets)
    parents = [-1] * len(sets)
    todo = []
    for x in roots:
        scores[x] = -target if mode == 'floor' else 0
        parents[x] = x
        heapq.heappush(todo, (scores[x], x))
    while todo:
        score, x = heapq.heappop(todo)
        if score != scores[x]:
            continue
        for move in moves:
            y = x ^ move
            cost = -count[y] if mode == 'floor' else count[y] - count[x]
            candidate = max(score, cost)
            if candidate < scores[y]:
                scores[y] = candidate
                parents[y] = x
                heapq.heappush(todo, (candidate, y))
    assert min(parents) >= 0
    if mode == 'floor':
        return [k + score for k, score in zip(count, scores)], parents
    return scores, parents


def witness(start, parents, sets):
    """Return the actual masks and the counts at each step."""
    path = []
    while True:
        row = dict(mask=2 * start, units=len(sets[start]))
        if path:
            old = path[-1]['mask'] >> 1
            row['old_units_kept'] = len(sets[old] & sets[start])
        path.append(row)
        if start == parents[start]:
            return path
        start = parents[start]
        assert start >= 0


def survey(v, u):
    m = len(u)
    sets = unit_sets(v, u)
    count = list(map(len, sets))
    assert max(count) == m
    full = [2 * x for x, k in enumerate(count) if k == m]
    # Check the integer formulas and complete Gram for every full mask.
    for mask in full:
        factors(v, u, mask, sets[mask >> 1])
    result = dict(masks=len(sets), first_full=full[0],
                  histogram=Counter(count), radii={})
    moves = ()
    for radius, group in enumerate(move_groups(m, 3), 1):
        moves += group
        nondecreasing = reverse_paths(sets, count, moves, m, False)
        preserving = reverse_paths(sets, count, moves, m, True)
        lost = [x for x, p in enumerate(nondecreasing) if p < 0]
        requiring_loss = [x for x, p in enumerate(preserving)
                          if p < 0 <= nondecreasing[x]]
        reach = dict(
            stuck_by_level=Counter(count[x] for x in lost),
            requires_unit_loss_by_level=Counter(count[x] for x in requiring_loss),
            exact_size_edges=edge_counts(sets, count, group),
        )
        if requiring_loss:
            start = max(requiring_loss, key=lambda x: count[x])
            reach['requires_unit_loss_witness'] = witness(start, nondecreasing, sets)
        if lost:
            reach['escape'] = {}
            for mode in ('floor', 'single_drop'):
                loss, parents = escape(sets, count, moves, m, mode)
                start = max(lost, key=lambda x: loss[x])
                if mode == 'single_drop':
                    assert all((value == 0) == (p >= 0)
                               for value, p in zip(loss, nondecreasing))
                reach['escape'][mode] = dict(
                    loss_histogram=Counter(loss[x] for x in lost),
                    worst_witness=witness(start, parents, sets),
                )
            if radius == 2:
                # Describe one entire trapped component at the worst start's level.
                sample = reach['escape']['floor']['worst_witness'][0]['mask'] >> 1
                component = {sample}
                todo = [sample]
                for x in todo:
                    for move in moves:
                        y = x ^ move
                        if count[y] >= count[sample] and y not in component:
                            component.add(y)
                            todo.append(y)
                frontier = {x ^ move for x in component for move in moves} - component
                reach['example_component'] = dict(
                    masks=sorted(2*x for x in component),
                    frontier_by_level=Counter(count[x] for x in frontier),
                )
        result['radii'][radius] = reach
    return result


if __name__ == '__main__':
    result = {record: survey(*split(x)) for record, _, x in records()
              if record in (800000, 800001)}
    print(json.dumps(result, indent=2, sort_keys=True))
