"""Verify all stored witnesses and endpoints, then make the report tables."""
import csv
import gzip
import io
from collections import Counter, defaultdict
from pathlib import Path
import sys
from batch import runs
from check28 import certify
from four import gs_witness
from generate import encode

OUT = Path('results')
METHODS = ('single', 'exchange', 'small', 'rect', 'wide', 'decoder')


def read(name):
    with open('raw/'+name) as f:
        yield from csv.DictReader(f)


def save(name, rows):
    rows = iter(rows)
    first = next(rows)
    with (OUT/name).open('w') as f:
        w = csv.DictWriter(f, fieldnames=list(first), lineterminator='\n')
        w.writeheader()
        w.writerow(first)
        w.writerows(rows)


def unpack(n, x):
    w = n//4
    assert len(x) == n*w
    return [int(x[i:i+w], 16) for i in range(0, n*w, w)]


def energy(n, x):
    v = unpack(n, x)
    return sum((n - 2*(a ^ b).bit_count())**2 for a in v for b in v) - n**3


def distance(x, y):
    assert len(x) == len(y)
    return (int(x, 16) ^ int(y, 16)).bit_count()


def verify(a):
    n, x, e, lo, hi = (a[key] for key in ('n', 'x', 'e', 'lo', 'hi'))
    assert e == energy(n, x)
    assert a['initial_e'] == energy(n, a['original'])
    assert e <= a['initial_e'] and (a['initial_steps'] > 0) == (a['initial_e'] > e)
    assert a['capped'] == 0
    assert energy(n, a['witness']) == 0 and hi == distance(x, a['witness'])
    assert 0 <= max(a['energy_lo'], a['graph_lo']) <= lo <= hi
    assert (lo-hi) % 2 == 0 and (lo == hi or hi+lo >= n)
    assert all(8*z*(n-z) <= e <= 8*z*(n+z-2) for z in [lo, hi])
    if n <= 16 or a['group'] == 'iid5':
        assert lo == hi
    if a['target'] != '.':
        assert energy(n, a['target']) == 0 and hi <= distance(x, a['target'])
    for m in METHODS:
        y, end = a[m+'_y'], a[m+'_e']
        assert end == energy(n, y) <= e
        if m != 'decoder':
            assert (a[m+'_steps'] > 0) == (end < e)
        if end == 0:
            assert hi <= distance(x, y)
    assert a['wide_e'] <= a['rect_e'] and a['wide_steps'] >= a['rect_steps']
    if n==28 and a['group']=='four':
        certify(unpack(n,x), a)
    if a['group'] == 'local':
        assert a['single_steps'] == 0
    if n >= 16 and 0 < e < 16*n:
        assert lo == hi == {8*(n-1): 1, 16*(n-2): 2}[e] and a['single_e'] == 0


def collect():
    original = {r['id']: r['x'] for f in ['input.csv', 'four.csv'] for r in read(f)}
    decoded = {r['id']: r for r in read('decoded.csv')}
    with open('raw/wide') as f:
        wide = {r[0]: r[1:] for r in map(str.split, f)}
    with open('raw/polished') as f:
        polished = {r[0]: r[1:] for r in map(str.split, f)}
    more = {}
    for n in (16, 20, 28, 32):
        for line in Path(f'raw/proof{n}').read_text().splitlines():
            r, left, right, probes, y = line.split()
            assert r not in more
            more[r] = (int(left), int(right), int(probes), y)
    for r in runs():
        idx = r['id']
        k = decoded.pop(idx)
        a = {key: val if key.endswith('_y') or key in ('group','x','target','witness')
             else int(val) for key, val in r.items()}
        a['original'] = original.pop(idx)
        end, steps, y = wide.pop(idx)
        a.update(wide_e=int(end), wide_steps=int(steps), wide_y=y)
        a['decoder_y'] = k['y']
        a['decoder_e'] = int(k['error_after'])
        assert int(k['error_before']) == a['e']
        assert int(k['hadamard']) == (a['decoder_e'] == 0)
        assert int(k['distance']) == distance(a['x'], k['y'])
        n = a['n']
        assert (idx in more) == (a['lo'] < a['hi'] and
            (n == 16 or a['group'] in {'four', 'stuck', 'iid5'}))
        if idx in more:
            lo, hi, probes, y = more.pop(idx)
            assert a['lo'] <= lo <= hi <= a['hi']
            a.update(lo=lo, hi=hi, probes=probes, witness=y)
        candidates = []
        if idx in polished:
            z, y = polished.pop(idx)
            assert int(z) == distance(a['x'], y)
            candidates.append(y)
        if a['wide_e'] == 0:
            candidates.append(a['wide_y'])
        if a['decoder_e'] == 0:
            candidates.append(k['y'])
        if a['group'] == 'four':
            candidates.append(encode(gs_witness(unpack(n, a['x']))))
        for y in candidates:
            assert energy(n, y) == 0
            d = distance(a['x'], y)
            if d < a['hi']:
                a.update(hi=d, witness=y)
                if 2*d <= n:
                    a['lo'] = d
        verify(a)
        yield a
    assert not (more or decoded or original or wide or polished)


def summary(rows):
    count = len(rows)
    positive = [a for a in rows if a['e']]
    labelled = [a for a in rows if a['target'] != '.']
    return dict(count=count, nonzero=len(positive),
                min_e=min(a['e'] for a in rows), max_e=max(a['e'] for a in rows),
                sum_e=sum(a['e'] for a in rows),
                exact=sum(a['lo']==a['hi'] for a in rows),
                sum_lo=sum(a['lo'] for a in rows), sum_hi=sum(a['hi'] for a in rows),
                min_lo=min(a['lo'] for a in rows), max_hi=max(a['hi'] for a in rows),
                matching=sum(a['matching'] for a in rows),
                **{m: sum(a[m+'_e']==0 for a in positive) for m in METHODS},
                labelled=len(labelled),
                **{m+'_target': sum(a[m+'_y']==a['target'] for a in labelled)
                   for m in METHODS})


def tables(allrows):
    # Bucket -1 is E=0. Otherwise b means b/2 <= E/n^2 < (b+1)/2.
    for name, by in [('order', ['n']), ('groups', ['n','group']),
                     ('by_e', ['n','group','e']), ('by_ratio', ['n','group','bucket']),
                     ('levels', ['n','group','level'])]:
        groups = defaultdict(list)
        for a in allrows:
            n, e = a['n'], a['e']
            bucket = 2*e//(n*n) if e else -1
            level = ('zero' if not e else 'one' if e < 16*(n-2)
                     else 'strip' if e < 16*n else 'boundary' if e == 16*n else 'above')
            key = dict(a, bucket=bucket, level=level)
            groups[tuple(key[k] for k in by)].append(a)
        save(name+'.csv', (dict(zip(by, key)) | summary(v) for key, v in sorted(groups.items())))
    save('local.csv', (dict(n=n, **summary([a for a in allrows if a['n']==n and
                                     a['group']=='local' and a['e']]))
                       for n in range(8,33,4)))
    save('algebraic.csv', ({k: a[k] for k in ['n','id','group','e','lo','hi','matching']
                            + [m+'_e' for m in METHODS]} for a in allrows if a['class']==-1
                            and a['group'] != 'local'))


def census():
    levels, low, traps, examples = [], [], Counter(), {}
    for n in (8, 12, 16):
        for line in Path(f'raw/c{n}').read_text().splitlines():
            if line.startswith('visits'):
                continue
            if line.startswith('path'):
                low.append(dict(zip(['n','e','distance','steps','leaves'],
                                    map(int, line.split(',')[1:]))))
            else:
                levels.append(dict(zip(['n','e','leaves','single_stalls'],
                                       map(int, line.split(',')))))
    with open('raw/details.csv') as f:
        for row in csv.reader(f):
            n, e, lo, hi, matching, stall = key = tuple(map(int, row[:6]))
            x, y = row[6:]
            assert energy(n,x)==e and energy(n,y)==0 and lo==hi==distance(x,y)
            traps[key] += 1
            examples.setdefault(key, (x,y))
    for a in levels:
        n,e = a['n'], a['e']
        assert sum(v for k,v in traps.items() if k[:2]==(n,e)) == a['single_stalls']
        if e <= 16*n:
            assert sum(b['leaves'] for b in low if (b['n'],b['e'])==(n,e)) == (
                a['leaves'] - a['single_stalls'])
        a['rectangle_stalls'] = sum(v for k,v in traps.items() if k[:2]==(n,e) and k[-1])
    save('census.csv', levels)
    save('low.csv', low)
    save('traps.csv', (dict(zip(['n','e','lo','hi','matching','rectangle_stall'],key),
                            leaves=count, example=examples[key][0], witness=examples[key][1])
                       for key, count in sorted(traps.items())))


def main():
    OUT.mkdir(exist_ok=True)
    if sys.argv[1:] == ['--verify']:
        with gzip.open(OUT/'runs.csv.gz', 'rt') as f:
            rows = [{k: v if k in ('group','x','target','witness','original') or k.endswith('_y')
                     else int(v) for k,v in a.items()} for a in csv.DictReader(f)]
        for a in rows:
            verify(a)
    else:
        assert not sys.argv[1:]
        rows = list(collect())
        census()
        with gzip.GzipFile(OUT/'runs.csv.gz', 'wb', mtime=0) as stream:
            with io.TextIOWrapper(stream, newline='') as f:
                writer = csv.DictWriter(f, rows[0], lineterminator='\n')
                writer.writeheader()
                writer.writerows(rows)
    assert len(rows)==10644 and len({a['id'] for a in rows})==len(rows)
    tables(rows)
    print('Verified', len(rows), 'records with', sum(a['lo']==a['hi'] for a in rows),
          'exact distances in the record')


if __name__ == '__main__':
    main()
