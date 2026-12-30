"""Rebuild the human-readable tables from the compact result records."""
from collections import Counter
import csv
import gzip
from pathlib import Path
from summarize import summary

P = Path('results')


def read(name):
    with (P/name).open() as f:
        return list(csv.DictReader(f))


def table(head, rows, last=False):
    print('| ' + ' | '.join(head) + ' |')
    print('|' + ' --- |'*len(head))
    for row in rows:
        assert len(row) == len(head)
        print('| ' + ' | '.join(map(str, row)) + ' |')
    if not last:
        print()


with gzip.open(P/'runs.csv.gz', 'rt') as f:
    records = [{k: v if k in ('group','x','target','witness','original') or k.endswith('_y')
                else int(v) for k,v in a.items()} for a in csv.DictReader(f)]
orders = range(4,33,4)


def subset(n, g):
    return [a for a in records if a['n']==n and a['group']==g]


def bounds(lo, hi, count=1):
    def show(v):
        return f'{v/count:.2f}' if count > 1 else str(v)
    return show(lo) if lo==hi else f'[{show(lo)}, {show(hi)}]'


def mean(s):
    return bounds(s['sum_lo'], s['sum_hi'], s['count'])


print("""# Distance and repair tables

Each sampled row counts trials, including repeated or equivalent
matrices. The census counts search leaves. All distances count entries.
A bracket gives a certified interval. Displayed means are rounded to
two decimals. The CSV files retain integer totals and denominators.
See [Methods](METHODS.md) for sampling, move order and stopping rules.

## Independent random starts

From 256 independent uniform sign matrices per order, first take steepest
strict single flips to a stop. The first result column counts initial
successes. All other columns refer only to the remaining positive stops.
The error column gives the mean E/n^2 there. The final five columns
count repairs to any Hadamard, starting separately from the same stops.
The wide search tests all rectangles through order 20 and has a size
limit at larger orders. The decoder need not descend.
""")


def starts():
    for n in orders:
        pos = [a for a in subset(n, 'local') if a['e']]
        if not pos:
            yield [n,256,0]+['n/a']*7
            continue
        s = summary(pos)
        yield [n,256-len(pos),len(pos),f"{s['sum_e']/len(pos)/n**2:.2f}",mean(s),
               *(s[m] for m in ('exchange','small','rect','wide','decoder'))]


table(['n','Initial successes','Stops','Mean error ratio','Mean distance',
       'Exchange','Small','Rect','Wide','Decoder'],starts())

print("""## Error dependence within positive stops

These are the same positive stops divided into half-unit intervals of
E/n^2. The lower endpoint is included and the upper is excluded.
Each success count uses the count in its row. The full breakdown
by group is in [by_ratio.csv](results/by_ratio.csv), with one row per
exact E in [by_e.csv](results/by_e.csv).
""")


def bins():
    for s in read('by_ratio.csv'):
        if s['group']!='local' or int(s['bucket'])<0:
            continue
        b=int(s['bucket'])
        yield [s['n'],f'[{b/2:g}, {(b+1)/2:g})',s['count'],
               bounds(int(s['sum_lo']),int(s['sum_hi']),int(s['count'])),
               *(s[m] for m in ('exchange','small','wide','decoder'))]


table(['n','Error ratio','Count','Mean distance','Exchange','Small','Wide','Decoder'],bins())

print("""## Controls at identical error

Every strip and every triple here has E/n^2 = 1.5. A strip is one
row by n/4 columns. A triple uses three rows and their n/4 columns
of agreement. The count applies to each group separately. Distances
are exact. The last columns count repairs among the triples. Every
strip reached zero by single flips.
""")


def controls():
    for n in orders:
        g = subset(n,'strip')
        t = subset(n,'triple')
        assert len(g)==len(t) and all(2*a['e']==3*n*n and a['lo']==a['hi'] for a in g+t)
        assert all(a['single_e']==0 and a['lo']==n//4 for a in g)
        s=summary(t)
        yield [n,len(g),n//4,', '.join(f'{d} ({k})' for d,k in sorted(Counter(
            a['lo'] for a in t).items())),s['single'],s['wide'],s['decoder']]


table(['n','Each','Strip distance','Triple distance (count)','Single','Wide','Decoder'],controls())

print("""## Independent entry noise

Each cell uses 64 trials with fresh, uniformly selected representatives
and independent flips at the given probability. The first three repair
columns count any Hadamard, including unchanged Hadamard inputs.
The last two count exact recovery of the labelled input before noise.
""")


def noise():
    for n in orders:
        for r in (5,10,14):
            g=subset(n, f'iid{r}')
            s=summary(g)
            yield [n,str(r)+'%',mean(s),*(64-s['nonzero']+s[m] for m in ('single','wide','decoder')),
                   s['single_target'],s['decoder_target']]


table(['n','Noise','Mean distance','Single','Wide','Decoder','Original by single',
       'Original by decoder'],noise())

print("""## Algebraic inputs from four circulants

One word per periodic autocorrelation vector is kept. Each row
summarizes every multiset of four such vectors attaining the first
positive error, in the fixed order described in Methods. The last
column counts certified stalls for arbitrary rectangles. At order 28
the size check in check28.py completes the limited wide search.
""")


def four():
    for n in range(8,33,4):
        v=subset(n,'four')
        assert all(a['e']==v[0]['e'] and not a['wide_steps'] and
                   (n<=20 or a['matching'] or n==28) for a in v)
        hist=Counter((a['lo'],a['hi']) for a in v)
        yield [n,v[0]['e'],len(v),', '.join(f'{bounds(l,h)} ({k})' for (l,h), k in
                                            sorted(hist.items())),len(v)]


table(['n','E','Inputs','Distance or interval (count)','Stalls'],four())

print("""## Exact distance coverage

These counts include all groups, all direct hits, and one row per
labelled trial. They measure computational coverage only. The mixture
of groups changes with order.
""")
table(['n','Trials','Exact','Intervals'], ([r['n'],r['count'],r['exact'],
       int(r['count'])-int(r['exact'])] for r in read('order.csv')))

print("""## Exhaustive low-error census

The search covers all equivalence classes with multiplicity. This table
shows the positive levels up to 16n. The distances in the middle column
occur among leaves admitting a single improvement. Both stall columns
give counts of leaves. Each stall here has exact distance n.
[All levels](results/census.csv), [short paths](results/low.csv)
and [all stall types and witnesses](results/traps.csv) give the
full ranges and counts beyond the boundary.
""")


def low():
    for r in read('census.csv'):
        n,e=int(r['n']),int(r['e'])
        if 0<e<=16*n:
            d=[s['distance'] for s in read('low.csv') if int(s['n'])==n and int(s['e'])==e]
            assert all(int(s['lo'])==int(s['hi'])==n for s in read('traps.csv')
                       if int(s['n'])==n and int(s['e'])==e)
            yield [n,e,r['leaves'],', '.join(d),r['single_stalls'],r['rectangle_stalls']]


table(['n','E','Leaves','Distances if improvable','Single stalls','Rectangle stalls'],low(),last=True)
