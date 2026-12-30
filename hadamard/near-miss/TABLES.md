# Distance and repair tables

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

| n | Initial successes | Stops | Mean error ratio | Mean distance | Exchange | Small | Rect | Wide | Decoder |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 256 | 0 | n/a | n/a | n/a | n/a | n/a | n/a | n/a |
| 8 | 205 | 51 | 2.37 | 7.12 | 1 | 44 | 44 | 44 | 41 |
| 12 | 43 | 213 | 2.28 | 10.69 | 4 | 44 | 90 | 90 | 114 |
| 16 | 2 | 254 | 2.83 | 20.57 | 2 | 1 | 8 | 18 | 14 |
| 20 | 0 | 256 | 3.50 | [25.54, 63.18] | 0 | 0 | 0 | 0 | 0 |
| 24 | 0 | 256 | 4.20 | [31.61, 105.15] | 0 | 0 | 0 | 0 | 0 |
| 28 | 0 | 256 | 4.95 | [38.73, 158.39] | 0 | 0 | 0 | 0 | 0 |
| 32 | 0 | 256 | 5.58 | [46.45, 222.07] | 0 | 0 | 0 | 0 | 0 |

## Error dependence within positive stops

These are the same positive stops divided into half-unit intervals of
E/n^2. The lower endpoint is included and the upper is excluded.
Each success count uses the count in its row. The full breakdown
by group is in [by_ratio.csv](results/by_ratio.csv), with one row per
exact E in [by_e.csv](results/by_e.csv).

| n | Error ratio | Count | Mean distance | Exchange | Small | Wide | Decoder |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 8 | [2, 2.5) | 49 | 7.08 | 0 | 42 | 42 | 39 |
| 8 | [2.5, 3) | 2 | 8.00 | 1 | 2 | 2 | 2 |
| 12 | [1, 1.5) | 3 | 12.00 | 0 | 0 | 0 | 1 |
| 12 | [1.5, 2) | 62 | 8.66 | 0 | 8 | 37 | 32 |
| 12 | [2, 2.5) | 61 | 10.34 | 0 | 12 | 15 | 38 |
| 12 | [2.5, 3) | 83 | 12.24 | 3 | 22 | 35 | 42 |
| 12 | [3, 3.5) | 3 | 13.67 | 1 | 1 | 2 | 1 |
| 12 | [3.5, 4) | 1 | 15 | 0 | 1 | 1 | 0 |
| 16 | [1.5, 2) | 22 | 13.73 | 0 | 0 | 4 | 2 |
| 16 | [2, 2.5) | 41 | 17.24 | 0 | 0 | 4 | 3 |
| 16 | [2.5, 3) | 90 | 20.68 | 1 | 0 | 4 | 6 |
| 16 | [3, 3.5) | 85 | 23.13 | 0 | 1 | 6 | 1 |
| 16 | [3.5, 4) | 15 | 24.07 | 1 | 0 | 0 | 2 |
| 16 | [4, 4.5) | 1 | 27 | 0 | 0 | 0 | 0 |
| 20 | [2, 2.5) | 3 | [22.67, 59.33] | 0 | 0 | 0 | 0 |
| 20 | [2.5, 3) | 33 | [23.85, 61.48] | 0 | 0 | 0 | 0 |
| 20 | [3, 3.5) | 76 | [24.87, 62.61] | 0 | 0 | 0 | 0 |
| 20 | [3.5, 4) | 114 | [26.04, 63.56] | 0 | 0 | 0 | 0 |
| 20 | [4, 4.5) | 25 | [27.40, 65.16] | 0 | 0 | 0 | 0 |
| 20 | [4.5, 5) | 5 | [28.20, 66.60] | 0 | 0 | 0 | 0 |
| 24 | [2.5, 3) | 1 | [25, 105] | 0 | 0 | 0 | 0 |
| 24 | [3, 3.5) | 15 | [28.67, 103.07] | 0 | 0 | 0 | 0 |
| 24 | [3.5, 4) | 75 | [30.43, 104.56] | 0 | 0 | 0 | 0 |
| 24 | [4, 4.5) | 96 | [31.65, 104.69] | 0 | 0 | 0 | 0 |
| 24 | [4.5, 5) | 60 | [33.35, 106.82] | 0 | 0 | 0 | 0 |
| 24 | [5, 5.5) | 9 | [35.22, 107.44] | 0 | 0 | 0 | 0 |
| 28 | [3.5, 4) | 3 | [35.00, 153.67] | 0 | 0 | 0 | 0 |
| 28 | [4, 4.5) | 32 | [36.47, 157.16] | 0 | 0 | 0 | 0 |
| 28 | [4.5, 5) | 110 | [38.10, 157.63] | 0 | 0 | 0 | 0 |
| 28 | [5, 5.5) | 79 | [39.63, 159.08] | 0 | 0 | 0 | 0 |
| 28 | [5.5, 6) | 28 | [41.14, 161.14] | 0 | 0 | 0 | 0 |
| 28 | [6, 6.5) | 4 | [42.50, 160.00] | 0 | 0 | 0 | 0 |
| 32 | [4, 4.5) | 5 | [42.40, 220.40] | 0 | 0 | 0 | 0 |
| 32 | [4.5, 5) | 21 | [43.67, 220.52] | 0 | 0 | 0 | 0 |
| 32 | [5, 5.5) | 81 | [45.00, 221.07] | 0 | 0 | 0 | 0 |
| 32 | [5.5, 6) | 105 | [47.13, 222.16] | 0 | 0 | 0 | 0 |
| 32 | [6, 6.5) | 39 | [49.00, 224.38] | 0 | 0 | 0 | 0 |
| 32 | [6.5, 7) | 5 | [51.40, 226.60] | 0 | 0 | 0 | 0 |

## Controls at identical error

Every strip and every triple here has E/n^2 = 1.5. A strip is one
row by n/4 columns. A triple uses three rows and their n/4 columns
of agreement. The count applies to each group separately. Distances
are exact. The last columns count repairs among the triples. Every
strip reached zero by single flips.

| n | Each | Strip distance | Triple distance (count) | Single | Wide | Decoder |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 64 | 1 | 1 (64) | 64 | 64 | 63 |
| 8 | 64 | 2 | 2 (64) | 64 | 64 | 64 |
| 12 | 64 | 3 | 9 (64) | 0 | 64 | 13 |
| 16 | 64 | 4 | 4 (28), 12 (36) | 28 | 64 | 28 |
| 20 | 64 | 5 | 15 (64) | 0 | 64 | 5 |
| 24 | 64 | 6 | 6 (4), 18 (60) | 4 | 64 | 8 |
| 28 | 487 | 7 | 21 (487) | 0 | 487 | 11 |
| 32 | 128 | 8 | 8 (4), 24 (124) | 4 | 128 | 11 |

## Independent entry noise

Each cell uses 64 trials with fresh, uniformly selected representatives
and independent flips at the given probability. The first three repair
columns count any Hadamard, including unchanged Hadamard inputs.
The last two count exact recovery of the labelled input before noise.

| n | Noise | Mean distance | Single | Wide | Decoder | Original by single | Original by decoder |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 4 | 5% | 0.77 | 64 | 64 | 63 | 55 | 55 |
| 4 | 10% | 1.47 | 64 | 64 | 62 | 35 | 35 |
| 4 | 14% | 1.59 | 64 | 64 | 60 | 26 | 26 |
| 8 | 5% | 3.16 | 64 | 64 | 64 | 59 | 54 |
| 8 | 10% | 6.17 | 58 | 64 | 56 | 28 | 23 |
| 8 | 14% | 7.00 | 57 | 62 | 55 | 20 | 20 |
| 12 | 5% | 7.31 | 62 | 64 | 64 | 61 | 63 |
| 12 | 10% | 14.62 | 35 | 48 | 43 | 27 | 31 |
| 12 | 14% | 18.14 | 19 | 38 | 24 | 4 | 11 |
| 16 | 5% | 13.20 | 62 | 63 | 63 | 62 | 63 |
| 16 | 10% | 25.78 | 30 | 32 | 42 | 24 | 33 |
| 16 | 14% | 33.05 | 6 | 11 | 11 | 2 | 4 |
| 20 | 5% | 21.41 | 64 | 64 | 64 | 64 | 64 |
| 20 | 10% | [36.09, 39.19] | 41 | 42 | 41 | 39 | 41 |
| 20 | 14% | [40.69, 56.00] | 0 | 0 | 0 | 0 | 0 |
| 24 | 5% | 28.45 | 64 | 64 | 64 | 64 | 64 |
| 24 | 10% | [47.98, 57.45] | 31 | 35 | 34 | 31 | 33 |
| 24 | 14% | [53.23, 80.23] | 1 | 1 | 0 | 1 | 0 |
| 28 | 5% | 37.61 | 64 | 64 | 64 | 64 | 64 |
| 28 | 10% | [60.70, 78.86] | 42 | 43 | 38 | 41 | 38 |
| 28 | 14% | [67.02, 108.02] | 0 | 0 | 1 | 0 | 1 |
| 32 | 5% | 49.48 | 64 | 64 | 64 | 64 | 64 |
| 32 | 10% | [74.09, 102.34] | 42 | 43 | 40 | 41 | 40 |
| 32 | 14% | [83.17, 145.36] | 0 | 0 | 0 | 0 | 0 |

## Algebraic inputs from four circulants

One word per periodic autocorrelation vector is kept. Each row
summarizes every multiset of four such vectors attaining the first
positive error, in the fixed order described in Methods. The last
column counts certified stalls for arbitrary rectangles. At order 28
the size check in check28.py completes the limited wide search.

| n | E | Inputs | Distance or interval (count) | Stalls |
| --- | --- | --- | --- | --- |
| 8 | 128 | 2 | 8 (2) | 2 |
| 12 | 384 | 2 | 12 (2) | 2 |
| 16 | 256 | 2 | 16 (2) | 2 |
| 20 | 640 | 6 | 20 (4), 32 (2) | 6 |
| 24 | 384 | 2 | 24 (2) | 2 |
| 28 | 896 | 27 | 28 (24), [40, 56] (3) | 27 |
| 32 | 512 | 17 | 32 (10), [38, 96] (7) | 17 |

## Exact distance coverage

These counts include all groups, all direct hits, and one row per
labelled trial. They measure computational coverage only. The mixture
of groups changes with order.

| n | Trials | Exact | Intervals |
| --- | --- | --- | --- |
| 4 | 896 | 896 | 0 |
| 8 | 901 | 901 | 0 |
| 12 | 899 | 899 | 0 |
| 16 | 900 | 900 | 0 |
| 20 | 903 | 491 | 412 |
| 24 | 898 | 456 | 442 |
| 28 | 3884 | 3010 | 874 |
| 32 | 1363 | 844 | 519 |

## Exhaustive low-error census

The search covers all equivalence classes with multiplicity. This table
shows the positive levels up to 16n. The distances in the middle column
occur among leaves admitting a single improvement. Both stall columns
give counts of leaves. Each stall here has exact distance n.
[All levels](results/census.csv), [short paths](results/low.csv)
and [all stall types and witnesses](results/traps.csv) give the
full ranges and counts beyond the boundary.

| n | E | Leaves | Distances if improvable | Single stalls | Rectangle stalls |
| --- | --- | --- | --- | --- | --- |
| 8 | 56 | 36 | 1 | 0 | 0 |
| 8 | 96 | 380 | 2 | 0 | 0 |
| 8 | 120 | 2092 | 3 | 0 | 0 |
| 8 | 128 | 2451 | 2, 4 | 8 | 8 |
| 12 | 88 | 168 | 1 | 0 | 0 |
| 12 | 160 | 4654 | 2 | 0 | 0 |
| 12 | 192 | 2674 | 2 | 34 | 34 |
| 16 | 120 | 21056 | 1 | 0 | 0 |
| 16 | 224 | 1151834 | 2 | 0 | 0 |
| 16 | 256 | 769168 | 2 | 288 | 288 |
