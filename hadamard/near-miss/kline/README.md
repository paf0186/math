# Finite sign flip decoder

The decoder usually recovered the labelled target at low flip rates.
Recovery fell sharply near the rate covered by the asymptotic theorem.
At 14.257 percent it returned the original matrix in 37 of 2000 trials
across the tested orders.

This implements Jeffery Kline, Hexagon 2612.07930 v1.0.0, Part V, with
finite choices described in [DEVIATIONS.md](DEVIATIONS.md). Theorem 2
(Random sign flips) concerns random corruptions as the order grows.
Here the finite splits can leave the training signs less correlated
with the target than any of the fitted channels. The weakest filter
also stops before reaching the variance required for the cubic tail.
The theorem gives no success guarantee for this implementation or for
near misses built by local search.

## Random flip controls

Each entry is the percentage of 400 trials that recovered every
labelled sign of a fixed target. The left column gives the independent
flip probability in percent. Each remaining column is an order.

| Flip rate (%) | 16 | 20 | 24 | 28 | 32 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 100.00 | 100.00 | 100.00 | 100.00 | 100.00 |
| 3 | 100.00 | 100.00 | 100.00 | 100.00 | 100.00 |
| 5 | 98.00 | 100.00 | 100.00 | 100.00 | 100.00 |
| 7.5 | 83.50 | 95.50 | 98.00 | 99.00 | 99.75 |
| 10 | 46.75 | 59.25 | 61.00 | 65.75 | 67.00 |
| 12 | 21.00 | 19.00 | 14.75 | 10.25 | 9.00 |
| 14 | 2.75 | 3.25 | 1.75 | 0.00 | 0.50 |
| 14.257 | 5.00 | 2.75 | 1.25 | 0.25 | 0.00 |
| 15 | 1.75 | 1.25 | 0.00 | 0.25 | 0.00 |
| 18 | 0.50 | 0.00 | 0.00 | 0.00 | 0.00 |

Returning any Hadamard is a weaker test. At ten percent the decoder
returned a Hadamard in 1292 of 2000 trials and the target in 1199.
At 14.257 percent these counts were 59 and 37. Each cell uses one
representative, so comparisons across orders also reflect the choice
of matrix. Sampling error can reverse the ordering at nearby rates.

[controls.csv](controls.csv) gives the trial counts, total flipped cells,
exact matches (`recovered`), all Hadamard outputs (`hadamard`) and
exact recovery percentages. It also records how often the numerical
optimization gap exceeded the paper's 0.0002 target (Part V, Section 4).
This happened in 255 of 99805 solves. Five such solves occurred at
14.257 percent, each affecting at most one trial. The largest observed
gap over all rates was 0.330373. The solver keeps the best feasible
iterate when its step budget expires. Already Hadamard inputs pass
through without a solve.

## Batch interface

Run from this directory with Python 3 and NumPy (tested with 1.26.4).
The example feeds in known Hadamards, which pass through unchanged.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 decode.py targets.csv -o repaired.csv --seed 0
```

The input CSV header is `id,n,x`. Use a unique integer id and an order
divisible by four from 4 through 32. Concatenate the rows without spaces
in x. Each row is exactly n/4 lowercase hexadecimal digits, including
leading zeros. Bit j from the least significant end is set for a minus
sign in column j, counting from zero.

The output header is `id,y,hadamard,distance,error_before,error_after`.
The returned signs y use the same encoding even on failure. Check
`hadamard` (1 for success, 0 otherwise). Distance counts changed entries.
Both errors are squared Frobenius norms of the row Gram matrix minus nI.
The seed defaults to zero. Each row uses the seed and id independently
of batch order. In Python, `from decode import decode` in this directory
gives `decode(x, seed=0)` for a square NumPy array of signs.

## Reproduction

Run these commands in the same environment as above. The full control
used Python 3.12.3, NumPy 1.26.4 and twelve workers on Sookie. Fewer
workers give the same random streams. Small differences in SVD results
across platforms can affect nearly tied signs and gap diagnostics.

```sh
python3 -m unittest -v
python3 controls.py --trials 400 --workers 12 > controls-new.csv
python3 controls.py --orders 16 --trials 20 --workers 2 > pilot16-new.csv
```

The [pilot](pilot16.csv) consists of the first 20 trials in each
order 16 cell. For each trial `controls.py` seeds NumPy's default
generator with [261207930, n, 100000 p, trial, stream], using zero-based
trial indices, stream 0 for the flip mask and stream 1 for decoder
randomness. Only the random generator uses the decoder seed. Neither
the mask nor the probability enters the filters or candidate selection.

[targets.csv](targets.csv) contains the first matrix of each order
in the owner's McKay files `had16.txt` through `had32.txt`. The last
file is the systematic sample produced by `../sample32.py`. We retain
the hex words and interpret a set bit as minus, as in the owner's
`../generate.py`. This negates McKay's sign convention consistently.
The tests check each target by integer matrix multiplication. The
decoder never loads the target file.
