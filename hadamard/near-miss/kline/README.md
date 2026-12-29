# Finite sign flip decoder

This is a small order implementation of Jeffery Kline, Hexagon 2612.07930
v1.0.0, Part V. It takes the reported signs alone. The theorem on random
sign flips is asymptotic and does not cover local search inputs. See
[DEVIATIONS.md](DEVIATIONS.md) for the finite choices.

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

## Initial control

The order 16 pilot recovered the labelled target in half the trials at
ten percent. At 14.257 percent it recovered none in 20 trials. These are
empirical frequencies for one matrix. Run the following to reproduce
[pilot16.csv](pilot16.csv).

```sh
python3 controls.py --orders 16 --trials 20 --workers 2 > pilot16.csv
```

The controls use independent Bernoulli flips. Each target in
[targets.csv](targets.csv) is the first matrix in the corresponding
McKay data file used by the near miss study, including the systematic
sample at order 32. The control checks each target with integer arithmetic.
The decoder never reads that file. In the control CSV, recovered counts
exact matches and hadamard counts all Hadamard outputs. The last columns
count convex solves, count gaps above 0.0002 and give the largest gap.
