# Hadamard orders 8P for almost all primes P congruent to 29 modulo 32

[Draft](paper/main.pdf) | [Source](paper/main.tex) | [Lean audit](Audit.lean) | [Integer checks](check_tiles.py)

A tiling fixes row pairs and column pairs so that every cell is a
Hadamard matrix of order two. The draft constructs tiled matrices of
order $2(P-1)$ for almost all primes $P$ in the stated class. Kline's
lift (Zenodo 24597897 v0.1.0, Theorem 1) then gives order $8P$.
The proof uses Dirichlet nonvanishing to the right of the critical
line for all moduli, as specified by (D) in the paper.

## Lean statements

The namespace is `Young.Primes8p`. The argument of `Tiled k` is the
number of pairs on each axis, so the matrix has order `2*k`. The
following files prove the finite steps and the weighted estimate.

| File in [Primes8p](Primes8p/) | Statements |
| --- | --- |
| [Fill.lean](Primes8p/Fill.lean) | `double` and `duplicate` give tilings by doubling and by filling two copies of an arbitrary labelled matrix. |
| [Transfer.lean](Primes8p/Transfer.lean) | `transfer` takes a tiled input of order $r-1$ to a tiled output of order $4r$ at primes congruent to one modulo four. [Conference.lean](Primes8p/Conference.lean) supplies the projective pairs and [Mixed.lean](Primes8p/Mixed.lean) proves the Gram identity. |
| [Lift.lean](Primes8p/Lift.lean) | `lift` gives the prime case of Kline's theorem by the formula of Burdette and Nicoara, arXiv:2612.25699v3, Section 5. |
| [Assembly.lean](Primes8p/Assembly.lean) | `join` adds widths and applies the transfers. `ofWidth` turns an arithmetic certificate into a tiling given the width lemma. |
| [Analysis.lean](Primes8p/Analysis.lean) | `prefixes`, `smooth` and `model` pass from the interval mean square to the finite weighted sum over classes, allowing coefficients that vary with the cofactor. |
| [Orders.lean](Primes8p/Orders.lean) | `primeOfTiling` supplies both prime conclusions and `orders` transfers the two exceptional set bounds from certificates to matrices. |

The paper proves Theorem 1 under (D). The Lean theorem `orders` is
conditional on the following explicit propositions.

* `AllSI` is the interval estimate in Proposition 5 for every positive
  modulus up to the scale. The derivation from (D) is on paper.
* `ShortWidth` assumes the width conclusion of Farrell, Hexagon
  2612.10590v1, Lemma 2, with one threshold and cost constant for all
  admissible packet orders. The paper uses only the slowly growing
  choice. Lean does not require the retained row matching.
* `Counting` deduces the two exceptional set bounds for arithmetic
  certificates from `ModelSI`, the conclusion of Lemma 6. The gap
  estimate and the divisor counts are proved on paper.

## Build

Use Lean 4.38.0-rc2 with Mathlib `3b556f8`. From this directory the
first command prepares the dependencies and runs the entire build
including the audit. The second repeats just the audit.

```sh
./build.sh
./build.sh Audit
```

The script uses the [prime-orders snapshot](../../submitted-lean/prime-orders/)
as its Lake environment. It obtains Mathlib from the cache and runs
the snapshot's preparation script, including the compatibility patches
in its dependency checkout. It does not edit the snapshot sources.
[Audit.lean](Audit.lean) checks eleven statements and prints their
axioms and the definitions of the inputs and counts. The audit reports
only `propext`, `Classical.choice` and `Quot.sound`.

## Finite check

Run the following with Python 3.8 or later and NumPy, with assertions
enabled.

```sh
python3 check_tiles.py
```

The script builds the Paley matrix and the two Walsh operations from
the formula in Lemma 3. It checks every entry, the full row Gram,
the partitions and each cell product in signed 64-bit integer
arithmetic. The output orders are 20, 68, 164, 292, 356, 388, 548,
772 and 1028.
