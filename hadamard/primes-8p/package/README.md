# Prime orders from the signed construction

Under the dyadic nonvanishing hypothesis (G), the signed construction
gives a quaternary matrix of order four times the odd part of the
predecessor for almost every prime. One exceptional set suffices for
the prime orders. In particular the real multiplier is $32$ for the
full sample and $8$ for primes congruent to one modulo four.

* [Lean coverage](status.md) lists the formal statements, their
  inputs and the arguments on paper. [FinalAudit](Package/FinalAudit.lean)
  checks the endpoints and prints the definitions used in them.
* [Counting](counting.md) gives the odd integer and prime counts
  under (G) of Farrell 2612.11821, Section 1.
* [Transfers](transfers.md) gives the real cells, determinant signs,
  scaled transfer and table by valuation.
* [Integer count](integers.md) uses Young 2612.10047, Sections 8 to 11,
  without (G). The divisor estimate in that proof is an analytic input.
* [Quantitative bounds](quantitative.md) gives the exponent $3/16$
  for both exceptional sets under (G).
* [Notes for the writer](draft-notes.md) record the checks on the
  earlier two-square draft. Its text and Lean files are unchanged.
* [The signed lemma](../signed-lemma/README.md) gives the finite
  input to the cofactor argument.

## Reproducing the Lean checks

The package uses Lean 4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0` with the manifest and
compatibility patches from `submitted-lean/prime-orders`.
Use private checkouts of the following two sources.

1. The after-Young port at `6cc4b6b8849c652d30b47942ffa18b42e065cdc1`.
   Set `PORT` to the absolute path of its `hadamard/after-young`
   directory.
2. Juan Pablo Traverso Gianini,
   [The three squares theorem in Lean](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5),
   at `783ec66b0db2ff2acf75cc2cd22a9e69737411b5`. Set `THREE` to
   the absolute path of its repository root. The package imports
   `ThreeSquaresLib.Main` unchanged. The upstream challenge file is
   not part of this build.

Run these commands in this directory with the two variables set.

```sh
. ../../../tools/lean-env.sh
./prepare.sh "$PORT" "$THREE"
./audit.sh
```

The import script links the port's `Young` and `ButsonTowers`, the
frozen `OddPart`, `Eight`, `BV` and `PrimeOrders`, the existing draft
`Primes8p`, the sibling `Signed` sources and the stated three-square
library. The build writes dependencies and outputs in this package.
The command `./audit.sh Package/InputsAudit.lean` selects a single
audit. Each audit runs again with Lean after the build. Its full
output stays in `.lake/audits/`. The checker requires one report for
each axiom command and allows only `propext`, `Classical.choice` and
`Quot.sound`. After a full run compare the distinct reports with
the [saved results](Axioms.txt) as follows.

```sh
grep -hE "^'.*' (depends on axioms|does not depend on any axioms)" .lake/audits/Package.*Audit.lean.log | LC_ALL=C sort -u | diff -u Axioms.txt -
```

## Small checks

[The example script](check_package.py) checks the residue choices,
the determinant signs for primes $5,13,17$ and the labelled transfer
at both scales for primes $3,5,7,13,17$. Run it with
`OPENBLAS_NUM_THREADS=1 python3 check_package.py` and NumPy installed.
These checks use independently permuted and phased quaternary inputs.
The Lean proofs do not use the examples.

## Interface

In namespace `Young.SignedOrders`, [Hits](Package/Hits.lean) records
the allowed residues of the cofactor, a hit in a dyadic block, and
the two notions of density. `AtOddPart F P` includes the decomposition
of $P-1$ with positive exponent and odd cofactor satisfying $F$.
[Targets](Package/Targets.lean) records the valuation table.
`Row q` asserts $Q(q)$, $T(2q)$ and $H(2q)$ simultaneously.
[InputsAudit](Package/InputsAudit.lean) prints these definitions and
checks the imported theorems.
