# Two pairs of reversal masks for Hadamard matrices of orders 20m and 28m

**Patrick Farrell** · Standalone formalization accompanying the paper

The construction takes four complementary sign functions on a finite abelian group of size $m$. Under a common reflection $x\mapsto h-x$, the positions of sign changes must agree within the first pair and within the second. The pairs may disagree with each other. Both arrays yield Hadamard matrices. A border handles a constant off-peak sum of $-4$ and increases the length factor by one.

This directory is a frozen copy of the Lean files needed for the paper. The [entry point](TwoPair.lean) imports the proof and examples. The only external dependency specified in the Lake configuration is Mathlib. No file outside this directory in the repository is required.

## Verification

Install [Elan](https://github.com/leanprover/elan). From this directory, with Git and a POSIX shell, run

```sh
lake exe cache get $(sed -nE 's/^(public )?import (Mathlib\..*)/\2/p' TwoPair/*.lean | sort -u)
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose TwoPair
```

The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) pin Lean and Mathlib v4.35.0. The cache command downloads precompiled Mathlib dependencies. [Audit.lean](Audit.lean) prints the relevant definitions, theorem types and axioms. Each audited result uses only `propext`, `Classical.choice` and `Quot.sound`. The final command replays the project through the kernel. No native decision procedure is used.

| Paper | Lean declarations in namespace `TwoPair` |
|---|---|
| Theorem 1, both directions for the two fixed substitutions | [`two_pair`, `cyclic`, `two_pair_iff`](TwoPair.lean), [`Hyp`](TwoPair/Sequences.lean), [`HasHadamard`](TwoPair/Construction.lean) |
| Lemma 2 and the sign test | [`cert5`, `cert7`](TwoPair/Tables.lean), [`covers5`, `covers7`](TwoPair/Cover.lean), [packed certificate](TwoPair/Check.lean), [uniqueness of digits](TwoPair/Injective.lean) |
| Row inner products | [`row_inner`](TwoPair/Gram.lean), [`channel_total`](TwoPair/Sequences.lean) |
| Length 11 and translations | [`example_hyp`, `example_strict`](TwoPair/Example.lean) |
| Lemma 3, Theorem 4 and length 19 | [`sums_matched`, `multiplier_matched`](TwoPair/Sums.lean), [`Nineteen.exists_paired`, `Nineteen.no_common`, `Nineteen.no_triple`](TwoPair/Separation.lean) |
| Constant product obstruction and infinite family | [`Complementary.no_shared_of_constant`, `power_no_shared`](TwoPair/ConstantProduct.lean), [`power_input`](TwoPair/BaseInput.lean), [Golay doubling](TwoPair/Base.lean) |
| Theorem 5 and both parity checks | [`two_pair_border`](TwoPair/TableBorder.lean), [`BorderExample.test_even`, `BorderExample.test_odd`](TwoPair/BorderExample.lean) |

The constant product obstruction in Lean uses the binary autocorrelation equation. The paper gives a direct count of paired edges yielding the same obstruction. It excludes a single shared reflection. The two finite examples also exclude agreement of any three masks after independent translations.

## Independent checks and attribution

With Python 3.10 or later and its standard library, run

```sh
python3 TwoPair/check_tables.py
python3 check_examples.py
```

[check_tables.py](TwoPair/check_tables.py) compares the Lean table data with a direct conversion of the two original JSON files. An optional argument is a path to [Schumer's v2 source archive](https://hexagonmath.org/src/2612.04079v2). [check_examples.py](check_examples.py) uses unpacked integer weights, verifies the incidence matrices and coefficient identities, checks the examples and tests all row pairs of the eight resulting matrices.

The tables come from Austin Schumer, [*Hadamard matrices of order 6852*, §9](https://hexagonmath.org/2612.04079v2), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [provenance and changes](TwoPair/data/README.md). The data files are unmodified. The proof relabels the variables and encodes the cells. OpenAI Codex developed the argument, prepared this formalization and wrote the verification code under the contributor's direction.
