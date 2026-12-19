# Two pairs of reversal masks for Hadamard matrices of orders 20m and 28m

[Four-page draft](main.pdf) · [pdfLaTeX source](main.tex) · [Lean statements](../TwoPair.lean) · [Schumer, version 2](https://hexagonmath.org/2612.04079v2)

Take four complementary sign functions on a finite abelian group of order $m$. For one reflection $x\mapsto h-x$, write $r_i(x)=f_i(x)f_i(h-x)$. If $r_0=r_1$ and $r_2=r_3$, then both Hadamard orders $20m$ and $28m$ exist. These conditions are also necessary for each of the two **fixed** block constructions in the note. The theorem leaves existence of suitable inputs at a given length open.

The key observation comes from the even and odd labels of Schumer's coupled arrays in §9. Each incidence graph has two connected components. Within each component, one mask determines where to use the even parts and where to use the odd parts. The length-11 example satisfies the resulting condition even though no triple can share a mask after independent translations. Schumer's separate $3+1$ question for arrays of orders 40 and 56 remains open here.

## Check the proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
cd hadamard
lake exe cache get Mathlib.LinearAlgebra.Matrix.HadamardMatrix Mathlib.Tactic.Abel \
  Mathlib.Tactic.Ring Mathlib.Data.ZMod.Defs Mathlib.Algebra.BigOperators.Fin \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Algebra.Order.BigOperators.Group.Finset
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose TwoPair
```

Lean and Mathlib are pinned to v4.35.0. The cache step downloads prebuilt dependencies. The last command replays the project modules through Lean's kernel. [Audit.lean](../Audit.lean) prints the assumptions and conclusions, checks the example against the cyclic result, and lists the axioms. The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`.

| What to check | Where to look |
|---|---|
| Both orders, the cyclic corollary, and the converse | [TwoPair.lean](../TwoPair.lean) — `two_pair`, `cyclic`, `two_pair_iff` |
| Sign inputs, summed correlations, and the two mask equalities | [Sequences.lean](../TwoPair/Sequences.lean) — `Hyp`, `channel_total`, `cell_sign`, `cell_mask` |
| The row inner product before imposing complementarity | [Gram.lean](../TwoPair/Gram.lean) — `row_inner` |
| Exact integer matrices satisfying Mathlib's `Matrix.IsHadamard` | [Construction.lean](../TwoPair/Construction.lean) and [Converse.lean](../TwoPair/Converse.lean) |
| Which pairs occur and the finite identities in Lemma 2 | [Cover.lean](../TwoPair/Cover.lean), [Tables.lean](../TwoPair/Tables.lean) and [Check.lean](../TwoPair/Check.lean) |
| Strictness after independently translating the words | [Example.lean](../TwoPair/Example.lean) — `example_hyp`, `example_strict` |

The kernel checks every table identity by exact integer arithmetic. The [bound](../TwoPair/Bounds.lean) and [digit argument](../TwoPair/Injective.lean) justify checking 64 coefficients together. To compare the input data with [Schumer's JSON files](../TwoPair/data/README.md), run `python3 TwoPair/check_tables.py` in `hadamard`. It accepts an optional path to the original source ZIP. Python is independent of the Lean proof.

## Hexagon preparation

The [source](main.tex) is self-contained. Run `pdflatex main.tex` twice from this directory. Before deposit, the human contributors should review the draft and AI disclosure, replace the draft line with their names, provide their ORCID details, and choose a distribution license. The supplied attribution for Schumer's data should remain.

[Hexagon's source requirements](https://hexagonmath.org/about) call for pdfLaTeX and exclude code from the submission. Upload the reviewed TeX file separately. For a public proof link, first release the Lean files somewhere readers can access them, such as TauCeti, and cite that version in the formal verification paragraph.
