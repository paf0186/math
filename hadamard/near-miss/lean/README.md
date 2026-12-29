# Distance from a Hadamard matrix

Changing one entry affects only the dot products involving its row.
In a fixed pair of rows, changing both signs in one column leaves
their product unchanged. Each column in the symmetric difference of
the two sets of changes therefore contributes at most two to the
absolute dot product.

## Statements

The namespace is `NearMiss`. For a square sign matrix X, `E X` sums
squared dot products over ordered pairs of distinct rows. The theorem
`E_eq_gramError` identifies this sum with the squared Frobenius norm of
`X * X.transpose - nI`. The diagonal vanishes because each row has
squared length n.

The comparison matrix Y has sign entries and satisfies
`Y * Y.transpose = nI`. The column identity is proved in
`IsHadamard.transpose_mul`. Let k_i count changes in row i and d be
their sum. The bounds in `NearMiss/Bounds.lean` hold for every such Y.

| Theorem | Conclusion |
| --- | --- |
| `abs_rowDot_le_symmDiff` | For distinct i and j, the absolute dot product is at most twice the size of the symmetric difference. |
| `abs_rowDot_le` | The same quantity is at most 2(k_i + k_j). |
| `absSum_le` | The sum of absolute dot products over ordered distinct pairs is at most 4(n-1)d. |
| `E_le`, `gramError_le` | The squared Gram error is at most 8(n-1)d^2. |

Each row occurs n minus one times in each position of an ordered pair.
This gives the absolute sum bound. Since k_i + k_j is at most d for
distinct rows, multiplying the absolute sum bound by 2d bounds the sum
of squares.

In `NearMiss/Invariance.lean`, `E_perm` and `minDist_perm` allow any
independent row and column permutations. Use the identity permutation
for either index to permute only the other. Permuting Y along with X
preserves their distance. The inverse permutations therefore give
equality of the entire sets of attainable distances. The theorem
`E_transpose` follows by cycling factors inside the trace of the
squared Gram matrix.

The integer infimum `minDist X` is a minimum whenever a Hadamard
matrix of order n exists, by `minDist_spec`. The theorem
`minDist_bounds` specializes both sum bounds under that hypothesis.
When there is no such matrix the distance set is empty and no minimum
is asserted.

## Two-sided distance bounds and the repair cutoff

[The proofs](../THEOREMS.md) give the stronger bounds and the precise
hypotheses of the recovery and obstruction results. The parity, support,
flip and separation lemmas are proved here. No theorem from a paper is
assumed. The names `HomogeneousGap` and `MarkFlip` refer to propositions
proved by `homogeneous_gap` and `mark_flip` in `NearMiss.Cutoff`.

## Build and audit

Use Lean v4.38.0-rc2 and Mathlib 3b556f815b813d7d43e156c4ffc2c07abb413ce0.
The real order corollary imports Young.Widths from the after-Young port
at 3e2ab58ec9c84f863113c6bb20b3acd8a6d0b4fb. From this directory use
these commands. The first script takes the path to a local git clone
containing that commit if the object is absent. It extracts just that
module from the commit and builds it here. The unchanged port emits
module migration and deprecated import warnings.

```sh
bash prepare-young.sh /path/to/clone/with/after-young
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Order.Int.ConditionallyCompleteOrder Mathlib.Data.Finset.SymmDiff \
  Mathlib.LinearAlgebra.Matrix.HadamardMatrix Mathlib.Algebra.Order.Ring.Int \
  Mathlib.Algebra.Order.Ring.Abs Mathlib.Tactic.Ring Mathlib.Tactic.Linarith \
  Mathlib.Data.Matrix.Block Mathlib.Tactic.Abel Mathlib.Data.Real.Star
bash audit.sh
```

The final statements are in [CutoffAudit.lean](CutoffAudit.lean).
The tensor result has a separate [MarkAudit.lean](MarkAudit.lean).
The build script runs all eight audits. The 118 axiom printouts
include repeated checks in the final file. Only `propext`,
`Classical.choice` and `Quot.sound` occur. These checks cover the
mathematical results. The experimental and exhaustive tables are
separate reproducible computations.
