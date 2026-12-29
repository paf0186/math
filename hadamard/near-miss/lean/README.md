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

## Build and audit

The project pins Lean v4.38.0-rc2 and Mathlib 3b556f8. From this
directory, fetch the cached imports and run the checks with

```sh
lake exe cache get Mathlib.LinearAlgebra.Matrix.Trace \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Order.Int.ConditionallyCompleteOrder Mathlib.Data.Finset.SymmDiff \
  Mathlib.LinearAlgebra.Matrix.HadamardMatrix Mathlib.Algebra.Order.Ring.Int \
  Mathlib.Algebra.Order.Ring.Abs Mathlib.Tactic.Ring
lake build
lake env lean Audit.lean
```

The audit prints the definitions, then the statement and axioms of
each public theorem.
