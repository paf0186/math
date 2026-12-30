# The Hall construction and its converse

Let n = 4 + 4q with q even and q >= 2. A sign matrix has the
positive Hall defect if, on each axis, the defect is +2 across a cut
of size 4 against 4q, and zero elsewhere.

The construction in question 5 gives every matrix with this defect
after a possible global negation and relabeling within the parts on
each axis. The construction leaves the large square D in place in
the resulting labels.

## Construction

Put P = J_4 - 2I. Label the large rows and columns by four fields
of size q on each axis. In Orrick, arXiv:math/0507515v4, Section 3.5,
equations (3.3) and (3.4), the normalized Hall corner is -P, the
upper wing uses four orthogonal templates w_j of squared length 4,
and the lower wing uses those templates with signs s = (1,-1,-1,-1).
The rows of -P multiply the j-th template by -2s_j. In each block
of D the row and column sums are 2 on matching fields and 0 on
different fields.

Replace the corner by P and both sets of wing templates by the
columns p_j of P, keeping D. The two Grams are unchanged within
each part. For the small part this follows from the orthogonality
of the corners and the four balanced templates. For the large
part the wings contribute 4 precisely for pairs in one field,
and the contribution of D stays the same. A mixed row dot product
between a small row i and a large row in field j is

    (P P^T)_ij + 2 P_ij = 4 [i = j] + 2 (1 - 2 [i = j]) = 2.

The transposed calculation gives the mixed column dots. This proves
the asserted defects. The squared Frobenius norm is 32(n - 4),
the value with parameter 4 in Mark, aiXiv:2611.03103v1, Theorem 2.1.
Mark's Proposition 2.4 gives a different rank-two pattern with
nonzero correlations of magnitude four.

## Converse

Write X in blocks C, F, G, D, in that order. The identity
(XX^T - nI)X = X(X^TX - nI) gives four equalities of sum vectors.
In the small by large block it equates each row sum of C with
each column sum of D. In the large by small block it equates each
column sum of C with each row sum of D. Summing over C shows that
both common values coincide, say a. The large by large block
equates each column sum of F with each row sum of G, say b.
The small by small block equates each column sum of G with each
row sum of F. Summing over F gives the common value qb.

The sum of the four small rows has coordinates a on small columns
and b on large columns. The sum of the large rows has coordinates
qb on small columns and a on large columns. The two sums have dot
product 8(4q) by the prescribed mixed dots and 2(4q)ab by their
coordinates. Thus ab = 4. Both a and b are sums of four signs
and hence even. This forces a = b = 2 or a = b = -2. Global
negation makes both +2.

Each row and column of C has just one minus. Relabel the small
columns so C = P. Each column of F and row of G has just one
minus. Its position gives the field of that column or row.
All four fields on each axis have size q. For example, in row i of
F the count of minuses is the size of column field i. Its sum is
qb = 2q, so the count is (4q - 2q)/2 = q.

For a large row in field j let v be the vector of its four sums
on the column fields of D. Its dot products with the small rows
give P v + 4 e_j = 2 1. Since P^2 = 4I, this forces v = 2 e_j.
Transposing gives the column sums of D on the row fields.

Restore the corner -P and Orrick's templates on those fields.
Same-part dot products on the row axis are preserved as in the
forward proof. Every mixed dot vanishes because -P times the
signed template s_j w_j is -2w_j and the field sums give +2w_j.
The restored matrix is therefore Hadamard in Orrick's exact block
form.

## Lean statements

`Levels.Hall.positive_defect_iff_orrick` gives the equivalence on
`NearMiss.Mat n` for arbitrary named four-element cuts. The
`OrrickWitness` contains the four fields on each axis, the large
block, and the restored matrix in the existing `NearMiss.IsHadamard`
predicate. `Levels.Hall.energy` gives the energy directly from the
two-cut predicate.

Build and audit from this directory after setting up the shared
Levels project.

    lake build +Levels.Hall
    lake env lean -j1 -DElab.async=false HallAudit.lean
