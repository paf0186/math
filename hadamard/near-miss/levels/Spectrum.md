# Energies between the two levels

Throughout, X is a sign matrix of order n divisible by four, with
n >= 12. Distances count entries in the original labels. We need no
assumption that a Hadamard matrix of the given order exists unless
we explicitly introduce one.

## Parity and distance

Let k be the smaller size of the two classes of rows according to
the parity of their numbers of negative entries. Then

    E >= 8k(n-k),     E = 8k(n-k) modulo 32.

In fact each unordered pair in different classes has dot product
2 modulo 4, so its square is at least 4 and congruent to 4 modulo
16. Each remaining dot product off the diagonal is a multiple of
four. Double the sum over pairs to obtain the assertions. They also
hold for columns by transposition.

Below 32(n-4), each minority has size at most three. Either size
has the parity of the total number of negative entries. Thus E is
0 modulo 32 for an even total and 24 modulo 32 for an odd total.
The total for a Hadamard matrix is even, so the parity of d(X,H)
is fixed for all Hadamard targets H.

For every H, if 16n < E < 32(n-4), then either

  * d(X,H) = 3 and E = 24(n-3) + 32j for j in {0,1,2,3}, or
  * d(X,H) >= n-3.

Indeed, for d = d(X,H) the imported bounds in
[NearMiss.Sharp.bounds](../../../submitted-lean/near-miss-threshold/NearMiss/Sharp.lean)
are

    8d(n-d) <= E <= 8d(n+d-2).

The upper bound excludes d <= 2. The lower excludes 4 <= d <= n-4.
For d = 3, combine the bounds with the odd congruence above.
In particular any further energy in the interval would require
large distance to every Hadamard matrix.

## All four values at distance three

Fix any Hadamard matrix H. Each of the four values occurs at distance
three from H, with minimum distance three. Retain only those below the
upper endpoint to get the list in the open interval. This keeps
j = 0,1 at order 12, j = 0,1,2 at order 16 and all four from order 20.

Choose distinct rows i,j,k. For columns p,q,r all distinct, change
the three positions ip,jq,kr. The new energy is

    24(n-1) + 16(a+b+c),

where a is the product at the corners of rows i,j and columns p,q,
b that of i,k and p,r, and c that of j,k and q,r. This follows
by expanding the three changes using the imported single entry
identity [NearMiss.Cutoff.mark_flip](../../../submitted-lean/near-miss-threshold/NearMiss/Flip.lean).

Prescribe the three signs independently. At p choose both relative
signs ij and ik positive. At q choose ji = a and jk positive.
At r choose ki = b and kj = c. Here ij at a column means the
product of the two entries in that column. Each request has n/4
choices, since summing (1 + u ij)(1 + v ik) over all columns
gives n by orthogonality for any signs u,v. Thus one can avoid
both previously used columns. The energy exceeds 16n, so at least
three edits are needed. The chosen three suffice.

## The same energies at large distance

Suppose X has signed matching row defect with entries of magnitude
four, E = 16n and a Hadamard witness H at distance n. Then some
single entry changes give the following two pairs.

| Energy after change | Minimum distance |
| --- | --- |
| 24n - 40 | n - 1 |
| 24n + 24 | n + 1 |

For each entry ic the score X_ic (AX)_ic is +4 or -4. The change
in E is 8(n-1) minus eight times the score. Every row has a negative
score somewhere, since the row sum of scores is 16. A negative
score raises the absolute dot product on its matching edge from
four to six. All other matching edges are unchanged. Disjointness
therefore requires at least n+1 edits, and going back via X to H
attains the bound. A change towards H must consequently have score
+4. It leaves distance n-1 by the triangle inequality and the
matching lower bound at X.

This applies in particular to the family of order 4q in the
[near-miss study](../THEOREMS.md) built from a skew Hadamard matrix
of order q >= 2. The argument for the displayed pairs needs only
n > 4. The first energy lies in the open interval for n >= 12 and
the second for n >= 20.

The general assertions and the specialization to the family are
listed in [SpectrumAudit.lean](SpectrumAudit.lean).
