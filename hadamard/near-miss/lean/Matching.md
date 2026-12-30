# Rectangle reversals and matching Gram errors

A rectangle reversal cannot lower the Gram error under the matching
hypotheses below. The reason is that any saving on a matched pair is
offset by the cost of changing other dot products across the same cut.

## Statements

Let X be a square sign matrix of order n >= 8. Suppose each row has at
most one other row with nonzero dot product, and that dot product has
absolute value 4. Make the same assumption on columns. These are
`RowMatching X` and `RowMatching X.transpose` in `NearMiss.Matching`.
Pairs may be absent, and the signs and partners may differ between
the row and column matchings.

For any row and column sets R and C, let Y be X with the entries on
R x C negated. The theorem `E_le_reverseRect` proves E(X) <= E(Y) for
the sum of squared dot products over ordered pairs of distinct rows.
The theorem `gramError_le_reverseRect` gives the same conclusion for
the squared Frobenius norm of the Gram matrix minus n times the identity.
Neither theorem assumes that X is a local minimum for single flips.

## Proof

Only pairs across the cut from R to its complement S can change.
By symmetry we can count just the pairs in R x S. Write r and s for
the sizes of R and S. The old contribution is at most 16 min(r,s).

If C has odd size, each new dot product across the cut is 2 modulo 4,
since it changes by twice an odd sum of signs. The new contribution
is at least 4rs, enough because max(r,s) >= 4. If R has odd size,
transpose X and use the column matching.

Now suppose R and C both have even size. The order is even because
the dot product of distinct rows is even and has the parity of n. Unless the cut
is empty on one side, r and s are therefore both at least 2.

Let a(i) count negatives in row i on C. For i in R and j in S the
change in the dot product is congruent modulo 8 to

```
4 (a(i) + a(j) - |C|/2).
```

Indeed, the number of disagreements on C is a(i) + a(j) minus twice
the number of common negatives. When the displayed change is zero
modulo 8, the square cannot decrease. Otherwise the old and new squares
sum to at least 16.

The latter pairs form two rectangles. Pair the rows of R with even a(i)
with the rows of S for which a(j) minus |C|/2 is odd. Pair the remaining
rows of R with the remaining rows of S. A rectangle of size x by y
contains at most min(x,y) matched pairs. Its area is at least twice
this bound unless x = y = 1. In that case the other rectangle has
dimensions r minus one and s minus one. Both dimensions are positive
and one is at least 3, so its area exceeds twice its smaller dimension
by at least one. Thus the combined area is at least twice the number
of matched pairs. The combined old and new contributions are at least
16 times this area, hence at least twice the old contribution.

## Audit

With the cached imports in the project README, run these commands from
the Lean project directory.

```sh
lake build NearMiss.Matching
lake env lean MatchingAudit.lean
```
