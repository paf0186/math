# Mixed parity at Gram error 16n

Suppose the order n is at least twelve and divisible by four. If a sign
matrix X has error 16n and a pair of rows or columns with dot product
two modulo four, a Hadamard matrix differs from X in exactly two
entries. The proof below includes order twelve and uses no census.

Write A = XX^T - nI and B = X^T X - nI. The error E is the sum of the
squares of the entries of either A or B. Use the parity partitions,
first moment and flip identity of the [near miss proof](../THEOREMS.md),
which cites Henriksson, doi:10.5281/zenodo.24491094, Lemmas 2.1, 2.3
and 3.1 and Section 4, and Mark, aiXiv 2611.03103, Lemma 3.1.

## The parity partition

Let m be the size of the smaller class on one axis. Its cross
correlations contribute at least 8m(n-m). Each unordered pair's
contribution in excess of the cross minimum is divisible by 32. This
follows by squaring a multiple of four within a class, or by squaring
a number two modulo four and subtracting four across the classes,
then doubling for the two orientations of the pair. Since E = 16n,
the minimum 8m(n-m) is divisible by 32. Thus m is even. If m is at
least four, its cost is at least 32(n-4) > 16n. The minority is
therefore empty or a pair.

Transpose if necessary so that the row minority S = {i,k} is a pair.
Its cross correlations have absolute value two. There is exactly one
additional unordered edge of magnitude four within a class. Indeed,
the cross minimum consumes 16(n-2) and leaves 32. A cross correlation
of magnitude six would cost 64 more. An edge within a class consumes
the whole excess. Use the same description on the column axis if it
is mixed.

## The moments

For a minority row i, let z_j = X_ij (AX)_ij and y_j = z_j/4. The
score z_j is a multiple of four, since it is a sum of n-2 signed twos
and possibly a signed four. Set w = A_ik. The first moment is

    sum_j y_j = n-2 + w^2/4.

For the second moment, expand (AX)(AX)^T = n A^2 + A^3. If w = 0,
the cubic term on the diagonal of row i has just the two orientations
of the additional edge within the majority. Their total is at least
-32. Thus

    sum_j y_j^2 >= n(n-2)/4 - 2.

If |w| = 4, the term is 2w sum_{l outside S} A_il A_kl. Each summand
w A_il A_kl is at least -16. Thus

    sum_j y_j^2 >= n(n-2)/4 + n - 2(n-2).

Equality in the latter bound forces A_kl = -(w/4) A_il for every
l outside S.

Suppose no score is at least n. Then y_j <= M = n/4-1. If B is
homogeneous, AX = XB and 4|u| <= u^2 for multiples of four give
sum_j |y_j| <= E/16 = n. This rules out |w| = 4 by the first moment.
For w = 0 the negative part of the first moment has sum of magnitudes
at most one. Hence |y_j| <= M, and sum_j y_j^2 <= Mn. This contradicts
the lower bound for w = 0.

## When both axes are mixed

Let T be the column minority and F the set of endpoints of the extra
column edge outside T. Thus F and T are disjoint and each has at most
two elements. Outside T, the bound from AX = XB gives |y_j| <= 1 for
j outside F and |y_j| <= 2 for j in F.

The parity of y_j makes the bound on the majority columns stronger.
For a sign v write b(v) = 1 if v = -1 and b(v) = 0 otherwise.
For a signed cross correlation u = 2 or -2, one has
u v = u - 4 b(v) modulo eight. Also the sign X_ij does not change a
multiple of four modulo eight, so

    y_j = C/4 + b(X_ij) + b(X_kj) - weight(j) mod 2,
    C = w + sum_{l outside S} A_il,

where C is a multiple of four and weight(j) counts negative signs in
column j. In particular there
is a sign e such that y_j is odd outside T exactly when X_ij X_kj = e,
with the condition reversed on T. There are (n+e w)/2 columns where
X_ij X_kj = e. If R counts the odd scores on T and O counts the odd
scores outside T, then O = (n+e w)/2 - 2 + R. Thus

    O <= n/2 + |w|/2 - 2 + R,
    sum_{j outside T} y_j <= O + 2|F|,
    sum_{j outside T} y_j^2 <= O + 4|F|.

The last two inequalities use |y_j| <= 1 except on F, where a nonzero
even score can have magnitude two. Since R <= 2 and |F| <= 2,
the first moment implies a nonnegative sum on T in both cases for w.
The two scores on T are therefore also bounded below by -M, and their
squares sum to at most 2M^2.

When w = 0, the total upper bound for the squares is
2M^2+n/2+8. Its difference from the lower bound, taken as lower minus
upper, is n^2/8-12, which is positive for n at least twelve.
When |w| = 4, the total upper bound is 2M^2+n/2+10. The corresponding
difference is n^2/8-n-8, positive for n at least sixteen.

## The remaining case at order twelve

Take |w| = 4 and n = 12. A score on T is at most two if even and
one if odd. Thus their sum is at most 4-R. The sum outside T is at
most 6+R+2|F|. The first moment is fourteen, so |F| = 2 and all
these bounds must be equalities. In particular all scores are
nonnegative, and each score on F is two.

The squares on T then sum to 8-3R. The squares outside T sum to at
most 14+R. The total is at least twenty-two by the second moment
bound. Hence R = 0, all scores on T are two and the second moment
bound is attained. Apply this conclusion to both minority rows.

Set e = w/4. The equality condition for the cubic term gives
A_kl = -e A_il outside S. Hence wherever X_ij X_kj = e, the two
scaled scores sum to two. There are eight such columns because
A_ik = 4e. They are disjoint from T and F, where both scores are two.
By nonnegativity the two rows together have score sum at least
8*2+4*4 = 32, whereas their first moments sum to 28. This contradiction
proves that an entry in a minority row has score at least twelve.
A row outside S has absolute scores at most eight by the row bound
from AX, so it cannot supply a score of twelve.

## Repair and verification

Flip the entry with z_j >= n obtained above. By the flip identity
the new error is E + 8(n-1-z_j), which is strictly below 16n and is
24 modulo 32. In particular it is positive. The threshold theorem for
orders at least twelve now applies. Of its two energy levels, only
8(n-1) is 24 modulo 32, so one more entry change reaches a Hadamard
matrix. The distance bound rules out distance zero or one at energy
16n.

The Lean statement is Levels.mixed_boundary in
[Levels/Mixed.lean](Levels/Mixed.lean), using the threshold theorem from
the unchanged [submitted snapshot](../../../submitted-lean/near-miss-threshold).
[MixedAudit.lean](MixedAudit.lean) prints the statement and its axioms.
