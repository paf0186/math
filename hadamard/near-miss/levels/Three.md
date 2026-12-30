# Two parity minorities of size three

Let n > 12 be divisible by four. Suppose the two parity minorities
R and C each have size three and the energy attains their lower
bound 24(n-3). Then X has minimum distance three. Some change
in R by C leaves energy 16(n-2).

No rank or sign consistency of the nonzero defects is assumed.
At order twelve the conclusion fails, as shown by the distance
nine example in [the census](census/far.csv).

## Proof

Put m = n-3. Every pair in the same part on either axis is
orthogonal, and every cross pair has inner product of magnitude
two. This follows by equality in the [cut budget](Spectrum.md).
Write A and B for the two defects.

Label R by i,j,k. On three mutually orthogonal lines each pattern
of relative signs occurs n/4 times, by the counting argument in
[Spectrum.md](Spectrum.md). Thus all four patterns occur even
after dropping three positions. Choose p and q outside C with
the following relative signs on R.

| Column | ij | ik |
| --- | --- | --- |
| p | positive | positive |
| q | negative | negative |

For each l outside R, evaluate AX = XB at lp and lq, multiply
by X_ip and X_iq respectively, and add. The two contributions
from j cancel, as do those from k. Hence

    2 A_il = sum over c in C of X_lc z_c,
    z_c = B_cp X_ip + B_cq X_iq.

Each z_c is zero or has magnitude four. The left side has magnitude
four, so there are one or three nonzero coefficients. If there are
three, use the same pattern count on the columns C to choose l
outside R making all three terms have the same sign. This gives
magnitude twelve, a contradiction. Thus just one coefficient is
nonzero and for its index c the vector A_il on the large rows
is twice column c there, up to a common sign.

Let t_b = X_ib (AX)_ib. We have |t_c| = 2m, and |t_b| <= 2m for
all b by the triangle inequality. The first moment gives
sum_b t_b = 4m. Exactly half this sum lies on C, since expanding
X_ib (XB)_ib gives equal contributions from the two ends of every
cross pair and zero within either part. If t_c is negative, the
other two scores on C must therefore both be 2m.

In either case there is a score 2m in R by C. Changing that
entry gives energy 24m + 8(n-1-2m) = 16(n-2). Apply the
[recognition test](Boundary.md) to finish.

[ThreeAudit.lean](ThreeAudit.lean) checks both conclusions.
[CensusAudit.lean](CensusAudit.lean) checks the exact pattern count,
the number of nonzero coefficients and the counterexample at twelve.
The latter has energy 216, minorities of size three and minimum
distance nine. Every single flip increases its energy.
