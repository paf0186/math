# A stronger lower bound for the Hall distance

Under the hypotheses of [the Hall converse](Hall.md) the nearest
distance is one of n-2, n and n+2. In particular the lower endpoint
n-4 suggested in question 5 does not occur. The proof includes
order twelve without a census.

## A constraint on each changed entry

Write H for any Hadamard target and d for d(X,H). At every position
ic where X differs from H,

    2(n-d) <= X_ic (H B)_ic.                                  (1)

Indeed B = X^T X - nI and HH^T = nI give

    H B = n(X-H) + H (X-H)^T X.

After multiplication by X_ic the first term at ic is 2n. The
second is a sum of d terms of magnitude two. In particular, if
|B_jc| <= 2 for every j, and k_i entries change in row i, then

    2(n-d) <= score(i,c) + 4k_i,                              (2)

where score(i,c) = X_ic (XB)_ic = X_ic (AX)_ic. If B_jc is zero at
all positions j changed in row i, (1) gives 2(n-d) <= score(i,c).

## Excluding equality

Work in the Hall labels and put m = n-4. There is a common sign t
such that

    score(i,c) = t X_ic times m in the small corner,
    score(i,c) = t X_ic times 4 elsewhere.

Indeed each column sums to 2t on the four small rows. Its sum on
the large rows is mt/2 for a small column and 2t otherwise, by
the fields of the normalized block form. Now use AX.

Suppose d = m. At a differing entry the score is at most eight.
Changing it gives distance m-1 to H. The imported lower energy
bound gives 8(m-1) times 5, while the change formula gives the
energy 32m + 8(n-1-score). Comparison proves the assertion.

If k_i <= 2, every edit in row i has positive score by (2), since
the score cannot vanish. Thus each edited entry in that row has
the same sign t. As B is nonnegative, replacing X by H in XB
can only decrease its entry at ic after multiplication by X_ic
for an edited c. By (1), every such score is at least eight.
In particular each changed large row costs at least three edits.

By [the edit parities](Distance.md) the odd rows must be exactly
the four small rows. The alternative would require at least 3m
edits. If n > 12, each small row must have an edit in the small
corner. Otherwise all its edits are on large columns, where (1)
would force a score of at least eight because B vanishes among
those columns. A corner edit has score -m since m > 8. Thus
8 <= -m + 4k_i by (2). Summing over the four small rows exceeds
the entire budget m.

At order twelve, m = 8. If a small row i changes only at c,
then X_ic X_lc must equal one for each unchanged large row l to
make the two rows orthogonal. But

    2 sum over large l of X_ic X_lc = score(i,c) <= 8.

Thus at least two of the eight large rows have to change. This
costs at least six edits besides the four small rows, too many.
Without any single edit row, the odd small rows alone cost at
least twelve.

The lower bound n-4 and even parity from [Distance.md](Distance.md)
now give n-2. The explicit repair there costs n+2. Signing and
reordering both X and a target in the same way preserve equality
at every corresponding position and preserve the Hadamard property.
The inverse gives equality of the sets of attainable distances.

[LowerAudit.lean](LowerAudit.lean) checks (1), (2), the Hall scores,
the improved lower bound, signing invariance and the combined
statement after signed permutations, including the Hall converse.
