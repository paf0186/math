# Hall distance at order twenty

Every sign matrix of order twenty with positive Hall cuts on both
axes has minimum distance 22. We can prove this without classifying
the Hadamard matrices of order twenty. The [general bounds](Exception.md)
leave 20 and 22, and the [repair](Distance.md) gives a target at 22.
We exclude a target H at distance 20 by counting the possible row
sums of H.

Let R and C be the four small rows and columns. Negate X and H together
if necessary, as in [Exception](Exception.md). In a row of X the sum
on C is 2. The sum on the other columns is B, equal to 8 on R and 2
elsewhere. The same statements hold on the transpose.

## Row statistics

For a row with k edits let u and v be the sums in H on C and its
complement. Both sums are even, with absolute values at most 4 and
16. Record the tuple

    (k, u^2, v^2, uv).

The sum over all rows is (20,80,320,0) by the budget and column
orthogonality. Each unchanged large row contributes (0,4,4,4).
The edit counts are odd on one part and even on the other by the
[parity argument](Distance.md).

Write x = 2-u and y = B-v. Each edit contributes twice the original
sign to one of these differences. Consequently

    |x| + |y| <= 2k,       x + y = 2k modulo 4.

The [edit bound](Lower.md) at distance 20 says that at each edit
in C the original sign times v is nonnegative. At each edit outside
C the original sign times u is nonnegative. Hence xv and yu are
nonnegative. When neither sum vanishes the edited signs are constant
within each part and the displayed inequality is an equality.

## Restrictions from the unchanged rows

Write m for the number of changed large rows. Suppose m <= 6.
There are at least ten unchanged large rows.

* If a small row changes only at c, then X has the same entry at c
  in that row and in every unchanged large row. This cancels the
  original cross dot of two. On the sixteen large rows a large
  column has nine plus signs and seven minus signs, and a small
  column has twelve plus signs and four minus signs. Thus c is
  small, its edited entry is positive, m >= 4 and u = 0.
* If a large row changes at exactly two columns c and b, the two
  original products with every unchanged large row must cancel.
  The columns therefore agree on all the unchanged large rows or
  disagree on all of them. Their dot on R is nonnegative because
  each has one minus there. Agreement would give a full dot of at
  least 10-6 = 4. Disagreement gives a dot at most 4+6-10 = 0,
  so equality holds, m = 6 and both columns are in the same part.
  If both were small, the sum of their two column sums on the
  large rows would be 16. The unchanged rows contribute zero and
  the changed rows at most 12. Thus both are large and u = 2.

## Finite check

The [checker](Levels/Twenty/Count.lean) takes a multiset of four
small row types and m changed large row types, allowing repetitions.
The target sum is (20,80,320,0) less the contribution of the 16-m
unchanged large rows. The [list of types](Levels/Twenty/Profiles.lean)
tries k from 0 through 20 and all even u and v in the indicated ranges.
It omits costs for which the remaining rows would exceed the budget
even at their minimum cost. It takes the earliest type present at
each step and continues on the suffix starting there. The theorem
`chooseRows_ok` proves this covers every admissible multiset.

Every check in [Checks.lean](Levels/Twenty/Checks.lean) returns false.
The following table shows how to apply them in order.

| Stage | Counts m checked | Restrictions used |
| --- | --- | --- |
| 0 | 16 | Odd large rows, hence every large row changes |
| 1 | 7, 8 | Odd small rows, at least two edits per changed large row |
| 2 | 6 | Both restrictions from the unchanged rows |
| 3 | 4 | At least four edits per changed large row, and the singleton restriction |
| 4 | 0, 1, 2 | At least three edits per small row and at most two edits outside C in any row |

After stage 0 the budget gives m <= 8. After stage 2 a double edit
on a large row is impossible, so m <= 4. Stage 3 gives m <= 3.
Now no small row can have just one edit, so the budget gives m <= 2.
Applying this last bound to the transpose gives at most two changed
large columns. Thus every row has at most two edits outside C.
In stage 4 we use the consequences |y| <= 4 and k <= 6. When v is
nonzero, the edits in C all have the same sign, so 2k <= |x|+4.
This finishes the exclusion.

[TwentyAudit.lean](TwentyAudit.lean) checks the exclusion, the attained
minimum and its transport to the original labels. The proof concerns
distance only. It supplies no count of equivalence classes.
