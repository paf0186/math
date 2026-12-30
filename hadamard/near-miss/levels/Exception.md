# When the Hall distance can be n-2

If a matrix with the two positive Hall cuts lies n-2 entries from
a Hadamard matrix, its order is twelve. Combined with [the lower
bound](Lower.md), this leaves only n and n+2 for the minimum at
larger orders.

Let d(X,H) = n-2. Call the small parts R and C, both of size four,
and put m = n-4. Use [the Hall form](Hall.md) and negate X,H
together if needed. On each axis the sum on the four small positions
of every line of X is two. The sum on the large positions is m/2
for a small line and two for a large line.

## Equality at an edit

Put u_i = sum over C of H_ic, and v_i = sum over its complement.
At an edited entry ic, [inequality (1)](Lower.md) gives

    X_ic u_i >= 2     for c outside C,
    X_ic v_i >= 2     for c in C.

Consequently the edits in each of the two parts of a row have a
common original sign within that part. All arguments work on the
transpose as well. If equality holds, every edited position jb
satisfies

    X_ic H_ib X_jb X_jc = -1.                               (1)

Indeed all d contributions to the second term in the expansion
of HB in [Lower.md](Lower.md) must attain their lower bound.

The numbers u_i are 0, +/-2 or +/-4. Their squares sum to 4n
by orthogonality of the four columns of H. Thus the number of
zeros is three times the number of rows with |u_i| = 4.
The same count holds for the column sums on R.

## Parity

The odd edit counts must be on the small rows. Otherwise every
large row changes and at most two edits lie in R. A column sum
on R in H could then be zero in at most two columns, because
it starts at two. By the preceding count, every such sum must
have absolute value two. If any column has changes in R, the
common sign condition forces exactly two positive entries there
to change. These involve two small rows with positive even edit
counts, exceeding the budget on R. Thus the small rows are
unchanged. A large row with a single edit would then require
its edited column to be constant on R, to remove the four mixed
dots. This contradicts the column sum two. With at least three
edits per large row the total exceeds n-2. By transposition the
odd columns are exactly C.

## Zero sums

Suppose neither axis has a zero sum. Then all short sums in H
have magnitude two. Any edit on the short part of a line changes
exactly two positive entries there. In particular, if a large
column c has any edits on R, two rows i and j in R change from
positive to negative at c. We have u_i = u_j = 2 by the edit
inequality. Hence both rows are unchanged on C, since changes
there would give sum -2.

Both edits at c have equality in the inequality. For every b in
C choose an edit lb, possible by parity. Using (1) for i and j
at lb gives H_ib = H_jb. Thus two rows of the small corner of X
are identical. This contradicts its form J-2I. Therefore no
large column has a change on R. Each small row now has an even
number of edits, a contradiction. At least one axis has a zero
sum. Transpose to take it to be the rows.

If u_i = 0 there is no change in a large column in row i.
The original sum two on C and the common sign condition force
a single edit of a positive entry in C. Hence i belongs to R.
There must be three such rows, by the count of zero sums.

These three edits use one column. Indeed the number of changed
large rows is at most (m-2)/2, since each costs at least two and
the small rows cost at least four. On every unchanged large row,
each of the singleton columns must be positive to cancel the
respective dot product. Distinct columns in C are orthogonal,
so agree on n/2 positions. At least two agreements occur on R
because each column has only one minus on R. There are therefore
at most m/2 agreements on the large rows, too few.

The common column now has sum -4 on R. Its three positive entries
changed and the negative entry cannot change by the common sign
condition. The transpose argument gives three zero column sums
and a row with u_i = -4. On each axis the short sums on the small
lines are thus 0,0,0,-4 in some order. Every large line has short
sum of magnitude two.

## Counting the remaining edits

A large column with changes on R would require two such changes,
as its short sum has magnitude two. Only one small row is available
because the three singleton rows are fixed on the large columns.
Thus neither wing changes. There are six corner changes, three
singletons and three in the row with short sum -4.

On the large rows u_i = 2. All remaining edits in the large
square change positive entries. If there are b of them in total,
the sum of u_i v_i on these rows is 4m-4b. On the small rows
the sum is -2m. Orthogonality between the two column sums gives
b = m/2. Thus m+2 = 6 + m/2, forcing m = 8.

[ExceptionAudit.lean](ExceptionAudit.lean) checks the equality
condition, the intermediate assertions in the common orientation,
the order restriction for either sign, and the distance alternatives
after arbitrary signed permutations.
