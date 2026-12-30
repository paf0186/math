# Peak error in a repair by single flips

A matching stall can require a quadratic increase in Gram error
even on the best path to a Hadamard matrix. When a repair uses
just one edit per column, a path attaining the least possible peak
takes one column from each matched pair before taking the rest.

Let n >= 12 be divisible by four. For a sign square X of order n put

    A = XX^T - nI,    B = X^T X - nI,    E(X) = ||A||_F^2.

Suppose A and B are each four times a signed perfect matching.
Thus E(X) = 16n. Distance counts differing entries in fixed labels.
A path changes the sign of one entry at each step and may change
an entry more than once.

Every path from X to any Hadamard matrix reaches error at least
2n^2 + 32. If H is a Hadamard matrix at distance n from X, some
shortest path to H has peak exactly 2n^2 + 32. In that case the
nearest sign square of error strictly below 16n is n-2 edits away.

This applies in particular to the skew family of Farrell, Hexagon
2612.11970, Theorem 1.3 and Section 6. It answers the single-flip
version of [the question about escaping stalls](../../notes/repair-route.md#open-questions),
question 3. For a quadratic bound on the rise in error for a
different family, see Hadamard matrices and the art of getting
stuck, Hexagon 2612.04791, Sections 7 and 8.

## A lower bound at each distance

Let Y be any sign square at distance k from X. We claim

    E(Y) >= 16n + 8k(n-4-k).                                  (1)

We use the expansion in the proof of Farrell, Hexagon 2612.11970,
Theorem 4.2, keeping the defects of X. Write

    D = (Y-X)/2,      U = DX^T,      V = DY^T,      T = DD^T,
    M = YY^T - XX^T = 2(U+U^T) + 4T.

Let S_i be the edited columns in row i and k_i their number.
Then D agrees with Y on the edits and vanishes elsewhere.
Since V = U + 2T, for all i,j including i = j we have

    M_ij^2 = 4 U_ij^2 + 4 U_ji^2 + 8(V_ij V_ji - 2 T_ij^2).

The product V_ij V_ji sums Y_ip Y_jp Y_jr Y_ir over p in S_i
and r in S_j. The terms with both p and r in the intersection
sum to T_ij^2. Subtracting twice this sum reverses their signs,
so the parenthesis is at least -k_i k_j.

Use the Frobenius inner product and sum over ordered pairs. Since
X^T X = nI + B and the squared norm of D is k, we get

    ||M||_F^2 >= 8 ||U||_F^2 - 8k^2,
    ||U||_F^2 = nk + <D,DB>,
    2<A,M> = 8<D,AX+AD>.

Expanding the squared norm of A+M and using AX = XB now gives

    E(Y) - E(X) >= 8k(n-k) + 4<D,AY+YB>.

Each entry of AY and of YB is a sign times four. The last inner
product is therefore at least -8k, proving (1).

Each matched row pair needs at least two edits to make its dot
product zero, since each edit changes that product by two in
absolute value. Thus every target has distance at least n. On
any path to one, distance from X changes by one at each step, so
the path reaches k = n/2-2. At this distance (1) gives 2n^2 + 32.

Also any Y of error below 16n is within two edits of a Hadamard
matrix, by Farrell, Hexagon 2612.11970, Theorem 1.1 for positive
error and directly for zero error. The triangle inequality gives
d(X,Y) >= n-2.

## The edit counts of a nearest repair at distance n

Suppose d(X,H) = n with H Hadamard. Each matched row pair has
exactly two edits. The same holds for matched column pairs.
The edit counts of any two rows have the same parity. Indeed each
edit on either row changes their dot product by two modulo four,
and both the original and final products are divisible by four.
Thus either each row changes once, or every matched pair contains
one unchanged row and one row with two edits. The same alternatives
hold for columns.

Suppose both axes have even counts. Put m = n/2. There are m
unchanged rows, one per pair. Choose a changed column b. Its two
edits lie in distinct rows i,j. Write a for the other edited column
in row i and c for the other in row j.

On an unchanged row u we have

    X_i.X_u = 2(X_ia X_ua + X_ib X_ub),

since H_i.H_u = 0. The left side vanishes except at the mate of
i, where it is four in absolute value. Thus, multiplying column a
by the fixed sign -X_ia X_ib, it agrees with b on every unchanged
row except the mate of i. Likewise a signing of c agrees with b
except at the mate of j. These exceptions differ, since i and j
are both changed. The columns a and c must be distinct. Otherwise
the two signed columns would agree on a third unchanged row and
disagree on the mate of i.

Sum these three columns of H with the indicated signs. Their
orthogonality gives squared length 3n. On the unchanged rows
alone the squared length is

    9(m-2) + 2 = 9m-16 > 6m = 3n,

since m >= 6. This contradiction proves that on at least one
axis every line changes once.

## The path

Transpose both matrices if necessary so that every column changes
once. Transposition preserves distance, single flips and energy,
the last by the trace identity in Farrell, Hexagon 2612.11970,
Section 3.

Take any k columns from H, leaving the other columns as in X.
Two columns from H are orthogonal. A column from H and a column
left in X have dot product of absolute value two, since the latter
differs in one position from the corresponding column of H.
Two columns left in X contribute only when matched. Hence, with
p the number of matched pairs both left in X, the error is

    8k(n-k) + 32p.

Choose one column of each matched pair first, then their mates.
Each step flips exactly one entry. Up to k = n/2 we have
p = n/2-k, so the error equals the right side of (1). Its maximum
is 2n^2 + 32 at k = n/2-2. Thereafter p = 0 and the error is at
most 2n^2. At k = n-2 it is 16(n-2), strictly below 16n.
This proves both attainments.

## Lean statements

[PeakAudit.lean](PeakAudit.lean) checks (1), the bound for arbitrary
paths, the edit counts on one axis, the error at each stage and
the two attainments. In `stage_energy`, `remaining` counts both
columns of each untouched pair, so its cardinality is 2p. The
bounds in `path_lower` and `shortest_path` give equality for the
least peak. The statement `shortest_path_exact` gives the same
path bound together with the distance and exact error at step n-2.
Run [extensions-audit.sh](extensions-audit.sh) from the levels
project to build and check the statements.
