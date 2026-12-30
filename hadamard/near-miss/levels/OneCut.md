# Repair from one cut at the upper endpoint

A cut on the row axis alone suffices to give a repair. The column
sums decide whether the repair is a rectangle or comes from the
Hall construction.

Let n = 4 + m with m = 4q and q >= 2. For a sign square X of
order n put A = XX^T - nI, B = X^T X - nI and E = ||A||_F^2.
Suppose that after signing rows, A is two across a cut R,T of
sizes 4,m and zero within each part. Then E = 32m. Exactly one
of the following holds, with distance measured in individual
entries in fixed labels.

1. A flip on R in a single column repairs X. The minimum distance
   is four.
2. The integer q is odd and flipping R on a set of q columns
   repairs X. The minimum distance is m.
3. The integer q is even and after signing columns B is also two
   across a cut of sizes 4,m and zero within each part. This is
   the [positive Hall case](Hall.md). Its minimum distance is ten
   at order twelve and either n or n+2 at larger orders.

## Scope of the cut hypothesis

Suppose E = 32m, the defect has rank two and a parity class of
size four occurs on either axis. Here parity means the parity of
the number of minus signs in a line. Transpose if necessary to
put the class on the row axis. The two defects have the same
squared norm by cyclicity of trace. They also have the same rank,
since X and X^T give inverse maps up to a factor n between the
kernels of B and A.

By the parity calculation in Farrell, Hexagon 2612.11970,
Section 3, row products across the classes are two modulo four.
The 8m ordered cross pairs already account for at least 32m in
E. Equality forces zero within each part of A and entries of
absolute value two across. In the order R,T write

    A = [ 0    2P  ]
        [ 2P^T 0   ].

The two block columns have disjoint row supports, so the rank is
twice the rank of P. The sign matrix P thus has rank one. Every
row is a signed copy of its first row, so signing the rows of X
in the two parts makes P all positive.

Conversely the positive cut has rank two, since its columns are
twice the indicators of the two nonempty complementary parts,
with both types present. Compare every row with a fixed row in R.
The dots within R are zero modulo four, including the self dot,
and those with T are two modulo four. Hence R is exactly the
parity class of the fixed row. Signing and transposition preserve
the set of distances to Hadamard matrices by applying the same
operation to the target.

## The column defect

Work in the positive row signing. Denote the indicator vectors by
r and t, and define the column sums and their two combinations by

    a = X^T r,    b = X^T t,    h = q-1,
    u = b-a,      v = q a-b.

Multiplying by XX^T = nI + 2(rt^T + tr^T) gives

    Xa = nr + 8t,           Xb = 2mr + nt,
    a.a = 4n,               b.b = mn,          a.b = 8m,
    Ba = 8b,                Bb = 2m a.

Substitution gives the following identities.

    Xu = 4h(r+t),           Xv = h(mr+4t),
    u.u = 16h^2,            v.v = 16q h^2,     u.v = 0,
    Bu = 8v,                Bv = 8q u.

They determine B. In fact the squared Frobenius norm of
2h^2 B - uv^T - vu^T is

    4h^4(32m) - 8h^2(v.Bu) + 2(u.u)(v.v) + 2(u.v)^2 = 0.

Write s = u/h and l = v/h. We have

    2B = s l^T + l s^T,     a = s+l,           b = q s+l,
    Xs = 4(r+t),            Xl = mr+4t,
    s.s = 16,               l.l = 4m.

The zero diagonal of B gives s_j l_j = 0 for each j. Hence each
nonzero entry of s or l equals the corresponding entry of a,
a sum of four signs. Sign the columns so that a is nonnegative.
This leaves A unchanged and multiplies each of the column sums
and combinations by the corresponding sign. The nonzero entries
of s and l are now two or four.

## The alternatives

The norm of s allows a single four or four twos. In the first
case Xs = 4(r+t) makes the indicated column constant positive.
Reversing it on R subtracts two from every mixed row product
and leaves products within either part unchanged. Any repair
must edit all rows of R or all rows of T, since an unchanged row
in each part would retain dot product two. Thus four is optimal.

Suppose s has four twos, with support C. Take i in C and j
outside C. Their column sums are 2(q+1) and 2l_j respectively,
and B_ij = l_j. The dot product of sign columns is congruent
modulo four to the sum of their column sums, since n is divisible
by four and each (X_ki-1)(X_kj-1) is divisible by four. As l_j
is even this gives

    l_j = 2(q+1) modulo four.

For even q every such l_j is two. The formula for B gives the
positive cut C against its complement. The [Hall converse](Hall.md#converse)
therefore recovers the form of Orrick, arXiv:math/0507515v4,
Section 3.5, equations (3.3) and (3.4), with the corner and wings
replaced. The repair and distances follow from [Distance](Distance.md),
[Lower](Lower.md), [Exception](Exception.md) and [Twelve](Twelve.md).

For odd q the nonzero entries of l are all four. Their support L
has size q since l.l = 4m. On L the small rows are positive because
a_j = 4, and every large row sums to one because Xl = mr+4t.
Thus the contribution of L to every mixed row product is one.
Reversing R times L gives orthogonal rows, as in the rectangle
criterion of Farrell, Hexagon 2612.11583, Section 5, Theorem 3.
The cost is 4q = m.

A repair in four edits would have to change each small row once
and leave T unchanged. In an edited column the sign of the edited
entry would have to agree with every entry on T to cancel all
mixed products involving its row. This is impossible since the
entries of b are 2q, four or zero, all less than m. For any
Hadamard target at distance d, Farrell, Hexagon 2612.11970,
Theorem 4.2 gives

    8d(n-d) <= 32m,    hence    (d-4)(m-d) <= 0.

We have d > 4, so d >= m. Undoing the column and row signs
preserves each rectangle of edits and completes the proof.

## Lean statements

[OneCutAudit.lean](OneCutAudit.lean) checks the rank and parity
reduction and the repair alternatives. The rank is taken over
the rationals. The statement `of_minority_four` allows the class
on either axis. Apply `classify_signed` to X or its transpose
according to that reduction. The converse for a positive row cut
is `Cut.rank_and_parity`. The predicate `atDistance` includes
attainment of the minimum. Run [extensions-audit.sh](extensions-audit.sh)
from the levels project to build and check the statements.
