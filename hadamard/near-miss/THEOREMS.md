# Repair below the first rectangle obstruction

The row and column parity partitions determine how to find an improving
entry at small positive error. At the next boundary both partitions can be
homogeneous, and a matching of nonorthogonal pairs can prevent every
strictly improving rectangle reversal.

## Statements

For a square sign matrix X of order n let A = XX^T - nI, B = X^T X - nI.
Write E for the sum of the squares of all entries of A. This counts
ordered pairs of distinct rows. It is also the sum for B, by cyclicity
of trace. A rectangle reversal negates all entries in R x C for arbitrary
sets R and C. A step is strict if it decreases E.

1. For any Hadamard matrix H write k_i for the number of differing
   entries in row i and d for their sum. Then

       8d(n-d) <= E <= 8(nd+d^2-2 sum_i k_i^2) <= 8d(n+d-2).

   Consequently a lower bound for the distance to the nearest H, when
   there is one, is the least nonnegative integer r with
   8r(n+r-2) >= E. Equivalently for n >= 2, take the ceiling of
   (sqrt((n-2)^2+E/2) - (n-2))/2.

2. Suppose 4 divides n and n >= 16. If 0 < E < 16n, a unique Hadamard
   matrix lies within two entries. The only possibilities are E = 8(n-1)
   at distance one and E = 16(n-2) at distance two. Every maximal sequence
   of strict single flips reaches that matrix in at most two steps.
   In particular no prior existence hypothesis is required.

3. If n = 4q and there is a skew Hadamard matrix of order q >= 2, there
   is a sign matrix with E = 16n, nearest distance n and no improving
   rectangle. This includes n = 2^(t+3) for every nonnegative integer t.
   Thus the open cutoff in statement 2 is sharp uniformly, and at each
   of these orders from 16. We make no assertion of sharpness for every
   individual multiple of four. The obstruction allows equal-energy moves.

The proofs are formalized over the integers. The declarations
`Sharp.row_bounds`, `Sharp.bounds`, `Sharp.nearest`, `Cutoff.sharp_cutoff`,
`Cutoff.descent`, `family_obstruction` and `exists_obstruction` are in
namespace `NearMiss`. The conclusion `order_of_low_error` uses the real
order predicate `Young.H` and includes E = 0. The explicit distance
claims concern labelled matrices. Permuting and negating rows and
columns of all class representatives produces exactly the set over
which the minimum is taken.

## Distance bound

Write X = H + 2D, so D equals X on the changed positions and zero
elsewhere. Set U = DH^T, V = DX^T, T = DD^T. Expanding the square using
V = U + 2T gives

    A_ij^2 = 4(U_ij^2 + U_ji^2) + 8(V_ij V_ji - 2T_ij^2).

In the product V_ij V_ji there are k_i k_j sign terms, indexed by a
changed column p in row i and a changed column q in row j. Subtracting
2T_ij^2 negates precisely the terms for which both columns belong to
both change sets. Thus the parenthesis has absolute value at most
k_i k_j. On the diagonal it is exactly -k_i^2. Also
sum_j U_ij^2 = n k_i by H^T H = nI. Summing and using k_i^2 >= k_i
gives statement 1. At E = 0 the lower inequality gives distance at least
n between distinct Hadamard matrices, as in Kline, Hexagon 2612.04862,
Lemma 5.1. This proves uniqueness in statement 2 once existence is known.

## Support and an equality case

The parity and support arguments start from Henriksson, v1,
[doi:10.5281/zenodo.24491094](https://doi.org/10.5281/zenodo.24491094),
Lemmas 2.1, 2.3 and 3.1, Corollary 3.2 and Section 4. We give details
because the equality case matters. All these ingredients used here have
proofs in this project.

Call a row active if its row in A is nonzero. Use B for active columns.
Let a and b count active rows and columns. Each active row of A has
at least n/b nonzeros. Indeed let L contain the inactive columns of X
and put W = nI - LL^T. Then L^T L = nI and AL = 0 since AX = XB.
So W is symmetric, W^2 = nW, its diagonal is b, and AW = nA.
Cauchy-Schwarz on rows of W gives |W_ij| <= b. For a fixed row i of A,

    n |A_ij| <= b sum_k |A_ik|.

Sum over the support of this row and cancel its positive absolute sum.
The transpose gives the other degree bound.

Suppose both defects are homogeneous, meaning divisible by four
entrywise. Each active row contributes at least 16n/b to E. Thus
16na <= bE and 16nb <= aE. If 0 < E <= 16n, equality holds throughout,
a = b and each active row contributes exactly 16n/a.

Set z_ij = X_ij (AX)_ij. Flipping entry (i,j) changes E by
8(n-1-z_ij), by expanding the changed row correlations
(Mark, aiXiv 2611.03103, Lemma 3.1). If it improves, z_ij >= n,
so the absolute sum in row i of A is at least n. As 4|u| <= u^2
for u divisible by four, this row contributes at least 4n. Hence
a <= 4, whereas n <= b(a-1) <= 12 from the degree bound and zero
diagonal. For n >= 16 a homogeneous defect at E = 16n therefore
cannot improve by one flip.

## Singleton case

A useful version of Henriksson's Section 4, equations (1) to (3),
avoids normalizing the signs. For any matrix Y with both defects
homogeneous, use A, B and z for Y in this paragraph. At any fixed
entry (i,j), put z = z_ij, let R be the contribution of row i to
the squared error of A and C that of row j for B. As AY = YB,
R >= 4z and C >= 4z. For row vector v equal to row i of Y,
v B v^T = R since YBY^T = nA + A^2. The terms involving index j
contribute 2z to this scalar. Every remaining signed term u satisfies
4u <= u^2. Consequently

    E(Y) >= 2C + 4(R-2z) >= 16z.

For 4 dividing n, two different rows have dot product zero modulo
four if their negative counts have the same parity, and two modulo
four otherwise. The same holds for columns. If each partition has a
singleton, flip their intersection in X to get Y. Both partitions of
Y are homogeneous. Applying the preceding bound to the reverse flip,

    E(X) = E(Y) + 8(n-1-z) >= E(Y)/2 + 8(n-1).

Thus E(X) < 16n implies E(Y) < 16n+16. As 16 divides E(Y),
we have E(Y) <= 16n. A positive value would have to equal 16n,
and the reverse flip would improve it, contrary to the equality case.
So Y is Hadamard and E(X) = 8(n-1).

## Two exceptional rows

For 0 < E < 16n at least one partition is mixed by the support bound.
A minority of size k costs at least 8k(n-k) from the cross pairs.
For 3 <= k <= n/2 this is at least 24(n-3) > 16n when n >= 16.
The minority sizes on the two axes have the same parity, because
each is congruent to the total negative count modulo two. Apart from
the singleton case, we can transpose to put a minority of size two
on the row side. The column side is homogeneous or has a pair too.

A pair costs at least 16(n-2). Any excess costs at least another 32,
since the two symmetric entries would either go from zero to magnitude
at least four or from two to at least six. Thus all cross correlations
have magnitude two and all other off-diagonal ones vanish. In particular
E = 16(n-2).

Fix one exceptional row i and write z_j = z_ij. Then

    sum_j z_j = 4(n-2),       sum_j z_j^2 = 4n(n-2).

The first is the ii entry of AXX^T = nA + A^2. For the second use
(AX)(AX)^T = nA^2 + A^3 and the zero diagonal of A^3, since the
support of A is bipartite. If B is homogeneous, AX = XB gives

    sum_j |z_j| <= sum_jk |B_jk| <= E/4 = sum_j z_j.

All z_j are nonnegative, so their second moment forces some z_j >= n.
If B has a pair, |z_j| <= 4 outside that pair. Thus the two remaining
scores sum to at least zero. If neither is at least n then both have
magnitude at most n-1. This would give

    4n(n-2) <= 2(n-1)^2 + 16(n-2),

impossible for n >= 16. Thus some single flip improves in either case.
There are only two positive levels and no positive stall below 16n.
Every maximal strict path therefore ends at zero within two steps.
Statement 1 gives the exact distances, and separation gives uniqueness.

## Equality examples

[The construction](lean/Family.md) gives both defects equal to four
times a fixed-point-free involution. Each of the n/2 row pairs needs
at least two changes. The construction supplies a witness changing
exactly one entry per row. [The matching proof](lean/Matching.md)
shows that every rectangle reversal has nonnegative change, including
those with no restriction on size or rank. This proves statement 3.
In Henriksson's Remark 3.3 the doubled block example attains equality
in the support product, with nonzero dots of magnitude n. Here the
magnitude is four, so equality holds in the energy bound as well.

## The tensor examples of Mark

The repair in Mark, [aiXiv 2611.03103](https://aixiv.online/pdf/2611.03103),
Theorem 7.3, is optimal for every Hadamard factor B of order m.
Theorem 3.2 specifies the base matrix M by its negative-entry row
masks 84, 44, 30, 230, 133, 73, 111, 51. Number columns from zero.
The four disjoint pairs (0,2), (1,5), (3,7), (4,6) have absolute dot
products 4, 4, 4, 2. In M tensor B use the same column of B in both
members of each pair. The absolute dots are multiplied by m. Each
edit in a pair changes that dot by at most two. Thus any repair
requires at least (2+2+2+1)m changes for each of the m factor columns.
All pairs are disjoint, so the lower bound is 7m^2. This uses the
defect graph argument following Mark's Proposition 2.4. The witness
in Theorem 7.3 changes exactly 7m^2 entries, proving equality.

[Mark.lean](lean/NearMiss/Mark.lean) proves this lower bound and
checks the tensor witness, including the base dots and base distance
by `decide +kernel`. [MarkAudit.lean](lean/MarkAudit.lean) lists the
statements. Theorem 3.3 of the paper concerns one-entry and two-entry
moves. Optimality here concerns distance to an actual Hadamard matrix.
