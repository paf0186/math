# Equality for homogeneous defects

For a square sign matrix X of order n put A = XX^T - nI and
B = X^T X - nI. Write E for the sum of the squares of the entries
of A, counting both orders of each pair. Suppose every entry of
both defects is a multiple of four.

If n >= 12 and E = 16n, both A and B are four times signed perfect
matchings. Consequently every Hadamard matrix differs from X in at
least n entries, and no rectangle reversal strictly decreases E.
This implication does not need the hypothesis that four divides n.

## The active square

Let R and C be the sets of active rows and columns, those with a
nonzero row in A and B respectively. Write N(i) for the support of
row i of A. By Henriksson, Zenodo 24491094 v1, Lemma 3.1, each
active row has degree at least n/|C|. Each nonzero entry costs at
least 16, so E >= 16n |R|/|C|. Transposition exchanges the two
defects and preserves E. Hence equality holds on both sides,
|R| = |C| = a, every nonzero entry has magnitude four and every
active degree on either axis is s = n/a. This is the equality
calculation in the [near-miss proof](../THEOREMS.md#support-and-an-equality-case).
We use its Lean degree bound.

The following identity determines which supports can overlap. Put
M = X[:,C] X[:,C]^T and W = M - A. Thus W is nI minus the sum of
the outer products of the inactive columns. They are mutually
orthogonal of squared norm n. Hence W^2 = nW, W has diagonal a
and WA = nA, the last because AX = XB kills the inactive columns.
For j in N(i),

    A_ij W_jk = a A_ik                                      (1)

for all k. Indeed, sum the squared difference over k. This gives

    16 na - 2a n A_ij^2 + a^2 (16s) = 0.

Thus the support of row j of W is N(i). Two neighborhoods that meet
are equal. If i and j are adjacent then W_ij = 0 by (1) and the
zero diagonal of A, so M_ij = A_ij. If j and k belong to N(i)
then |W_jk| = a, so they cannot be adjacent. Hence |M_jk| = a,
and rows j and k agree up to a sign on C. A pair of active rows
without an edge or a common neighbor has M entry zero.

In particular, for every edge ij the sets N(i) and N(j) are disjoint
and have total size 2s. For any active k outside their union,
M_ik = M_jk = 0. The same argument on the column side partitions
C into neighborhoods of size s. On each of them any product
X_ic X_jc of two active rows is constant as c varies. This use of
proportional lines is related to Farrell, Hexagon 2612.11583,
Section 3, where the starting point is a minimum trade.

## Divisibility

For active i, j, k, with repeats allowed,

    4s divides a + M_ij + M_ik + M_jk,
    2s divides a + M_ij.

For the first assertion sum 1 + xy + xz + yz over C, with x,y,z the
three row signs. The summand is zero or four and is constant on
every column neighborhood. Put k = j for the second assertion.

Choose an edge ij. If a = 2s then 2s divides |M_ij| = 4, so
s <= 2 and n <= 8. Otherwise choose k outside N(i) and N(j).
The second divisibility gives 2s dividing a. If a <= 4s this
forces a = 4s. If a > 4s, take a neighbor l of k and choose m
outside N(i), N(j), N(k), N(l). The triple i,k,m has all three
M entries zero, so 4s divides a in this case too. Applying the
first divisibility to i,j,k now gives 4s dividing 4. Thus s = 1.

This proves the claim about both defects. An edge needs at least
two changes to become orthogonal, since each change alters its
dot product by at most two. Sum over disjoint edges. The rectangle
assertion follows from the imported matching theorem
[NearMiss.E_le_reverseRect](../../../submitted-lean/near-miss-threshold/NearMiss/Matching.lean).

## Order eight

The same argument leaves s = 1 or s = 2 with a = 4. In the second
case each defect graph on its active vertices is a complete
bipartite graph with parts of size two. It occurs in the example
of Mark, aiXiv 2611.03103, Proposition 2.4. Negate rows 0,1 on
columns 0,2 of the Sylvester matrix, numbering from zero. The
energy is 128. The disjoint row pairs (0,4) and (1,5) each need
two changes, and reversing the rectangle attains four. Thus the
dichotomy at larger orders fails here.
