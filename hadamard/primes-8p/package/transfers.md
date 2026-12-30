# Quaternary transfers at an odd prime

The quaternary matrix at the odd part of the predecessor gives a
single table of prime orders. The smallest entry uses the determinant
of every cell of a real transfer. The largest entry uses the adjoint
in the scaled transfer.

Write $Q(v)$ for a square matrix of order $v$ over the fourth roots
of unity with row Gram $vI$, $H(v)$ for the real sign version and
$T(v)$ for a real Hadamard matrix with fixed row and column pairs
meeting in Hadamard cells of order two. Use these symbols also for
the corresponding existence statements. Write $F_s$ for the Walsh
matrix on the elementary abelian group of order $s$, with $F_1=(1)$.
All tensor products below multiply row Grams.

## Orientations

In the real representation send $z=a+ib$ to
$R(z)=\left(\begin{smallmatrix}a&-b\\b&a\end{smallmatrix}\right)$.
This respects products and takes conjugation to transposition. Expanding
each entry of a witness to $Q(v)$ into $R(z)F_2$ gives $T(2v)$ with
cell determinant $-2$. Exchanging the two columns of every pair makes
all determinants $+2$. Conversely a real Hadamard matrix with all
cells of determinant $-2$ has a unique expression by these four blocks,
since these are the four sign matrices of size two with that determinant.
Cancelling the block Walsh factors in the Gram identity recovers $Q(v)$.
This is the convention of Kline, Zenodo 24597897 v0.1.0, Section 2,
Definition 3 and the following paragraph.

## Halving the input

Let $r$ be a prime congruent to one modulo four. Then
$$
             Q((r-1)/2) \quad\Longrightarrow\quad Q(2r).
$$
We refine Lemma 3 of the draft, Section 3, lines 128 to 191. Use the
projective conference matrix $C$ of order $r+1$ with the paired form
of Young 2612.10047, Section 4.4. For completeness, take a nonsquare
$c$ and $L(x,y)=(cy,x)$. A fixed line would give an eigenvalue whose
square is $c$. On each orbit take representatives $v,Lv$ in that
order. With quadratic character $\chi$ put
$C_{ij}=\chi(\det(v_i,v_j))$. This is symmetric since $\chi(-1)=1$.
Its distinct rows are orthogonal because the two determinant forms
are independent, and the sum of the product over all vectors is
$r-1$ times the sum on the representatives. Each squared norm is $r$.
Between different orbits the block is
$$
 \begin{pmatrix}a&b\\b&-a\end{pmatrix}
$$
with $a,b$ signs, since $\det L=-c$ and
$\det(Lv,w)=-\det(v,Lw)$. On the same orbit the diagonal vanishes
and the off-diagonal signs agree.

Reserve one orbit as the extras. Write $\tau$ for the point involution.
Use the input to form a real Hadamard matrix $J$ of order $r-1$ with
all cell determinants $+2$. Identify its ordered row and column pairs
independently with the ordered ordinary orbits. Form the direct sum
$$
 C\oplus C\oplus\begin{pmatrix}J&I\\I&-J^t\end{pmatrix}.
$$
It has order $4r$ and row Gram $rI$. Number the two conference copies
and the two halves of the last matrix by $0,1$. Group each ordinary
conference row $(s,i)$ with row $(1-s,i)$ of the last matrix, and
each ordinary conference column $(s,i)$ with column $(s,i)$ of the
last matrix. Group extra row $(0,i)$ with $(1,\tau i)$, and extra
column $(0,i)$ with $(1,i)$. Apply $F_2$ to both axes in these groups.
The resulting row Gram is $4rI$. Let $d,t$ be the new row and column
bits and write $e=(-1)^d$, $f=(-1)^t$.

Order a final row pair as $(i,d),(\tau i,1-d)$ and a column pair as
$(j,t),(\tau j,t)$, with representatives $i,j$ first. Each ordinary
side stays fixed. The following cases account for all cells.

* On the same ordinary side the entry is $C_{ij}$ off the point
  diagonal and $ef$ on it. Thus distinct orbits give the displayed
  block above. A common orbit gives diagonal $ef,-ef$ with equal
  off-diagonal signs. Both determinants are $-2$.
* Across ordinary sides the entry is $ef$ times the entry of $J$ or
  $-J^t$. Its input cell has determinant $+2$ in both cases. The
  second row has the opposite $e$, while $f$ is fixed. This gives
  determinant $-2$ without any symmetry assumption on $J$.
* From ordinary rows to extras the conference cell has scalar $1$
  on side zero and $f$ on side one. From extra rows to ordinary
  columns on side zero it is unchanged. Toward side one its rows
  are exchanged and multiplied by $e,-e$, respectively. The exchange
  and the single relative sign change cancel in the determinant.
* On the extra square the off-diagonal signs agree. If that sign
  is $b$, the diagonal is $efb,-efb$, again giving determinant $-2$.

Every entry is a sign. Conversion by the orientation rule gives the
claimed quaternary order. No conclusion about a Williamson-type
matrix is used.

## Scales one and two

For an odd prime $P$ and $s=1,2$ we have
$$
          Q(s(P-1)) \quad\Longrightarrow\quad Q(4s^2P).
$$
At scale one this is Miyamoto (1991), Theorem 7, as stated in Kline,
Zenodo 24597897 v0.1.0, Section 1. We give a common proof by adapting
Farrell 2612.11821, Section 8, equation (8).

Put $a=P-1$ and let $J$ witness $Q(sa)$. Use the two ordinary sides
$A,B$ of $a$ points each and the two shared extras $e,f$. Each point
carries $s$ labels indexed by the group of $F_s$. On each side with
its extras take $s$ copies of $C\otimes F_s$, where $C$ is the
conference of order $P+1$ from Farrell 2612.11821, Section 8.
Each row sees every label of that side with its extras except all
labels of a single point. Each point is omitted by $s^2$ rows on
each side containing it.

On separate columns take
$$
 U=J\otimes I_s,\qquad V=I_{sa}\otimes F_s,\qquad
 Z=\begin{pmatrix}U&V\\ V^*&-U^*\end{pmatrix}.
$$
Here $JJ^*=J^*J=saI$. The two diagonal blocks of $ZZ^*$ are
$sPI$ and the upper right block is $UV-VU=0$. Each half has columns
$(z,h,i)$ labelled $(z,h+i)$, with $z$ an ordinary point of the
corresponding side. In a top row, $U$ ranges over all $z,h$ at
fixed $i$. The block $V$ ranges over all $i$ at fixed $z,h$ on the
opposite side. In a bottom row the two roles reverse. Thus the row
sees one copy of every label of its own ordinary side and one copy
of every label of exactly one opposite point. Each such point occurs
in $s^2$ rows of that half.

In the direct sum pair each ordinary omission with a row seeing
the opposite ordinary side and the omitted point. Match omissions
of $e$ to omissions of $f$ across the two sides in both directions.
All multiplicities agree. Paired rows have disjoint supports and
complementary label sets. Take their sums and differences. This keeps
all nonzero entries fourth roots, doubles the weight to $2sP$ and
leaves exactly one entry per label per row. Of the $2sP$ labels each
has $2s$ columns. An ordinary label has $s$ from the copies of the
conference and $s$ from $Z$, and an extra label has $s$ from each
side. Right multiplication by $F_{2s}$ within labels now fills each
entry by a fourth root and multiplies the Gram by $2s$. The order is
$2s^2(P+1)+2s^2a=4s^2P$, as required.

## The table

Let $P=2^jm+1$ be an odd prime with $m$ odd, and assume $Q(4m)$.
For $j\ge2$ the tensor factor $F_{2^{j-2}}$ gives $Q(P-1)$ and
hence $T(2(P-1))$. The transfers give the following simultaneous
conclusions. The last column uses the orientation rule.

| Valuation | Input | Transfer | Quaternary | Tiled real |
| --- | --- | --- | --- | --- |
| $j=1$ | $Q(2(P-1))$ | $s=2$ | $Q(16P)$ | $T(32P)$ |
| $j=2$ | $Q(P-1)$ | $s=1$ | $Q(4P)$ | $T(8P)$ |
| $j\ge3$ | $Q((P-1)/2)$ | halved input | $Q(2P)$ | $T(4P)$ |

The last input uses $F_{2^{j-3}}$ on $Q(4m)$. Doubling the final
quaternary matrix as needed gives $Q(4P)$ when $j\ge2$ and $Q(16P)$
in every row. In particular $H(8P)$ holds for $j\ge2$ and $H(32P)$
in all rows, with the same exceptions as for the odd part.
