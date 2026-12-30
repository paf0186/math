# A signed width in Young's construction

The signed symmetry holds under the proposed three-square hypothesis.
Young's second matrix already has the required action, and all the
corrections can be added in pairs. This preserves the odd quotient of
the width by four.

## Statement

Use the parameters and packet assumption of Young 2612.10047, Sections
2.1 and 2.2, Theorem 2.1. Thus $B \ge 8$ is a common dyadic packet order
through length $4X$, $g=16^{6B}$, $G=64g$, $D=2gG$, $L=De$ with $e$
odd and positive, $w=QL\le 4X$ with $Q>0$ a multiple of $g$, and $u$
is odd and positive. Put
$$
 n=w-u,\quad v=L-u,\quad p=w-2u-1,\quad k=u+1=n-p.
$$
Assume $p$ prime, $\min(u,v)\ge8gG^2$, $L\ge100k$ and
$L\ge u\log^3 u$. Assume in addition
$k=r_1^2+r_2^2+r_4^2$ with $r_i$ nonnegative integers.
For sufficiently large $u$ there is an $R(2n,4d')$ with
$$
 d'\text{ odd},\qquad d'\ll B^2L^{14},
$$
whose matrix $W$ and labels admit signed permutations $D_r,D_c$ with
$$
 D_r W = W D_c, \qquad D_r^2=D_c^2=-I.
$$
The underlying column permutation carries each label to its mate
under a fixed-point-free involution $\tau$ of the $2n$ labels.

Here $R(t,b)$ means a weighing matrix of order $tb$ and weight $t$
whose row supports see each of $t$ column labels once, as in Young
2612.10047, Section 2. In particular, given $H(4r)$ and $d'B\le r$,
we obtain a real Hadamard matrix of order $8nr$ with cells
$\left(\begin{smallmatrix}a&b\\-b&a\end{smallmatrix}\right)$
in fixed row and column pairs. This gives a quaternary
Hadamard matrix of order $4nr$.

## Initial matrices and labels

Until the row pairing, the weight is $n$. Each row sees an $n$-set
of labels, its pattern. Write $J_0=L-2u$ for the size of $A_0$,
so $J_0+L=2v$. Use the two sides $A,A'$ and the $2u$ shared labels
$E$ of Young 2612.10047, Section 4.1. The ordinary groups on each
side have size $L$. Exchange corresponding labels of $A,A'$ and
exchange the members of each of the $u$ position pairs allocated to
$E$ in Section 4.2. This defines $\tau$. The exceptional labels are
$\Omega=A_0\cup A'_0\cup E$.

A signed permutation sends $e_i$ to $s_i e_{\pi i}$ with
$s_i\in\{1,-1\}$. We require $\pi^2=1$ and $s_{\pi i}=-s_i$.
The matrix condition then reads
$W_{\pi_r i,\pi_c j}=s_i t_j W_{ij}$ for the respective signs.
For any summand, adjoining an identical copy with all labels changed
by $\tau$ gives such an action by signed exchange of copies on both
axes. Direct sums preserve the action for a common $\tau$.

Take the $2d$ copies of the first matrix in Young 2612.10047,
Section 4.2, as $d$ such pairs. The skew matrices of Section 3,
Lemma 3.1, are unchanged. The two diagonal blocks of the first
matrix coincide since $-P^t=P$. The local omissions are whole
position pairs because of the order two Hadamard tensor factor.
Rows indexed by the two positions of a pair have the same omissions,
including their own pair. After interchanging sides, relabelling $E$
therefore preserves the omission set. If the identity supplies an
$E$ marker, it exchanges the two rows with those omissions. Thus the
pattern multiplicities are the same as with $2d$ original copies.

In Young 2612.10047, Section 4.3, use $r_3=0$ and the zero matrix of
order one. Lemma 4.1 and the bounds following it give odd $d\le L^4$
and the room for the shifts in Section 4.4. The two channel matrices
are now symmetric, so $V'=V$. The action follows from
$$
 W^{(2)}=\begin{pmatrix}U&V\\V&-U\end{pmatrix},\qquad
 K=\begin{pmatrix}0&I\\-I&0\end{pmatrix},\qquad
 KW^{(2)}=W^{(2)}(-K).
$$
The two halves use the same channel labelling, and this summand
contains no $E$ labels. No symmetry of $V$ itself is needed.
Its absolute support is symmetric by Section 4.4.

For later use consider a sparse entry returning to the missing
dense label, after identifying the sides. The $J$ term in Section
4.4 reverses the tag and cannot return. In the identity term only
$P_1$ remains, with the channel bit unchanged. Only coordinate one
can vary. Equality of the translated labels forces equality of the
offsets, and hence of that coordinate, by the shift bound in
Section 4.4. At a fixed label and fixed grid index the diagonal
entry of $P_1$ contributes for both bits or neither. Indeed each bit
has exactly one physical position carrying the label. The count is
even in every group, including group zero.

## Ordinary corrections

Identify each ordinary group with its mate. Use $f,f'$ as in Young
2612.10047, Sections 4.1 and 4.5. In $f(S,b)$ count a row
with pattern $((A\cup E)\setminus S)\cup\{b\}$ positively
and its complement negatively. Here $S$ is a $k$-subset of the
ordinary group and $b$ is a marker in its mate. Interchanging the
sides defines $f'$. The action gives $f=f'$. For
$N=\|f\|_1+\|f'\|_1\le 8dL$, each table has zero total at each
marker. The sum over markers has zero point degrees and even pair
degrees. By Section 4.5 the mixed matrix
$C_{xb}=\sum_{S\ni x}f(S,b)$ is symmetric with zero row and column
sums. Its diagonal is even by the return calculation and the factor
$2d$ on the first matrix.

Choose the same root $o$ on both sides. With $w_i=e_i-e_o$, zero
margins give
$$
 C=\sum_{i,j\ne o} C_{ij}w_iw_j^t.
$$
Use any ordering of the nonroot indices. Put $R_{ij}=C_{ij}$ above
the diagonal, $R_{ii}=C_{ii}/2$, and use zero below the diagonal.
Then $\sum R_{ij}(w_iw_j^t+w_jw_i^t)=C$. The coefficients here
are coordinates in the rooted basis.

Use $-R_{ij}$ copies with sign of the joint move in Young 2612.10047,
Section 6.4, part 1, with endpoints $(i,o)$ and $(j,o)$. Each move
contributes the rooted rectangle on the first side and its transpose
on the second when both tables use the same indexing. Its relabelled
mate interchanges the two tables with no sign change. Thus a pair
contributes the sum of the two rectangles on either side, including
twice the rectangle when $i=j$. Section 5.1 realizes either sign by
adding actual copies before they are paired.

The total absolute coefficient is at most $kN$ by summing the
contributions of each set to its $k$ incidences. Each joint move
sums to zero over markers as a vector on sets. The remaining table
on either side has norm $O(kN)$, and each marker now has zero
point degrees. Its sum over markers still has norm at most $N$,
zero point degrees and even pair degrees.

Apply Young 2612.10047, Lemma 5.1(i), at each marker on the first
side and use Section 6.4, part 2, to move the rectangles to one
marker. At that marker cancel the original sum with Lemma 5.1(ii)
and part 3. Each of these moves has zero change on the opposite
side, so its relabelled mate makes exactly the corresponding
correction there. The two costs are $O(k^2 kN)$ and $O(k^3 N)$.
As in Section 6.5, run the ordinary groups in parallel, padding
with the unchanged labelling. This uses $s=O(dL^4)$ pairs of
Section 6 copies. The exchanges are confined to ordinary groups
and preserve their label multiplicities by Section 6.3.

## Exceptional rows on one side

Write $A_*=A\setminus A_0$. An exceptional row contains all the
ordinary labels on one side and none on the other. Let $g_0$ count
the $v$-sets of $\Omega$ on the initial rows containing $A_*$.
Write $t=\sum_S g_0(S)$, $d_x=\sum_{S\ni x}g_0(S)$ and
$\rho S=\Omega\setminus\tau S$. Extend $\rho$ by linearity.
The opposite rows have counts $\tau g_0$. In the quotient
$e_T+e_{T^c}=0$ on full patterns from Young 2612.10047, Section 7.2,
orienting toward $A_*$ gives $g_0-\rho g_0$.

The following counts use only Young 2612.10047, Sections 4.2 and 4.4.
The first matrix has $L$ rows on this side of group zero per copy.
Each dense position is omitted $k$ times by the column weight,
and each opposite marker appears once. A shared marker restores
one of the omissions. The second matrix has $2dJ_0$ such rows.
Each dense label is omitted $2d$ times, and each sparse label
appears $2dk$ times, since all its sparse columns stay in the group.
The resulting count is $t=2d(L+J_0)$ and the degrees are as follows.

| Label | First matrix, all copies | Second matrix |
| --- | ---: | ---: |
| $x\in A_0$ | $2d(L-k)$ | $2d(J_0-1)$ |
| $x\in A'_0$ | $2d$ | $2dk$ |
| $x\in E$ | $2d(L-k+1)$ | $0$ |

In particular each degree is even and $d_x+d_{\tau x}=t$.
For a shared pair this uses $2(L-k+1)=L+J_0$.
Every pair count from the first matrix is even. In the second
matrix two distinct dense labels cannot both be omitted, so their
joint count is even by subtraction. Two distinct sparse labels
also have even joint count. Sum the even intersections of their
orthogonal columns in $V$, using distinct labels in every row.

Index the $v$ pairs by putting $A_0$ and one member of each shared
pair first. Modulo two only cross pairs can remain. Write $M_{ij}$
for the parity of the degree of the first member of pair $i$ with
the second member of pair $j$. On $A_0\times A'_0$, replace dense
presence by omission since each sparse total is even. This gives
the sparse incidence matrix by missing dense label. It is symmetric
because $|V|=|V|^t$ with identical labels on both axes. Its diagonal
vanishes by the return calculation. Its row sums vanish modulo two
since each missing label has $2d$ channels with $k$ leaves each.
The rows and columns from shared pairs vanish identically modulo two.

## Choice of representative

First subtract twice the sum of $t/2$ transversals of the label
pairs from $g_0$. For each pair independently use its first member
in $d_x/2$ of these slots and its second member in the remaining
slots. This is possible by the degree sum and nonnegativity.
Every transversal is fixed by $\rho$. The new vector has total
and point degrees zero, unchanged pair parities, and the same
difference under $1-\rho$.

Use a root $o$ among the pairs. Over the field with two elements,
the same rooted basis expresses $M$ as the sum, over $i<j$ away
from $o$ with $M_{ij}=1$, of $w_iw_j^t+w_jw_i^t$. For each such
term subtract $\Delta+\rho\Delta$, where
$$
 \Delta=\Delta_U(i,o;j',o')
$$
uses unprimed and primed notation for first and second members.
Here $U$ is any $v-2$ additional points avoiding the four endpoints.
There are $2v-4\ge v-2$ points to choose from. The rectangle of
Young 2612.10047, Section 5, has zero total and point degrees.
Its only nonzero pair degrees are the four cross terms of
$w_iw_j^t$. For a vector of zero total and point degrees, the
degree of a pair after complementation equals its original degree,
by inclusion and exclusion. Thus $\rho\Delta$ gives the transpose.
Each subtraction is fixed by $\rho$, so the resulting vector $g_1$
satisfies
$$
 (1-\rho)g_1=(1-\rho)g_0,\qquad
 \deg g_1=0,\qquad \operatorname{codeg}g_1\equiv0\pmod2,
 \qquad \|g_1\|_1\le 2t+8\binom{v-1}{2}.
$$
All subtractions in this paragraph only choose a representative
of a signed vector.

## Exceptional rows of the ordinary corrections

One can include the exceptional rows of all the Section 6 copies
in the preceding one-sided count. Indeed in Young 2612.10047,
Section 6.2, at fixed half and color, as the physical position runs
through group zero the marker runs through the whole group. The
omissions or leaves relative to the marker are independent of the
remaining channel index. Each pattern in that list therefore occurs
with multiplicity $b/4$, where $b=8B\operatorname{lcm}(L/2,L/2-u)$
is the common inner order of Section 6.1. This is even. The mate
has the same divisibility. The degree sum for the combined rows
also follows from the half counts after ordinary pairing, as in
Section 7.1.

Here is a way to use the orientation argument directly, so that
no channel multiplicity information has to pass through the
ordinary correction interface. Keep just the first copy of each
correction pair, with oriented exceptional vector $h$ and ordinary
tables $a_i$. Each $a_i$ has zero total at every marker and zero
point degrees after summing over markers. For a joint move this
follows from the opposite coefficients at its two markers and
the exchange of one leaf. For the remaining moves it follows
from the zero total and point degrees of each rectangle and
third difference.

Choose a fixed unprimed ordinary label $z$. For any exceptional
$x,y$, test a full pattern $T$ by the difference between the
indicator that it contains $z,x$ and the indicator that its
complement contains them. Also use the same test with $z,x,y$
for distinct $x,y$. Both tests are linear on the quotient.
On an ordinary pattern the exceptional memberships are constant
at fixed side. Each test is therefore an affine function of the
indicator of $z$. This indicator is constant, a function of the
marker alone, or one minus the indicator that the omitted set
contains $z$. The two zero conditions on $a_i$ make the sum of
each test on the ordinary tables zero.

All labels are on equally many columns in each Section 6 copy.
Thus the first test sums to zero on the full copy and the
second sums to an even integer, by Young 2612.10047, Section 7.1.
For the latter, modulo two the test expands into the constant,
the three single indicators and the three pair indicators.
The order is divisible by four, each point occurs in half the
rows and each pair occurs evenly by column orthogonality.
On the oriented exceptional vector the tests give exactly the
point and pair degrees of $h$. It follows that $h$ has zero
point degrees and even pair degrees. This argument applies to
the sum of the selected copies without a separate choice of
representative for any mate.

## Cancellation and width

The two members of a correction pair contribute $h-\rho h$
on the exceptional group. Indeed relabelling takes a pattern
$A_*\cup S$ to the opposite ordinary side with exceptional part
$\tau S$. Taking the complement to put it back on the chosen
side gives $-e_{\rho S}$. This is the source of the minus sign.
The ordinary counts are already balanced, so the total defect
is represented by $(1-\rho)(g_1+h)$.

Each unpaired Section 6 copy has at most $4bL$ exceptional rows,
so $\|h\|_1\le4bLs$. Since $b\ll BL^2$, $v\le L$ and
$s\ll dL^4$, we get $\|g_1+h\|_1\ll dBL^7$. Apply Young
2612.10047, Lemma 5.1(ii), on $\Omega$ to $-(g_1+h)$.
Its hypotheses hold since $v\ge3$ and $2v\ge v+3$. Adjoin
$A_*$ to the background of each difference. Section 7.2 realizes
it modulo balanced vectors with at most $16$ cycle units per
generator, using either sign by Section 5.1. Add the relabelled
mate of each unit. Their combined contribution is
$-(g_1+h)+\rho(g_1+h)$, as required. Only actual nonnegative
numbers of matrices have been used.

Write $t_c$ for the number of cycle units before adjoining mates.
It is $O(v^3dBL^7)=O(dBL^{10})$. Dividing the full order by $2n$
gives the width
$$
 4d+4bs+8Bt_c=4d',\qquad d'=d+bs+2Bt_c.
$$
Here one Section 6 copy has order $4nb$ and one Section 7 unit
has order $8nB$, by Young 2612.10047, Sections 6.2 and 7.2.
Thus both increments are divisible by eight, $d'$ is odd, and
$d'\ll d+dBL^6+dB^2 L^{10}\ll B^2L^{14}$.
In the frozen Lean interface the parameter called $b$ is one
quarter of the paper's $b$.

## Matching and filling

The unsigned row action sends a pattern $S$ to $\tau S$. As
$n$ is odd, no $n$-set is fixed by $\tau$. Complement commutes
with $\tau$. If $\tau S=S^c$, pair each row with its image.
Otherwise $S,S^c,\tau S,\tau S^c$ are distinct. Choose a
bijection of the first two row fibres, which have equal sizes
by balance, and transport it by the row action to the last two.
This is an equivariant perfect matching.

On each pair apply $F=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$
as in Young 2612.10047, Section 2. The supports are disjoint,
each label is now seen once, and the Gram doubles. The action
on a pair mapping to another pair, including itself, is a signed
permutation block $S$. Its new block is $FSF/2$, always a signed
permutation. Indeed $F/\sqrt2$ conjugates a sign change on one
coordinate to a swap up to sign and a swap to a sign change.
These generate the signed permutation group in dimension two.
Conjugation preserves the square of the action. This proves
the signed width assertion.

For padding use the $R(2n,B/2)$ of Young 2612.10047, Section 2.1,
and its relabelled mate. Their width is $B$. Solve
$i d'\equiv r\pmod{B/4}$ with $0\le i<B/4$ using oddness of
$d'$. If $d'B\le r$, then $4d'i\le r$, so
$4r=4d'i+Bj$ with $j\ge0$. Direct sums give signed width $4r$.
The sufficient inequality uses $B$ in place of the unsigned
$B/2$ in Farrell 2612.11821, Section 6. On the original grid and its extension
under (G), Sections 3, 6 and 9.1 give $L\le 2D R^{1/100}$ and
$B,D=R^{o(1)}$, so $d'B\ll R^{14/100+o(1)}<R<r$ for large $R$.
The separate grid under (NE) in Section 11.1 takes $Y'=R^\beta$
with $\max(\alpha,1/100)<\beta<1/14$. There $L\le 2D R^\beta$
and $d'B\ll R^{14\beta+o(1)}=o(R)$. Section 11.3 chooses the
filling prime separately.
The covering and counting arguments are outside this lemma.

Each label has $4r$ columns by column weights. Order each first
class arbitrarily and the mate by its image, changing column
signs so that the action on the pair of classes is a standard
rotation with identity blocks. These coordinate changes preserve
the label property and conjugate the column action. Right
multiplication by the same real Hadamard matrix of order $4r$
on both classes commutes with that rotation. It gives signs and
multiplies the row Gram by $4r$, as in Young 2612.10047, Section 2.
Put the row action in the same rotation convention by ordering and
signing each orbit. Each real cell then commutes with the standard
rotation, hence has the asserted form and determinant $+2$.

Finally send the displayed cell to $(a+ib)/(1+i)$. Its image is
a fourth root of unity. Before division the map is multiplicative
on these blocks and takes transpose to complex conjugation.
The real Gram is $8nr I$, so after division the complex Gram is
$4nr I$. This proves the stated quaternary consequence.

## Local calculations

The script `check_signed.py` uses exact integer arithmetic. Run it
with Python and NumPy. It checks the second matrix at $p=29$ and
$k=6$ for the three placements of the weight four factor. It also
checks both corrections on local group models with a symmetric
omission mask constant on pairs. The last column is the norm after
the two formal subtractions on the initial exceptional rows.

| Weight four factor | Odd ordinary mixed entries | Odd exceptional cross entries | Norm |
| --- | ---: | ---: | ---: |
| $P_1$ | 80 | 60 | 2184 |
| $P_2$ | 80 | 60 | 2184 |
| $P_4$ | 320 | 240 | 2856 |

The examples exercise nonzero parity corrections and the sign on
relabelling full patterns. They do not construct a skew matrix for
the omission mask or meet the packet sizes of Theorem 2.1.
