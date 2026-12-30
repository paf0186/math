# Restrictions on real Hadamard constructions at four times an odd integer

No nonempty proper even set of columns may have constant product.
This rules out keeping parts of a construction orthogonal on certain
blocks of columns, regardless of the choice of signs.

Write $N=4m$ with $m$ positive and odd. The reason is that the binary
matrix of minus signs after normalization must have rank $N-2$.
In particular, a nontrivial ordinary fill by Hadamard blocks must use
width two. At that width finding the labelled matrix is equivalent to
finding the Hadamard matrix itself.

The other restrictions depend on how the matrix is built. Some bound
the number of orders a method can reach and allow individual successes.
None of these results rules out an admissible order for every method.

Young [2612.10047, Theorem 1.1](https://hexagonmath.org/2612.10047v1)
bounds the exceptions to $H(8m)$ for $m\le X$ by
$O(X(\log\log X)^{-1+o(1)})$. Here $H(v)$ means existence of a real
Hadamard matrix of order $v$. Thus density $1/4$ among all integers
is equivalent to $H(4m)$ for almost all odd $m$, since the remaining
admissible orders above two are exactly the multiples of eight
(2612.10590, introduction). That would still allow exceptions.

The [checklist](#checklist) and [examples](#checks-on-six-constructions)
are at the end. Unqualified paper numbers are Hexagon identifiers.
EKLO means Egan, Kotsireas, London and O Cathain,
[arXiv:2610.27175v3](https://arxiv.org/abs/2610.27175v3).
Lean status refers to the stated obstruction in the cited sources.
"Paper" means I found no Lean proof there. I checked inventories and
available source statements, without rebuilding the proofs. Additional
deductions and checks in this note are informal.

## 1. Binary linear algebra

### 1.1. Products of columns and rows

In a real Hadamard matrix of order $N$ no nonempty proper even set of
columns has constant entrywise product. The same holds for rows.
This includes four columns when $N>4$. See Farrell
[2612.10590, Section 1, "A more general obstruction"](https://hexagonmath.org/2612.10590v1).
Lean status is paper.

Make the first row and column positive. Row negations have no effect on
an even product and column negations can only change its overall sign.
Let $B=(J-H)/2$ record the minus signs, where $J$ is all ones.
Every nonfirst column has $2m$ minus signs and two such distinct columns
share $m$. Over $\mathbb F_2$ this gives

$$
 B^T B=0\oplus(I_{N-1}+J_{N-1}),\qquad
 \ker B=\langle e_1,\mathbf1\rangle .
$$

Indeed the right block has kernel spanned by its all-ones vector, and
$B$ kills both displayed generators by normalization and row balance.
A constant product now has to be positive by the first row. Its indicator
is in the kernel, whose only even elements are $0,\mathbf1$. Conversely,
for a normalized sign matrix with even row weights in $B$, rank $N-2$
suffices for this product test, since those two generators already belong
to the kernel. Transpose for the row test.

Three consequences give tests on smaller parts of a proposed matrix.

* On any proper nonempty block of $4s$ columns, join two rows if their
  inner product there is nonzero. This graph must be connected. Otherwise
  separate a component from the rest. Every cross pair has distance $2s$
  on the block, so the products agree across the cut and hence everywhere
  (2612.10590, Section 1). This rules out summands that stay mutually
  orthogonal on that block. Width $2\bmod 4$ would give opposite products
  across the cut.
* A partial array of $q<N$ rows that extends without changing entries
  must, after normalization, have binary rank $q-1$. A dependence among
  the nonfirst rows gives a positive product. If needed include the first
  row to make the number even. This would violate the row test. Thus a
  closed quadruple (four rows with constant product) already present
  prevents completion. This recovers the odd-$m$ exclusion in
  [Orrick, arXiv:math/0507515, Proposition 3.1](https://arxiv.org/abs/math/0507515).
  For its role in switching see Orrick, Section 3.2 and Kline
  2612.07927, Section 1, "Setting the deficit".
* Partition the columns into pairs. Record a bit per pair and row for
  disagreement, then subtract the first bit row from every bit row over
  $\mathbb F_2$. The resulting $N$ by $2m$ matrix must have rank $2m-1$.
  A kernel vector selects pairs whose union has constant product. The
  full union works by row balance after normalization, and no other
  nonempty union can work. In a width-two fill these bits just say which
  of the two positions was used, up to flipping a whole bit column.
  This gives a test on positions before choosing signs.

### 1.2. Odd weight, the square multiplier and ordinary filling

A weighing matrix $W(v,t)$ has entries $0,\pm1$ and $WW^T=tI_v$.
In $R(t,b)$ the order is $tb$ and each row has one nonzero in each of
$t$ column classes. Each class has $b$ columns by counting nonzeros,
since $W^TW=tI$. For odd $t>1$, $R(t,b)$ is impossible at every
positive width. Modulo two, $W$ is invertible, but all the distinct class
indicators map to $\mathbf1$. This says nothing against odd weight
without those labels. See 2612.10590, Section 1. Lean status is paper.

Here is the exact implication for polynomial matrices. For odd $l>1$
and $s\ge1$, let $V(z)=\sum_{i=0}^{l-1}V_i z^i$ be square of size $s$,
each row of each coefficient having one sign and zeros elsewhere.
It cannot satisfy $VV^*=lI$, even modulo $z^l-1$, with
$V^*(z)=V(z^{-1})^T$. For the cyclic shift $C$ of order $l$,
$\sum C^i\otimes V_i$ would give $R(l,s)$, using the $l$ block columns
as classes. This excludes the alphabet-preserving multiplier
$w(z^l)V(z)$ on signed basis words. Two signs per coefficient row,
rectangular factors and a single complementary row do not meet these
hypotheses. See Farrell [2612.09452, Section 7.3, Theorem 7.3](https://hexagonmath.org/2612.09452v1).
Lean status is paper (Appendix A, item G).

Ordinary filling multiplies each class on the right by an $H(b)$.
Exactly one sign contributes to each entry and the Gram matrix scales
by $b$. For $tb=N$ and $t,b>1$, the only possibility is

$$
 b=2,\qquad t=2m,\qquad R(2m,2)\ \Longleftrightarrow\ H(4m).
$$

Indeed $t$ is even, so $4\nmid b$. Three orthogonal sign rows require
length divisible by four, since after normalizing one, the other two
realize all four sign pairs equally often (EKLO, Section 2). Hence $b=2$.
Conversely multiply consecutive column pairs of an $H(4m)$ by
$H_2/2$, where $H_2$ has rows $(1,1),(1,-1)$. Each pair becomes one
sign and one zero, and the weight halves. The cases $t=1$ or $b=1$
already require a full matrix. The product test also excludes $4\mid b$.
In any filled class the product is the product of a row of $H(b)$,
unchanged by the sign multiplying it. All these products agree because
distances are $b/2$, even. Section 1.1 forbids this proper class.

Keeping a prior pairing of rows imposes more. In the pairing of
2612.10589, Lemma 1, every cell formed by a row pair and a column pair
starts with exactly one sign. The two $H_2$ operations therefore give
a sign cell of product $+1$. Conversely, if every such cell of $H$
has product $+1$, it is an outer product of two sign vectors. Applying
$H_2$ on both sides and dividing by four recovers one sign in each
cell and a weighing matrix of weight $m$ by the Gram identity.
Thus the row partners had complementary labels. The paired bit rows
in Section 1.1 coincide, so just one per row pair must already give
rank $2m-1$ after subtraction. An ordinary width-two fill need not
retain such row pairs.

Young's construction in 2612.10047, Sections 1.1, 1.2, 2, 4, 6 and 7,
saves one doubling by matching complementary rows. Write $m=nr$ there.
Before pairing, rows of weight $n$ see half of $2n$ labels.
On complementary pairs, sum and difference
double the weight at unchanged order. Young's four-square block uses
$2d$ copies on the first side with $d$ odd. The initial order is
$2d(2w)+4ad=8nd$ since $w+a=2n$. To balance the counts of patterns
against their complements Young adds summands of order divisible by
$16n$. These preserve width $4\bmod8$. Width addition then gives
$R(2n,4r)$ to fill with $H(4r)$.
This yields $8m$. Halving the weight would require $R(n,4r)$, forbidden
for odd $n>1$. Halving the width gives $R(2n,2r)$, actually attained for
some prime $r\mid m$ at almost all odd targets by 2612.10590,
Theorem 1, but $H(2r)$ fails for odd $r>1$. The latter statement
concerns the fill alone.

For the rules see Young [2612.08633, Lemma 2.1](https://hexagonmath.org/2612.08633v1)
and 2612.09452, Lemma 2.1. Lean proves
[`Young.R.add` and `Young.R.fill`](../../submitted-lean/hadamard-orders-after-young/Young/Widths.lean)
and [`Young.Pairs.combine`](../../submitted-lean/hadamard-orders-after-young/Young/Pairing.lean).
The exclusion and width-two converse above are paper results.

### 1.3. Products of two weighing matrices

Suppose $m=nr$, $n>r$ odd, and $H=AB$ with square weighing factors
of weights $2n,2r$. Independent row and column permutations cannot put
$A$ into two nonempty diagonal blocks. Thus even an arbitrary last factor
cannot fill a paired witness that keeps the earlier summands separate.
Apply the same assertion to $H^T$ when the right factor is heavier.
See 2612.10590, Section 4.2, Proposition 9. Lean status is paper.
Equivalently the bipartite graph joining a row to its nonzero columns
is connected. Each component has equally many rows and columns by
regularity, so different components give square diagonal blocks.

Take a smaller block of order $b\le2nr$. The corresponding rows give
$H_0^T H_0=2n B_0^T B_0$. Each column of $B_0$ has weight
$s=b/(2n)\le r$, so meets at most $1+s(2r-1)$ columns including itself.
If $s$ is odd, columns of $H_0$ with equal products have inner product
$2\bmod4$. If $s$ is even, opposite products do, and both classes occur
by Section 1.1 on the selected rows. Choose a column in the larger class
in the first case and the smaller in the second. It must meet at least
$2nr$ columns in $B_0$, a contradiction. The same proof here also covers
$n=r>1$, since $1+r(2r-1)<2r^2$ then.

## 2. Rational forms, supports and exact compatibility

### 2.1. The weight of a small block

For a positive weight $k$, existence of a $W(c,k)$ with
$c\equiv2\pmod4$ requires

$$
 k=x^2+y^2\quad(x,y\in\mathbb Z),
 \qquad\text{equivalently}\qquad
 v_\ell(k)\text{ even for every prime }\ell\equiv3\pmod4.
$$

The rows give an isometry $I_c\simeq kI_c$ over the rationals.
The local Hasse invariants must agree. Since $\binom c2$ is odd,
$1=(k,k)_\ell^{\binom c2}=(k,-1)_\ell$ at every odd prime.
For $\ell\equiv3\pmod4$ this symbol is $(-1)^{v_\ell(k)}$.
Apply the two-square theorem. At odd $c$, determinants alone force $k$
to be a square since $\det(W)^2=k^c$. At $4\mid c$ the displayed
Hasse comparison imposes no such condition. See 2612.10590, Section 2
after Lemma 2, and Serre, *A Course in Arithmetic*, Chapters III and IV
(Hilbert symbol and quadratic forms). Lean status is paper.

This applies to the following ingredients.

* A real conference matrix of order $2m$ has weight $2m-1$, which
  must pass this test. Thus the real versions at orders 22 and 34
  fail on $21=3\cdot7$ and $33=3\cdot11$ (EKLO, Appendix B).
  A quaternary conference input need not pass this real test.
* In Young's notation $a=p+1\equiv2\pmod4$, $k=w-n+1$.
  The small block $V$ has order $2ad$ in 2612.10047, Section 4.
  Reducing that order to $ad$ with $d$ odd forces the test on $k$,
  regardless of the formula used for $V$. In particular $8\mid w$
  and $n\equiv3\pmod8$ give $k\equiv6\pmod8$, impossible since
  squares modulo eight are $0,1,4$. This residue is a condition on the
  cofactor $n$, not on every target $m=nr$. Under its other hypotheses
  2612.10590, Lemma 2 uses two positive squares and commuting matrices
  of square weights to remove the extra channel. The arithmetic test
  alone does not supply the large block or the fill.

### 2.2. The direct pairing and its holes

The following tests from 2612.10590, Section 6, are on paper. They concern
the construction of [2612.10589, Lemma 1](https://hexagonmath.org/2612.10589v1).
Take $p=m-k\equiv1\pmod4$ a prime power, $2\le k\le p+1$,
$u=k-1$, $a=p+1=2b$ and $w=a+2u$. Here $k$ is even, $b$ odd and
$4\mid w$. Section 6 assumes $p$ prime. The support arguments below
only need the displayed sizes and identities, so they also apply to
prime powers as in 2612.10589. With a symmetric conference matrix
$C$ of order $a$,
one needs $V,V'$ of type $W(a,k)$ and $P$ of type $W(w,m-1)$.
The requirements are

$$
 C(V')^T=VC,\qquad |V'|=|V|^T=Z_A,\qquad
 \mathbf1_{P=0}=Z_A\oplus Z_E .
$$

Here absolute values and zero indicators are entrywise, $Z_E$ has
order $2u$ and diagonal ones, and the rows of $J-Z_E+I$ must pair
bijectively with complements of rows of its transpose. These conditions
allow exact complementary pairing. Section 2.1 restricts $k$.
Even when it passes, the holes in $P$ can rule out this construction.

Circulant holes. If the zero indicator of any weighing matrix of
order divisible by four has a diagonal summand $D_b\otimes J_2$,
where $b$ is odd and $(D_b)_{ij}=\mathbf1_{j-i\in D}$, put
$D(z)=\sum_{j\in D}z^j$. In $\mathbb F_2[z]/(z^b-1)$ there must be a
$\pi$ supported off $D$ satisfying

$$
 \pi D^*+\pi^*D=DD^*+(|D|\bmod2), \qquad z^*=z^{-1}.
$$

Choose a row from each pair and record the parity of its minus signs
in each column pair. Sum the disagreement counts for each fixed row
offset. Outside terms occur twice and the internal parities, summed
in coordinates relative to each row, give $\pi$. Half the common
support gives the right side at nonzero offsets. For an interval
$D=[0,s)$ of positive even size this forces
$F=\pi+z^{s-1}\pi^*+D$ to satisfy $DF=0$. Multiplication by $1+z$
makes $F$ periodic with period $\gcd(s,b)$, so its ones throughout
the interval force all ones. At the unique fixed point of
$j\mapsto s-1-j$ the two $\pi$ terms cancel and the interval is absent.
Thus consecutive equal Golay supports in the reflection construction
can supply $V,V'$ but cannot supply $P$ (Sections 6.2 and 6.3,
Propositions 12 and 13).

Gap four. For $k=4$ the six exceptional rows of $P$ have two signs
each inside $E$, likewise for columns. Different rows meet evenly there,
since outside they overlap on all $a$ positions. Hence their internal
supports are three disjoint two-by-two squares. One row from each would
give three orthogonal sign rows of length $a\equiv2\pmod4$, impossible
(Section 6.3 after Proposition 13). This does not require circulant holes.

Doubled supports. For a binary square matrix $U$ with even common
row and column sum $t$, some signing $P$ of $U\otimes J_2$ has both
Gram matrices zero modulo four exactly when

$$
 \Pi U^T+U\Pi^T=UU^T,\qquad
 \Lambda U+U^T\Lambda^T=U^TU
$$

are soluble over $\mathbb F_2$ on the supports of $U,U^T$, respectively.
The same counts give necessity. For sufficiency use
$(1,(-1)^{\Lambda_{ji}})^T(1,(-1)^{\Pi_{ij}})$ at each occupied cell
(Section 6.4, Lemma 14). A particular signing may have higher rank
in some cells.

If all occupied two-by-two cells have rank one, put
$L=I\otimes H_2$, $T=LPL/4$, $M=|T|$. There is one sign per occupied
cell in $T$. Exactness requires $TT^T=T^TT=(t/2)I$, since $L^2=2I$.
For $4\mid t$ this implies $MM^T=M^TM=0$ over $\mathbb F_2$.
Conversely those binary equalities give both Gram congruences for $P$
by $PP^T=2LTT^TL$ and its transpose. They do not certify exactness.

Proposition 15 excludes the following special case of that binary test.
Let $b=3c$ be odd, $D=\{3i\pm1:i\in I\}$ for a symmetric interval
$I$ of power-of-two length $2\le h<c$ in $\mathbb Z/c$.
Take $U=J_{b+u}-(D_b\oplus Z_0)$ of common sum $t$ divisible by four.
On the first $b$ points require each of the four submatrices of $M$
indexed by positions inside a cell to be circulant. Between these
points and the remaining $u$ use only position zero at the first end.
The preceding mask equation forces period three for
$\pi+\pi^*+D$ and its row counterpart. At a primitive cube root in
$\mathbb F_4$ the four circulants give a two-by-two matrix of total
sum zero with a nonzero row sum and a nonzero column sum. Binary
orthogonality forces rank one there, incompatible with those sums.
Changing signs alone cannot help.

### 2.3. Filling with a skew signed matching

For $m=nr$ odd, suppose $W=W(4nr,n)$ has $2n$ labels, $2r$ columns
each, no repeated label on a row support, and complementary row pairs.
Let $T$ be a skew signed permutation exchanging partners. Denote a label
block by $W_i$, set $K_{ij}=W_i^TTW_j$, and try
$A_i=W_iU_i+TW_iV_i$ with $U_i,V_i$ sign matrices of order $2r$.
Write $G_i=\binom{U_i}{V_i}$. This particular fill requires exactly

$$
 G_i^TG_i=4rI,\qquad U_i^TK_{ij}V_j=V_i^TK_{ij}U_j\quad(i\ne j).
$$

Indeed each entry is a sign by pairing. These are the diagonal and
off-diagonal column Gram equations, since $K_{ii}=0$ and $T^T=-T$.
The following cheaper rejections are from 2612.10590, Propositions 7
and 8 and Section 5, Proposition 10. Lean status is paper, with an
exhaustive integer computation for Proposition 10.

* For $r>1$ the common real commutant of all even closed products
  $K_{ij}K_{jk}\cdots K_{li}$ at each $i$ must contain a nonscalar
  matrix. Scalar commutant already for $K_{ij}K_{ij}^T$ suffices to
  reject. To see this, put $D_i=G_iG_i^T/(2r)-I$ and
  $F_{ij}=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\otimes K_{ij}$.
  Under the local equations $D_i$ is a symmetric orthogonal involution
  with zero diagonal. The global equations say $F$ maps the direct sum
  of the column spaces into its orthogonal complement. The dimensions
  agree and $F^2=n^2I$, so $D_iF_{ij}+F_{ij}D_j=0$. Following an even
  walk shows that every block of $D_i$ commutes with the closed product.
  If all are scalars times $I$, then $D_i$ exchanges halves up to sign,
  $V_i=\pm U_i$, and $H(2r)$ would be required. Passing the linear test
  still leaves the problem of finding the sign bases.
* At $n=r=3$ no choices work. Weight three splits into order-four
  conference blocks by counting intersections with one row. Their
  omitted label pairs form a cubic multigraph on six labels.
  Enumerating complementary matchings and signs up to block switches,
  then imposing the walk equations, parity, norms and transport between
  labels, leaves zero of 2,870,272 signed cases. See the
  [program and recorded output](../paired-widths/README.md).
  This only excludes this fill at these parameters.

## 3. Correlations and the number of attainable lengths

### 3.1. Reflected lags and binary Golay pairs

For $r$ sign words of length $a$, let $C(d)$ be their summed aperiodic
autocorrelation, summing products over pairs of positions $d$ apart
without wrapping and taking zero for $d\ge a$. If $0<b$, $2b\le a\le2s$
and $C(d)=0$ for $b\le d\le s$, then $4\mid ra$.

Indeed, if $D_d$ counts disagreements at lag $d$, then
$C(d)=r(a-d)-2D_d$. Modulo two each disagreement contributes the sum
of the two minus bits. The endpoints counted at $d$ and $a-d$ together
count each bit twice, so $D_d\equiv D_{a-d}\pmod2$. Thus

$$
 C(d)+C(a-d)\equiv ra\pmod4\qquad(0<d<a).
$$

Use the floor and ceiling of $a/2$, allowing the same lag twice.
This argument also gives $4\mid ra$ for any periodic complementary
family of length $a>1$, by folding aperiodic lags.

For three families with $r$ words each and lengths $a,b,c$, let $P$
sum their three aperiodic correlations. Suppose $0\le c\le b$, $b>0$,
$2b\le a\le2(b+c)$, $L=a+b+c$, and
$P(d)+P(L-d)=0$ for $0<d<L$. For $b\le d\le b+c$ the two shorter
terms vanish at $d$, and $L-d\ge a$. Apply the first result with
$s=b+c$. This proves the folded version without assuming that the
concatenated words are themselves aperiodically complementary.

Farrell 2612.09452, Appendix A, item G, reports both lemmas in Lean as
`Young.Mirror.obstruction` and `Young.Mirror.fold_obstruction`, marked
"not rerun". The [snapshot named by the paper](https://github.com/paf0186/math/tree/514cc34d7cf037eb1009772ab61e8814a96215ea/submitted-lean/hadamard-orders-after-young)
does not contain `ScalarMirror.lean`. Both lemmas have since been
proved again in Lean with the hypotheses stated above, in
[`after-young-restore/ScalarMirror.lean`](../../submitted-lean/hadamard-orders-after-young-v2/after-young-restore/ScalarMirror.lean)
of the snapshot for version 2 of the paper (2612.09452v2). Its audit
reports only `propext`, `Classical.choice` and `Quot.sound` for both.
These are separate from the three paper theorems of Section 7.

For instance, in 2612.09452, Section 7.4, $a=2b+c$ with $c\le b$.
If $c$ is odd, folding still requires four to divide the number of
rows per piece. Separately, the final polynomial array there takes
$r$ periodic rows of length $L$, $r$ a power of two, to order
$2^{r-1}L$ by doubling the block size with each added row. For $r\ge4$
this already costs a factor of eight. For $r=2$ the required length
is $L=2m$ and the periodic parity test allows it. The construction
uses periodic cancellation here, so an aperiodic restriction on how
the input is produced cannot simply be imposed on the final array.

A binary Golay pair of length $a>1$ therefore needs $2\mid a$.
No prime $\ell\equiv3\pmod4$ may divide $a$, even with even valuation.
In the Laurent identity $AA^*+BB^*=2a$ for its two sign
polynomials, reduce modulo such an $\ell\mid a$. At $z=1$ the first
nonzero term of a summand with order of vanishing $j$ in its original
polynomial has degree $2j$ and coefficient $(-1)^j$ times a nonzero
square. Unequal orders cannot cancel, and equal orders would make $-1$
a square. This argument uses the full polynomial identity. It does not
apply to periodic cancellation alone. See EKLO, Section 4, ingredient
table, [Eliahou, Kervaire and Saffari (1990)](https://doi.org/10.1016/0097-3165(90)90046-Y)
and [Jedwab and Parker, Theorem 4](https://www.sfu.ca/~jed/Papers/Jedwab%20Parker.%20Golay%20Complementary%20Arrays.%202007.pdf).
Lean status for the prime restriction is paper. In particular an odd
$T$-sequence length $m>1$ cannot come directly from a Golay pair of
length $m$, though lengths $2a+1$ in EKLO, Section 4, are unaffected.

For small inputs the arithmetic test can be strengthened. Through
length 105 only $2^i10^j26^k$ with nonnegative exponents occur
(EKLO, Section 4, ingredient table). See
[Borwein and Ferguson, Sections 1 to 5](https://doi.org/10.1090/S0025-5718-03-01576-X)
for exhaustive enumeration through 100 by solving the correlation
constraints up to equivalences. The positive family has a Lean proof
in [`ReviewGolay.golay_exists`](../../submitted-lean/hadamard-orders-after-young/Young/ReviewGolay.lean).
In the remaining range only 102 and
104 are even. The first has a factor three and the second is $4\cdot26$.
EKLO, Appendix B also reports exhaustive exclusions at 106, 116, 122,
130, 148 and 212 ([R8](https://github.com/HongSungbin1126/golay-106)
and [R10](https://doi.org/10.5281/zenodo.24572832)), explicitly marked
unrefereed. These are computational reports, not Lean proofs.

### 3.2. Prefixes and finite rules

A word of real unit vectors $y_t\in\mathbb R^r$ is complementary if
$\sum_{t=d}^{n-1}\langle y_t,y_{t-d}\rangle=0$ for $0<d<n$.
Expanding the square gives $\|\sum y_t\|^2=n$. Thus a family of
$r$ complementary sign rows qualifies by reading its columns divided
by $\sqrt r$. For a polynomial packet with coefficient rows of squared
norm two, use a fixed row index and divide by $\sqrt2$ (2612.09452,
Section 7). The first result below uses each lag. The second uses
only a quadratic identity. Both are
paper results by 2612.09452, Appendix A, item G.

One common word (2612.09452, Theorem 7.1). At most
$3r(1+\lfloor\log_2 X\rfloor)$ nonempty prefixes of one finite or
infinite word have this property up to length $X\ge1$. Include the
empty prefix. For consecutive good lengths $a<b$, dot the reversed
gap polynomial $\sum_{t=a}^{b-1}y_t z^{b-1-t}$ with $\sum y_tz^t$,
without inverting $z$. Subtraction of the two correlation identities
gives first nonzero degree $b-1$, coefficient $b-a$. For gaps in
$[D,2D)$ the endpoints are separated by at least $D$. Taking the
first $D$ shifts of each reversed gap therefore gives independent
vector polynomials, distinguished by those initial degrees. Their
degrees are at most $3D-3$. Divide the dimension $r(3D-2)$ by $D$
and sum over dyadic $D$. This rules out a dense set of lengths by
truncation at fixed dimension.

Finitely many independent rules (2612.09452, Theorem 7.2).
Take finitely many states, seeds and rules. In each state a reachable
object has a real vector $x$ of fixed finite dimension and integer
length $n\ge0$ with $h_s(x)=n$ for a fixed quadratic polynomial bounded
below on the whole vector space. Each rule accepts every independent
tuple from its listed states, including repetitions. The new vector
depends separately affinely on input vectors and the new length
separately affinely on input lengths. All finite derivations must
preserve the identities. Then for every $\epsilon>0$ only
$O_\epsilon(X^\epsilon)$ distinct lengths up to $X$ occur.

After separating bounded states and minimum inputs, the active length
maps have positive slopes. Freeze all but one input. On a strongly
connected component the resulting affine maps share compatible origins.
For the key step take a closed path of minimal affine image dimension.
Further closed paths followed by it act bijectively on that affine hull
and preserve the common zero set of quadratics vanishing on the image.
The infimum of $h_s$ there is fixed by the induced increasing length
maps. Transport this origin along paths. Separate affinity then factors
each centered recursive length as a product of centered internal
lengths times a factor from earlier components. Normalize by the least
nonzero absolute deviation. The factors are at least one, and induction
bounds the number of distinct factors by $O_\epsilon(X^\epsilon)$.
Omitting the factor $d=1$, the product $\prod_d(1-d^{-\sigma})^{-1}$
converges for every $\sigma>0$, giving the same bound for products.

Neither source of lengths can be an additive basis of fixed order.
Taking $h$ nonnegative summands up to $X$ gives at most the $h$th power of
the length count, which is $o(X)$ by taking $\epsilon<1/h$.
The same applies to a fixed finite union. This common consequence
does not identify the hypotheses. Choosing a fresh word for each length
evades the prefix argument. Demanding equal unbounded input lengths
or letting the length depend on more than the input lengths escapes
the rule theorem. Neither theorem rejects a single successful length.

## 4. Powers of two in products and the size of the source set

Kolpakov [2611.01381, Sections 3.1 to 3.3, Proposition 3.3 and Appendix C](https://hexagonmath.org/2611.01381v2)
normalizes a completed order to $a=N/4$, keeping any factors of two
in $a$. The following costs are the exponents $d$ in an output
$4\cdot2^d\prod a_i$.

| Operation on completed orders | Inputs | Extra exponent | Earlier source cited in 2611.01381, Section 3.2 |
|---|---:|---:|---|
| Agayan and Sarukhanyan | 2 | 1 | [de Launey (1993), Section 2](https://ajc.maths.uq.edu.au/pdf/7/ocr-ajc-v7-p123.pdf) |
| Craigen, Seberry and Zhang | 4 | 2 | [Product of four Hadamard matrices, Theorem 1](https://documents.uow.edu.au/~jennie/WEBPDF/168_1992.pdf) |
| de Launey | 12 | 7 | A product for twelve Hadamard matrices, Section 3 |
| Kronecker | 2 | 2 | $(4a)(4b)=16ab$, EKLO, Section 2 |
| Doubling | 1 | 1 | Tensor with $H_2$, EKLO, Section 2 |

For $k\ge1$ leaves used once each, repetitions allowed, the least
output is $2^{2+\lceil7(k-1)/11\rceil}\prod a_i$, with all doublings
available. A node of arity $s$ reduces the number of factors by $s-1$.
Each costs at least $7(s-1)/11$. To attain the ceiling write
$k-1=11q+r$, $0\le r<11$. Use $q$ twelve-input nodes,
$\lfloor r/3\rfloor$ four-input nodes and $r\bmod3$ binary nodes.
The remainder costs $2\lfloor r/3\rfloor+(r\bmod3)=\lceil7r/11\rceil$
for $r=0,\ldots,10$. Such a tree is obtained by repeatedly replacing
a leaf by the specified children.

Hence at $v_2(N)=j$ there are at most $1+\lfloor11(j-2)/7\rfloor$
leaves. At $j=2$ the output was already a seed. The exceptional
$H_2\otimes H_2$ gives $H(4)$, which is included as a seed.
Multiplying symmetric commuting Williamson quadruples of widths $u,v$
by the specific rule of 2611.01381, Proposition 3.1 and Appendix A.1
(Seberry and Yamada, Corollary 25), gives width $2uv$.
It forms disjoint blocks by sums and differences in the first
quadruple and substitutes the second. The resulting Gram sum is
$8uvI$, so the direct order is divisible by eight. Substituting
$T$-matrices of order $t$ into a Williamson-type construction gives
$4tw$ at width $w$, admissible for odd $t,w$ (EKLO, Section 4,
Cooper and Wallis). This operation uses structured inputs.

For a Kronecker product there is also a direct link to Section 1.1.
Choose two columns in each factor of order at least two. The four
tensor columns multiply to all ones. Hence if the order is $4\bmod8$
it must be four. The other formulas in EKLO, Section 4, recursive
constructions table, that always give a multiple of eight include
Craigen, Holzmann and Kharaghani's $8(x+y)$, Kamali and Kharaghani's
$8(gg_1+g_2)$, Miyamoto III and Seberry and Yamada's $8q$. Their
orders alone decide this test.

Under the additional assumption $1\in A\subseteq\mathbb N_{>0}$ and
$\#(A\cap[1,x])=O(x/\log(2x))$, the closure of $\{4a:a\in A\}$
under the five completed-order operations above gives $o(X)$ distinct
orders in $[X,\lambda X]$ for
every fixed $\lambda>1$ (2611.01381, Lemmas C.1 and C.2, Theorem C.3).
At fixed $j$ only boundedly many factors occur. With $k$ fixed, count
the largest factor using the hypothesis and sum reciprocals for the
others by partial summation. This gives
$O_{k,A,\lambda}(X(\log\log X)^{k-1}/\log X)$ products in the interval.
Orders divisible by $2^J$ contribute at most
$(\lambda-1)X/2^J+O(1)$. Let $J$ increase after taking the limit.
An almost-all result must therefore leave the stated rules or the
source hypothesis. Merely enlarging the seed set within that bound
cannot suffice. This proof needs neither complementary words nor
finitely many seeds.

Lean proves the arithmetic minimum (`least_product_cost`), tree bound
and density theorem. Realizing the minimum by `optimal_product_from_twelve`
assumes the twelve-input construction. The binary and four-input rules
are proved, as is the Williamson product of widths $u,v$ at $2uv$.
See 2611.01381, Appendix F and the
[proof inventory at 6e57f67](https://github.com/sashakolpakov/butson_towers/blob/6e57f674312be145bea45dc99ca57f6bf7a66183/formal/MULTIPLICATIVE_ORDERS_VERIFICATION.md).

A related restriction on prime inputs has a different proof. A fixed
finite set of gaps $k$ with $m-k$ prime or a prime power covers only
$o(X)$ targets up to $X$, by prime counting and the
$O(\sqrt X\log X)$ higher powers (2612.10590, Sections 6 and 7,
and 2612.10589, Section 5, paper). Even among prime targets $P$,
a bounded list $2^aP-r=lq^e$ cannot cover all primes, for
$0\le a\le B$, $1\le r,l\le B$, $q$ prime, $e\ge0$. For each $(a,r)$
force two different fresh odd primes above $B$ to divide the left side.
The Chinese remainder theorem gives a reduced progression for $P$,
then Dirichlet gives arbitrarily large prime witnesses. This latter
statement is [`Young.finiteTemplateObstruction`](../../submitted-lean/hadamard-orders-after-young/Young/Obstruction.lean)
in the 2612.09452 snapshot. A failure to cover all primes by itself
would not preclude density one.

## 5. The deficit of a partial matrix

Young's earlier construction ([arXiv:2612.12372v1, Lemma 2 and
Sections 2 and 3](https://arxiv.org/abs/2612.12372v1)) makes $th$
orthogonal sign rows of length $N$ from a square core $S$ and two
appended blocks $P_j\otimes v_j$. Here $P_j$ has $h$ orthogonal sign
rows of length $s_j\ge h$, the $v_j$ are orthogonal sign columns of
length $t$, and $Q_j=v_jv_j^T$. Write

$$
 SS^T=I_h\otimes M,\qquad M=NI_t-s_0Q_0-s_1Q_1,\qquad
 \delta=N-th=s_0+s_1 .
$$

For either direction, testing $M$ on $v_j/\sqrt t$ gives
$0\le N-ts_j\le\delta$. Also $\delta\ge2h$ gives
$\delta\ge2N/(t+2)$. The extra work is to force a contribution of
order $t^2$ to the first inequality.

### 5.1. Original blocks and their multiplicities

Kline [2612.07897, Theorem 1 and Section 2](https://hexagonmath.org/2612.07897v1)
gives $\delta\ge(t-2)^2$ in either of the following settings.

1. Young's residue branch has $g=2^k$, $K=g^2$, $v_2(m)<k/2$ and
   $M=dD_0^2+B_0Q_0^2+B_1Q_1^2+4K\sum l_\nu L_\nu^2$,
   where $D_j=Q_j-2I_t$, the $L_\nu$ are symmetric, all multiplicities
   are nonnegative integers and $d\equiv m\pmod{32K}$. Thus $d\ge1$.
   The $D_0$ term alone contributes at least $(t-2)^2$ on $v_0$.
   Young's explicit $B_0\ge K$ even gives $\delta\ge Kt^2$.
2. At odd $m$ discard the prescribed counts. Take $t=4P$,
   $s_0$ even, $v_i=f_i\otimes\mathbf1_P$ for Walsh columns of order
   four with $f_0=\mathbf1_4$, and $F_i=f_if_i^T$. Besides $D_0$ allow
   only $F_i\otimes U\pm F_j\otimes I$, $F_j\otimes(J-2I)$ and
   $F_j\otimes J$ in $S$, where $U$ is Young's symmetric Paley matrix
   with zero row sums. Overall signs, right signed permutations and left
   signed permutations preserving the line of $v_0$ are allowed.
   For a block $C$ the contribution $\|C^Tv_0\|^2/t$ is a square
   of a multiple of four except for $D_0$, which gives $(t-2)^2$.
   Since $N-ts_0\equiv4\pmod8$, every block row needs an odd number
   of $D_0$ blocks.

### 5.2. Changing the two lowest block types

Kline [2612.07927, Theorem 3 and Section 7](https://hexagonmath.org/2612.07927v1)
allows two arbitrary symmetric sign blocks $E,F$ in the following
Walsh and Paley algebra. Take $P\equiv1\pmod4$ prime, $t=4P$, the same
$v_j$, and $U_{xy}=\chi(y-x)$ for the quadratic character modulo $P$
with $\chi(0)=0$. At each offset $a\in\mathbb F_2^2$ the block is
$x_a I+y_a U+z_a(J-I)$ with $x_a=\pm1$ and exactly one of $y_a,z_a$
a sign, the other zero. For a power of two $g\ge256$ put $r=m\bmod g$
in $[0,g)$. Take positive integers $h,s_0,s_1$ with $s_j\ge h$ and
$th=N-s_0-s_1$. The theorem needs no parity hypothesis on $s_0$
and no construction of $S$. It requires

$$
 M\equiv r(EE^T-FF^T)\pmod g,\qquad M-(g-r)FF^T\succeq0 .
$$

Then $F$ has an eigenvalue of modulus at least $t-4$ on $v_0$ or $v_1$,
so $\delta\ge(g-r)(t-4)^2$. For $E=D_2$ or $D_3$ one even has
$F\in\{\pm Q_0,\pm Q_1\}$ and $\delta\ge(g-r)t^2$.

For the proof, Walsh transformation of the offsets gives modes
$(X-Z)I+YU+ZJ$. In their squares the $I,U$ coefficients are
$(X-Z)^2+PY^2$ and $2(X-Z)Y$ since $U^2=PI-J$ and $UJ=0$.
Compare the diagonal and the two types of off-diagonal entries.
The congruence forces the first coefficients to differ by $4\bmod(g/2)$
and the second to agree exactly since their difference is at most
$64$ in absolute value. Comparing the
constant directions of the two unused modes as well, parity and Parseval
force $Y_F=0$ and $Z_F$ concentrated at one of the two used modes
(Section 7, proof of Theorem 3). Testing positivity there gives the bound.

The link to Young is explicit (2612.07927, Section 7, "Young's
construction meets the hypotheses"). In Section 3 of arXiv:2612.12372,
$d\equiv r$, $B_0\equiv-r$, $B_1\equiv0\bmod g$, and $B_0\ge g-r$.
All remaining multiplicities are multiples of $g$. Reducing the sum of
squares gives the congruence for $E=D_0,F=Q_0$, and removing $g-r$
copies of $Q_0^2$ leaves a positive semidefinite sum. Thus the explicit
recipe satisfies both results when the prime and size conditions hold.
The two extensions have different assumptions. One frees the
multiplicities and fixes the list of blocks. The other fixes a
congruence and a positive semidefinite remainder but varies $E,F$.

In either proof, if $\delta\ge(t-c)^2$ for $c=2$ or $4$, then

$$
 2N\le\delta(t+2)\le\delta(\sqrt\delta+c+2)
 \le(\sqrt\delta+(c+2)/3)^3 .
$$

Thus the common bound is $(2N)^{2/3}-O(N^{1/3})$ before adding
rows. The error term matters. There is no such lower bound here for
the deficit of the largest possible array. Both deficit theorems are
paper results (2612.07897, Section 9 and 2612.07927, Section 7,
"Formal verification").

### 5.3. When adding rows is also impossible

Kline 2612.07897, Section 5 gives a separate maximality test. Assume
$S$ nonsingular, commuting with the projections onto
$\mathbb R^h\otimes v_j$, acting there as $2T_j$ with $T_j$ integral.
Put $\lambda_j=N-ts_j$. For both $j$ require $4\mid s_j$,
$\lambda_j/4$ odd and $h\lambda_j>s_j^2$. Then no orthogonal sign
row can be added. Its core would be $\sum a_j\otimes v_j$ with exactly
one coefficient $\pm1$ and the other zero per position. The equations
$T_ja_j=-P_jy_j/2$ for new tails $y_j$ have constant right side
modulo two by the row distances of $P_j$. Since
$T_jT_j^T=(\lambda_j/4)I$, $T_j$ is invertible modulo two and fixes
$\mathbf1$ there by the odd squared row norms. Thus one direction occupies all positions, forcing
$h\lambda_j=\|P_jy_j\|^2\le s_j^2$ by orthogonality.

For the specific arrays of 2612.07897, Sections 3 to 5 at sufficiently large
$N\equiv4\pmod8$, fixed $\epsilon>0$ and first prime
$P\ge N^{1/3}(\log N)^{-\epsilon}$, even deleting
$k\le P^{1/4}/4$ rows cannot allow $k+1$ mutually orthogonal
replacements (Theorem 3 and Section 6). Weil bounds force new rows
on the many unaffected Paley runs into the deleted span or a constant
case. Parity and maximality exclude the latter, and the restricted
Gram matrix still has full rank for $k+1$ replacements, contradicting
dimension $k$. Section 9 reports Lean proofs of the abstract maximality
criterion and a conditional exchange argument. Its application to
these arrays and the full quantitative theorem are on paper.

## 6. Classical arrays and character sums

### 6.1. Circulant and abelian blocks

Let $f_i$ be sign functions on the same finite abelian group $G$,
$s_i=\sum_x f_i(x)$ and $P(d)=\sum_{i,x} f_i(x)f_i(x+d)$.
Summing over $d$ gives $\sum s_i^2$. Weighting by a character $\chi$
gives $\sum_i|\widehat f_i(\chi)|^2$, where
$\widehat f_i(\chi)=\sum_x f_i(x)\chi(x)$. These follow by replacing
$x+d$ by an independent variable. Thus a proposed block must respect
the sum of squares at every frequency. Even one summand exceeding the
prescribed value rejects it. Testing all frequencies is equivalent to
testing all shifts by Fourier inversion.

Here are the targets for the indicated arrays in EKLO, Sections 2.1
and 3. The shift column is for $d\ne0$. At zero use the number of
functions times $|G|$. The last column is the principal character.

| Array and source | Functions | Group order | Required $P(d)$ | $\sum s_i^2$ |
|---|---:|---:|---|---:|
| Williamson or Goethals and Seidel (GS), Theorem 3 for GS | 4 | $m$ | $0$ | $4m$ |
| Legendre pair, Theorem 4 | 2 | $2m-1$ | $-2$ | $2$ |
| Four extra rows and columns, Theorem 5 | 4 | $m-1>0$ | $-4$ | $4$ |
| Coset border, Theorem 6 | 4 | $v=m-k+1$ | $-4(k-1)$ on $S$, $4$ outside | $4m$ |

In the first three cases all nonprincipal targets are $4m$.
For the last, $S<G$ has index $k>1$, so $k\mid v$. The targets are
$4(k-1)$ on nonprincipal characters trivial on $S$ and $4m$ on the
rest, by summing over $S$. The border equations of Theorem 6 are
additional requirements. The table tests the inputs for the displayed
recipes. It is not a classification of all possible borders.

Since $s_i\equiv |G|\pmod2$, the first row needs four odd sums, the
second two sums of modulus one, and the third absolute sums $2,0,0,0$
up to permutation. In the second row two copies of one word cannot work
for $m>1$ odd. Each cyclic autocorrelation is $2m-1\bmod4$, since
disagreements with a translate come in equal numbers of the two sign
changes. It cannot be $-1$. This is the periodic version of the
disagreement count in Section 3.1. Lean proves the four-word norm
and parity in [`TwoPair.Sums`](../../submitted-lean/two-pair-masks/TwoPair/Sums.lean).
The general table and the two-copy deduction are on paper.

### 6.2. Products of the four input words

For symmetric circulants in the first row, Williamson's product
theorem requires $p(x)=\prod_i f_i(x)=-p(0)$ for $x\ne0$.
See [Bright, arXiv:1711.07056, Theorem 1](https://arxiv.org/abs/1711.07056),
citing Williamson (1944). In the integral group ring put
$f_i=J-2A_i$ with $A_i$ the negative set and $J$ the group sum.
Symmetry makes the Gram equation $\sum f_i^2=4m[0]$, so

$$
 \sum A_i^2=m[0]+\left(\sum |A_i|-m\right)J .
$$

Modulo two the left side counts the negative sets at doubled indices.
Doubling is bijective and $m$ odd, so the parity at zero is opposite
to that everywhere else. Lean status is paper.

In fact no symmetric circulant Williamson quadruple exists for
$m=35,47,53,59$ (EKLO, Section 2.1,
[Djokovic (1993), order 35](https://doi.org/10.1016/0012-365X(93)90495-F)
and [Holzmann, Kharaghani and Tayfeh-Rezaie (2008), abstract](https://doi.org/10.1007/s10623-007-9163-5)).
These are exhaustive search results, on paper with computation.
The finite test is to enumerate symmetric words up to equivalence,
restrict by the possible sums and match pairs whose off-zero
correlation vectors add to opposites. This does not exclude general
Williamson-type matrices (EKLO, Section 4) or GS.

There is a related test even without symmetry. On any odd abelian
group of order $m>1$, a complementary quadruple with constant $p$
cannot have all four reflection masks $f_i(x)f_i(h-x)$ equal as
functions of $x$ for the same $h$. See Farrell
[2612.04489, Section 5, "An infinite family for shared reflections"](https://hexagonmath.org/2612.04489v1)
and the Lean theorem
[`TwoPair.Complementary.no_shared_of_constant`](../../submitted-lean/two-pair-masks/TwoPair/ConstantProduct.lean).
In the paper, reflected edges at any nonzero shift cancel modulo eight
in pairs, leaving one fixed edge contributing four modulo eight.

Here is a deduction from Section 1.1 instead. Translate the centre
$h/2$ to zero and use the GS array in EKLO, Theorem 3, with
$R:x\mapsto-x$. The same formula works on $G$ since convolution
commutes and $RA=A^TR$ for each developed block. Select column zero
from each of the four block columns. At index $x$ in the first block
row the product is $p(-x)$. In each lower block row there are two
minus signs and exactly two transposed blocks, so two factors use
$x$ in place of $-x$. The common mask occurs twice and cancels.
These four columns would have constant product, a contradiction.
Without the common mask, the two changed factors need not cancel.
A constant product of four inputs alone is possible, as the Golay
examples in 2612.04489, Section 5 show.

A further test concerns prescribed multipliers (2612.04489, Lemma 3
and Theorem 4). Normalize $f_i(0)=1$. If all negative counts are
multiples of an odd $d$, for instance by free orbits of size $d$
off zero, then $s_i\equiv m\pmod{2d}$. Equal masks at $h=0$ require
$s_i\equiv s_j\pmod{4d}$ since their disagreement set is symmetric
and omits zero. At $m=19$ with multiplier $7$ one has $d=3$.
A common mask at $h$ also gives one at zero, since each $f_0f_i$
has reflections at $h,7h$ and hence period $6h$. The possible sums
$-5,1,7$ cannot all agree modulo twelve and have squares totaling
$76$. Two pairs of masks do exist. Lean proves the restriction in
[`sums_matched`](../../submitted-lean/two-pair-masks/TwoPair/Sums.lean)
and [`Nineteen.no_common`](../../submitted-lean/two-pair-masks/TwoPair/Separation.lean).

For periodic $T$-matrices the analogous sum test uses signed
zero-one rows with disjoint supports covering every position, so
$\sum s_i^2=t$ at length $t$ (EKLO, Section 4). In the special case
$(a,b,b,b)$ of EKLO, Appendix B, $t=a^2+3b^2$. Each odd prime
$p\equiv2\pmod3$ dividing $t$ must divide both $a$ and $b$, since
a square root of $-3$ would yield a nontrivial cube root of unity
modulo $p$. Thus such primes have even valuation by descent.
This last deduction is on paper and does not apply to general sums.

### 6.3. Developing the entire matrix over a group

If $H_{xy}=f(y-x)$ on an abelian group of order $N$, every character
must give $|\widehat f|^2=N$ (EKLO, Section 5.6, or Section 6.1 above).
In particular $m=u^2$ by the trivial character. This square condition
also holds for any regular Hadamard matrix, by applying the Gram
identity to the constant vector. Negate $f$ to make its sum $2u$.
Its negative set $D$ must be a difference set of size $2u^2-u$ with
each nonidentity difference occurring $u^2-u$ times, since the
off-zero correlation is $N-4|D|+4|D\cap(D+d)|$. Thus for every
nonprincipal character, $|\chi(D)|^2=u^2$. The same counting works
with group quotients in multiplicative notation. These deductions
are on paper.

Three restrictions cited or developed from EKLO, Section 5.6, are
useful when $u>1$ is odd.

1. For any available character order $s$ and $r\mid u$ with
   $\gcd(r,s)>1$, let $j$ count the distinct primes in that gcd.
   Suppose for each prime $p\mid r$ some power of $p$ is $-1$
   modulo $s/p^{v_p(s)}$. Then $rs\le2^{j-1}N$.
   Conjugation fixes the prime ideals over those $p$, so the norm
   identity forces divisibility of the character value by $r$.
   In a cyclotomic basis a nonzero alternating difference of counts
   in cosets of the character kernel must then be divisible by $r$.
   Each count is at most $N/s$, with $2^{j-1}$ terms of either sign.
   See [Turyn (1965), Theorem 6 and Corollary 1](https://msp.org/pjm/1965/15-1/pjm-v15-n1-p32-s.pdf)
   and 2612.00705, Section 7. In a cyclic group take $r=p^a\mid u$,
   $s=2p^{2a}$, obtaining $p^{3a}\le2u^2$. This excludes every odd
   prime power $u>1$. Lean status for this test is paper.

2. Write the abelian group as $A\times E$, $|A|=m$, $|E|=4$.
   For $t=\exp A$ compute $F$ as follows. For each $p^c\Vert t$
   take the least $1\le b\le c$ with $b=c$ or, for every prime
   $q\mid m$ other than $p$,
   $q^{\operatorname{ord}_{M_q}(q)}\not\equiv1\pmod{p^{b+1}}$,
   where $M_q=4\prod_{\ell\mid t,\ \ell\ne q,\ \ell\ {\rm prime}}\ell$.
   Set $F=\prod p^b$. Field descent requires
   $t^2m\varphi(F)\le m^2 F^2$.
   Project $A$ onto a cyclic quotient of order $t$. Coset counts
   are at most $m/t$. Up to a translate, descent preserves the
   primitive character values on a subgroup with cyclic part of
   order $F$, keeping this coefficient bound. Parseval there, with
   the principal term removed, gives the inequality. This is
   [Leung and Schmidt, Definition 2.6 and Theorems 4.2 and 4.3](https://www3.ntu.edu.sg/home/Bernhard/Publications/pub/field.pdf#page=1)
   with $F=\gcd(t,F(\exp G,m))$. See also 2611.00102, Section 5.3.
   Lean status is paper.

3. Even for a general group, reject a quotient $E\times C_{w^2}$
   with $|E|=4$, $1<w\mid u$, $\gcd(w,u/w)=1$ if all primes dividing
   $u/w$ are self-conjugate modulo $\operatorname{rad}(w)$ for
   $E=C_2^2$, or modulo $4\operatorname{rad}(w)$ for $E=C_4$.
   Here self-conjugate means having a power congruent to $-1$, and
   the radical is the product of distinct prime factors.
   See [Niedbala Giraudin, 2611.00102, Theorem 2 and Sections 2 to 4](https://hexagonmath.org/2611.00102v1).
   Alternating products over subsets of the odd primes compare
   character values with the same ideal factors. The resulting
   ratios are odd-order roots of unity congruent to one above two,
   hence one. Expanding the identities to first order above two
   forces an odd unit to vanish in characteristic two. This extension
   is on paper.

For $w=u$ the last prime condition is empty. This excludes both
$C_2^2\times C_{u^2}$ and the cyclic group of order $4u^2$.
The cyclic case, including the general conclusion that the only
positive real circulant Hadamard orders are $1,4$, has a Lean proof
([OpenAI, Sections 3 and 4](https://doi.org/10.83295/putu-3cpe),
[formal statement](https://github.com/openai/math/blob/main/lean/docs/179.md)).
Also, [2612.00705, Theorem 1 and Section 10](https://hexagonmath.org/2612.00705v1)
rules out a nontrivial cyclic difference set with order dividing its
group size, in Lean. Here the difference set order is
$|D|-(u^2-u)=u^2\mid4u^2$. That proof uses the circulant theorem
itself for these parameters (Section 10). These results allow
circulant blocks in a larger array.

### 6.4. Other possible intermediate matrices

Two further necessary conditions in EKLO concern inputs a construction
might ask for at half the final order. Both are paper results.

* If a sign matrix of order $n=2m>2$ must attain the Ehlich and Wojtas
  bound $(2n-2)(n-2)^{(n-2)/2}$, then $2n-2$ must be two squares.
  At equality both Gram matrices can be arranged as two copies of
  $(n-2)I_m+2J_m$. Intertwining them forces constant row and column
  sums in each block. On the two constant directions this gives
  an integral matrix of Gram $(2n-2)I_2$. See EKLO, Section 5.2 and
  [arXiv:2104.06756, Theorems 17 and 18](https://arxiv.org/abs/2104.06756).
  This arithmetic test coincides with that for a conference matrix
  of order $2m$, since $2n-2=2(2m-1)$ and the factor two changes no
  valuation in Section 2.1. The inputs themselves are different.
* A Butson matrix $BH(n,p^a)$ with $p$ prime and $n>1$ requires
  $p\mid n$. An inner product is a vanishing sum of $n$ roots.
  The sum polynomial is divisible by $\Phi_{p^a}$ and evaluation
  at one gives the claim (EKLO, Section 5.3,
  [Lam and Leung, arXiv:math/9511209, Main Theorem](https://arxiv.org/abs/math/9511209)).
  Turyn's map from $BH(2m,4)$ therefore passes this test. It does
  not require a real $H(2m)$.

There is a separate input requirement for the Miyamoto II recipe in
EKLO, Section 4, recursive constructions table and Remark 7. For a
prime power $q\equiv1\bmod4$ check that the $BH((q-1)/2,4)$ used
to get the Williamson-type blocks at $q$ is symmetric. Merely checking
the complex Gram identity does not check transpose symmetry. EKLO
notes the omitted hypothesis in Miyamoto (1991), Corollary 2 and
Seberry and Yamada, Corollary 8.8(1). This is a correction to the
recipe on paper, not an exclusion of those orders.

## Checklist

First record the proposed order, all intermediate orders and weights,
and the identities the construction actually uses. Apply each conditional
test at the stage where its hypotheses hold. A failed necessary test
rejects that proposal. For a finished square sign matrix the exact
distance test alone also certifies success.

1. Output and partial rows (Section 1.1). At $N=4m$, $m$ odd,
   normalize the first row and column. Check binary rank $N-2$ and
   even row and column weights. For $q<N$ rows to be retained require
   rank $q-1$ after normalization. Reject any proper nonempty even
   constant product, or a disconnected row graph on a proper block
   of $4s$ columns. Transpose for columns. Finally require each
   distinct pair of sign rows to differ in exactly $2m$ positions.
2. Labels and factors (Sections 1.2 and 1.3). Count nonzeros in
   each class on every row. Reject $R(t,b)$ at odd $t>1$, including
   the cyclic image of a square one-sign multiplier. For an ordinary
   nontrivial fill insist on $b=2$. Check the relative position rank
   $2m-1$. If retaining matched row pairs check every paired cell has
   product $+1$. For weights $2n,2r$ with $n\ge r$ and $n>1$, check
   that the support graph of the weight-$2n$ factor is connected.
   With equal weights check both factors.
3. Blocks (Sections 2.1 and 2.2). For every real $W(c,k)$ require
   $k\le c$, a square weight at odd $c$ and two squares for
   $c\equiv2\bmod4$. For the direct construction verify the two
   supports, conference compatibility, exceptional complements and
   the exact Gram matrices. Reject gap four. At circulant holes solve
   the binary mask equation. For doubled supports test both binary
   systems, and for rank-one cells check the transformed matrix and
   the period-three exclusion under its stated hypotheses.
4. Skew signed matching (Section 2.3). Reject $n=r=3$.
   For $r>1$ solve the real commutant equations at every label.
   A scalar answer anywhere rejects the fill. Otherwise require the
   local and cross-label Gram equations on actual sign bases.
5. Words and partial cores (Sections 3.1 and 5). Distinguish
   periodic from aperiodic lags. For mirrored zero lags check
   $4\mid ra$. For a binary Golay pair check the prime factors and
   the finite exclusions. Check the dyadic order of a final array.
   For a Young core compute $N-th$ and test the applicable bound
   before proposing added rows. Check the maximality hypotheses and
   any deletion budget separately.
6. Arrays and groups (Section 6). Check the row sums, shifts,
   character values and border identities of the chosen array.
   Test symmetry, pointwise products and masks only when required.
   If the entire matrix is developed, require square $m$ and test
   the relevant character orders, exponent and quotients. Reject
   circulant output for $N>4$. Check auxiliary determinant and
   root-of-unity requirements only for those inputs. Verify transpose
   symmetry for Miyamoto II.
7. Claims about families (Sections 3.2 and 4). Add the powers
   of two along each product tree. At this residue the listed
   completed-order products cannot add a source. For a claim of
   positive density count distinct lengths, including any subsequent
   operations. A fixed number of additions from the prefix or finite
   rule sets cannot suffice. Check thin multiplicative seeds and
   bounded prime shifts separately. No such counting objection alone
   rejects an isolated matrix.

## Checks on six constructions

All six pass. I generated the signs, packed the minus positions in
each row as bits and counted the ones in every pairwise XOR. For the
rank check, XOR every row with the first, complement each resulting
row whose first bit is one, then eliminate over $\mathbb F_2$ using
the highest set bit as pivot. The table gives the common distance
over all tested pairs and the resulting rank.

| Construction | $N$ | $m$ | Row pairs | Distance | Binary rank |
|---|---:|---:|---:|---:|---:|
| Paley I | 140 | 35 | 9,730 | 70 | 138 |
| Paley II | 36 | 9 | 630 | 18 | 34 |
| Williamson | 20 | 5 | 190 | 10 | 18 |
| GS | 44 | 11 | 946 | 22 | 42 |
| Abelian development | 36 | 9 | 630 | 18 | 34 |
| Direct pairing | 7924 | 1981 | 31,390,926 | 3962 | 7922 |

The rank and distance proofs in Section 1.1 settle the universal
product, graph and restriction tests for all six. None uses a Young
partial core, an odd square multiplier, a skew signed matching or a
product of completed orders. None makes a density claim. The following
checks specify the inputs and the additional tests that do apply.

### The two Paley constructions

Use EKLO, Theorem 2 (Paley, 1933). For an odd prime power $q$ take
$Q_{xy}=\chi(y-x)$ over $\mathbb F_q$, with $\chi(0)=0$. Border $Q$
by a zero corner, first row of ones off the corner and first column
of $\chi(-1)$ off the corner, obtaining $S$. The row sums of $Q$
vanish and $QQ^T=qI-J$. Indeed for $d\ne0$ the substitution
$z\mapsto z/(z+d)$ off $-d$ gives the sum of $\chi$ outside $1$,
namely $-1$. Thus $SS^T=qI$.

* At $q=4m-1\equiv3\bmod8$, $S$ is skew and $I+S$ works.
  The conference order is divisible by four, so Section 2.1 imposes
  no two-square test on $q$. In particular $q=139$ works although
  $m=35$ has no symmetric circulant Williamson solution.
* At $q=17$, $S$ is symmetric of order $18$ and $17=1^2+4^2$.
  Set $T=\left(\begin{smallmatrix}1&-1\\-1&-1\end{smallmatrix}\right)$.
  Then $S\otimes H_2+I\otimes T$ works since $H_2T^T+TH_2^T=0$.
  This sum on disjoint supports avoids the $n=r=3$ skew fill and
  does not ask for $H(6)$.

### Williamson and GS

Use the arrays of EKLO, Section 2.1 with circulants indexed by $j-i$.
For the Williamson example on $\mathbb Z/5$, take negative sets
$\{0\},\{0\},\{1,4\},\{2,3\}$. All are symmetric. The sums
$(3,3,1,1)$ have squared norm $20$. At shifts one and two the four
correlation vectors are $(1,1),(1,1),(-3,1),(1,-3)$, totaling zero.
The product is positive at zero and negative everywhere else, as
required despite the common mask.

For GS use the following words from 2612.04489, Section 4, in order,
with the back diagonal permutation $R:j\mapsto-1-j$.

```text
+++-+--+-++
+++--++--++
+++++--+++-
+++-+--+-+-
```

The sums $(3,3,5,1)$ have squared norm $44$ and the totals at shifts
one through five are all zero, which suffices by reflection. At
$h=0$ the first two masks are positive throughout. The last two are
negative precisely at $\pm1$. Thus the common-mask restriction does
not reject this input.
The full exclusion of a common mask under translations is checked in
2612.04489, Section 4.

### An abelian group of order 36

Here is a direct check on a group allowed by 2611.00102, Section 5.1.
Use $G=\mathbb F_2^2\times\mathbb F_3^2$. Assign the four lines
$L_e$ with equations $x=0,y=0,x+y=0,x-y=0$ in that order to the
four binary vectors $e$ in lexicographic order. Put $a_0=-1$ and
$a_e=1$ otherwise. Develop
$f(e,z)=a_e(1-2\mathbf1_{z\in L_e})$.

The sum is six. Each nonprincipal character on the plane is trivial
on exactly one line, so the surviving line contributes modulus six.
For a principal plane character the transform is three times a Walsh
sum of modulus two. Thus all squared moduli are 36. Here $u=3$,
$t=F=3$ and the descent inequality reads $162\le729$. The character
orders divide six, so even $rs\le18$ for the Turyn test. There is no
cyclic quotient of order nine. Requiring such a quotient only of
order three would give a false exclusion.

### The direct construction of order 7924

See Farrell [2612.10589, Lemmas 1 and 2, Theorem 3 and Section 4](https://hexagonmath.org/2612.10589v1).
I used the [generator](../order-7924/hadamard7924.py) and checked its
output against the [recorded digest](../order-7924/README.md).

* $h=71$, $p=1973$, $m=p+8=1981$, $a=1974$, $w=1988$.
  At order $a$ the conference weight is $38^2+23^2=1973$ and the
  two small weights are $2^2+2^2=8$. The large $P$ has weight
  $1980$ at order divisible by four.
* Four length-71 words on signed $X,Y,Z$ use exactly two occurrences
  of $\pm X$. The substitutions $(1,2,0)$ and $(3,-1,7)$ give summed
  periodic correlations $990$ and $1980$ at zero, respectively, and
  zero elsewhere. The generator checked all 142 values. These are
  weighted periodic words. The binary Golay test does not apply.
* The holes are 142 copies of $D_7\otimes J_2$, the last for $E$,
  with $D=\{0,3,5,6\}$. Every nonzero difference occurs twice,
  so $DD^*=0$ modulo two and $\pi=0$ solves the mask equation.
  The complementary offsets $\{1,2,4\}$ orient every pair, so
  exchanging the two tags at each point gives the exceptional
  matching. Lemma 2 supplies $V,V'$ with the specified supports
  and conference identity. The internal doubled support has $t=990$.
  It permits rank-two cells. Indeed rows $0,1$ and columns $2,3$
  of $P$ give $\left(\begin{smallmatrix}1&1\\-1&1\end{smallmatrix}\right)$.
* The two summands
  $\left(\begin{smallmatrix}P&I\\I&-P^T\end{smallmatrix}\right)$ and
  $\left(\begin{smallmatrix}C&V\\V'&-C\end{smallmatrix}\right)$
  of orders $3976,3948$ have odd weight $1981$.
  Each row sees half the labels. There is no $R(1981,4)$.
  Matching across the summands on $A,A'$ and inside the first on $E$
  gives $R(3962,2)$ after sum and difference. Thus the direct sum
  occurs before the weight doubles. The heavy factor is indecomposable
  by Section 1.3. Applying $H_2$ on like-labelled columns gives the
  final factor of weight two.
* Using the generator's row and column pairs, I checked that the two
  disagreement bits coincide throughout each of the 15,697,444 final
  cells. Thus each has product $+1$. After subtracting the first bit
  row, one representative per row pair gives rank $3961$, as required.
  These cells of the output are distinct from the internal cells of
  $P$ above.
