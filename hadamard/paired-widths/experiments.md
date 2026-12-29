# Paired widths experiments

No new Hadamard order came out of the search. Where the smaller
matrix worked, the larger one with a doubled tournament could not
keep the same cyclic symmetry. The search gives explicit smaller
matrices for eight open orders.

At the first gap of ten, the obstruction is stronger. At $m=23$ the
larger matrix fails for every doubled regular tournament, even with
unrestricted signs. The exclusion concerns this construction only.

The [reproduction commands](#reproduction) generate the matrices,
the [full counts](experiments.out) and the inputs to the skew matching
test. All arithmetic in the rejection tests is exact.

## A. Small orders

### Scope

I stopped the exhaustive direct test at $m=21$ because through
that point each admissible gap either has an explicit completion
or fails for every choice of the exceptional support. This includes
the first possible seven-cycle array ($h=1$ in 2612.10589, Section 2).
At the next odd target, $m=23$, the gap of ten leaves 704 signs
even after fixing the support of $P$, and both Gram congruences
can hold. The exact test below uses duplicate exceptional row pairs,
which the general matching condition in 2612.10589, Lemma 1, does
not assume. I therefore report that exclusion separately.

I also tested every nontrivial ordered factorization $m=nr$ up to 21
with the skew fill. Only the published case exhausts the choice of
witness and unsigned matching.

There are two different constructions in 2612.10590, Section 6.
The progression in Theorem 16 requires a positive exponent divisible
by 12, hence $s\ge4096$ and $k=2s\ge8192$. It has no instance in
either survey. The small tests use the two ingredients at the start
of Section 6, as in 2612.10589, Lemma 1. The signed matrix at 7924
also uses a different support from Theorem 16 (2612.10590, Section 7).

For each odd $m$ take $p\equiv1\pmod4$, $k=m-p$, $2\le k\le p+1$,
$a=p+1$, $u=k-1$, $w=a+2u$. The first ingredient is the smaller
weighing matrix

$$
W_2=\begin{pmatrix} C&V\\ V'&-C\end{pmatrix},
\quad C=C^t,\quad CC^t=pI,\quad
C(V')^t=VC,\quad |V'|=|V|^t.
$$

Here $C$ is conference and $V,V'$ have weight $k$. The larger
signing problem is to find $P$ of order $w$, weight $m-1$, with
zeros $|V'|\oplus Z_E$. I included prime powers as in 2612.10589,
Section 2. Dropping every entry with $p=9$ gives exactly the prime
survey of 2612.10590, Section 6.

### Direct results

Each entry gives $(p,k)$. Empty cells mean there is no case in that
category. The exclusion in the last column applies to every choice of
the smaller matrix and every admissible exceptional support at those
parameters.

| $m$ | $4m$ | No first ingredient | Completes | No $P$ |
|---:|---:|:---|:---|:---|
| 1 | 4 | | | |
| 3 | 12 | | | |
| 5 | 20 | | | |
| 7 | 28 | | (5,2) | |
| 9 | 36 | | | (5,4) |
| 11 | 44 | (5,6) | (9,2) | |
| 13 | 52 | | | (9,4) |
| 15 | 60 | (9,6) | (13,2) | |
| 17 | 68 | | | (9,8), (13,4) |
| 19 | 76 | (9,10), (13,6) | (17,2) | |
| 21 | 84 | | (13,8) | (17,4) |

At $k=6$ the two-square condition for $V$ of order $2\bmod4$ fails
(2612.10590, Section 2). A full $V$ at $(9,10)$ would be Hadamard
of order ten. Three orthogonal sign rows of length $2\bmod4$ are
impossible. After normalizing the first, each other row would have
odd negative count, so their mutual distance would be even.

[small.py](small.py) enumerates the first row of $C$ with the signed
shift $T$ of 2612.10589, Lemma 2. It imposes $T^t C T=-C$, symmetry
and the exact Gram. For $k=2$ use $V=V'=I+T^{a/2}$. For $k=4$ and
$(9,8)$ use the reflection in 2612.10590, Proposition 12, with binary
Golay doubling to length $k/2$. All these relations, including the
reflection output for the prime power, are checked by multiplication.
The exceptional support inside $P$ is $Q\otimes J_2$ with $Q$ a regular
tournament and $J_2$ all ones. The code checks the complementary
matching on $E$ explicitly.

For the binary support $U$ of $P$, write $P=U-2X$, with $X$ binary
and zero outside $U$. The two Gram congruences modulo four reduce to

$$
XU^t+UX^t=(UU^t-(m-1)I)/2,\qquad
X^tU+U^tX=(U^tU-(m-1)I)/2
\quad\text{over }\mathbb F_2.
$$

This follows by expansion, dividing over the integers first.
The code solves the joint system and rechecks each solution. At
$k=2$ an exact choice is the tensor product of a conference matrix
of order $(p+3)/2$ with the order-two Hadamard matrix. At $(13,8)$
use 2612.10589, Sections 2 and 3 with the four one-letter words
`X Y X Y`. The two zero-shift sums are 10 and 20. No nonzero shift
is needed.

The obstruction in the last column is visible already modulo four.
At $k=4$, each row and column inside $E$ has weight two.
The outside length is $a\equiv2\pmod4$. Internal row intersections
must be even, so two such supports are identical or disjoint. Column
weight two gives three disjoint pairs of columns. Taking one row on
each forces three orthogonal sign rows outside, the contradiction
in 2612.10590, Section 6.3. At $(9,8)$ the same argument applies on
$A$ with five disjoint pairs and outside length 14. It works even
if the first ingredient is changed. For these failed supports the
program saves two orthogonal rows as a partial signing. On success
it saves the exact $P$.

The code forms $W_1$ from $P$, uses the row and column operations of
2612.10589, Lemma 1, then passes the resulting bytes to the independent
[C++ verifier](../order-7924/verify_hadamard.cpp). It checks signs,
length and every pair of row distances. These are the SHA-256 digests
in row-major signed bytes, `01` and `ff`.

| Order | SHA-256 |
|---:|:---|
| 28 | `e20ea45c79cb379b61ced7169ead58a238589f608b4f040d77d414dc27317751` |
| 44 | `8ead7dedf90550aaa70a197a45b1901f6397bcd26a61f1eb4733b520b907db1c` |
| 60 | `d193d82eba81175506cd9b8b0df21b0c8ea09406de3aeffbd837c027952da813` |
| 76 | `32d02f3783c1afbee2cb539ad832f0d302be892060bca5082485e7cfbfeceaa4` |
| 84 | `45046d1c4885bd7e5fd76f0eedd3884487cc81ca8685a0887480433f19833308` |

### Skew matching

The test is for 2612.10590, Proposition 7. For $n,r>1$ odd the table
covers all ordered factorizations through $m=21$. Width two already
allows ordinary filling (2612.10590, Section 1). With $n=1$ the input
is a signed permutation and the two labels can just receive the two
halves of any $H(4r)$ in matched row order, with the orientation signs
absorbed in their rows. Neither endpoint tests the proposed use of
the extra width.

The last four rows fix **one** labelled witness and **one** unsigned
matching each. For every orientation on those
inputs the necessary equations for the local sign bases fail. The raw column counts orientation choices before
any identifications. The Tests column counts calls of the local test
over all stages, including calls that required another stage.

| $(n,r)$ | Choice | Raw orientations per matching | Base label | Other labels in order | Tests | Fills |
|:---|:---|---:|---:|:---|---:|---:|
| (3,3) | All, 2612.10590 Proposition 10 | $2^{18}$ | various | see `check36.out` | 2870272 | 0 |
| (3,5) | Complete graph | $2^{30}$ | 0 | 1,3 | 32 | 0 |
| (3,7) | Complete graph plus repeated edges | $2^{42}$ | 0 | 1,5 | 32 | 0 |
| (5,3) | Three copies of a cycle | $2^{30}$ | 0 | 2,4,5,6 | 65936 | 0 |
| (7,3) | Three copies from $(p,k)=(5,2)$ | $2^{42}$ | 6 | 2,3,0 | 68352 | 0 |

[skew.py](skew.py) uses the omitted-pair graph of 2612.10590,
Section 5, with all edges of $K_6$ and, for $r=7$, two extra copies
each of 01, 23 and 45. For $n=5$ use the cycle pattern of 2612.10047,
Section 7. Take $W=\bigl(\begin{smallmatrix}I&Q\\Q^t&-I\end{smallmatrix}\bigr)$
where $Q$ has the all-ones and checkerboard order-two blocks on
cyclic shifts one and two of five points. The two blocks multiply
to zero. For $n=7$ use the direct sum before pairing in the order-28
construction above. Match across copies by permuting the partners
of each base pair. For the graphs permute each complementary fibre.
The exact choices are generated by `random.Random` with seed 2 at
$(3,7)$ and 1 elsewhere. The code checks the weight, label counts
and complementary row pairs before writing any input.

For an orientation $T$, put $K_{ij}=W_i^t T W_j$ and
$L_j=K_{ij}K_{ij}^t$ at the chosen base label $i$.
By 2612.10590, Sections 4.1 and 5, the upper blocks $A,B$ of
$rD_i$ commute with every $L_j$. The matrix $A$ is symmetric with
zero diagonal. Its off-diagonal entries are odd exactly within the
two row-product classes. Thus $A\ne0$, and $AA^t+BB^t=r^2 I$.
[check_skew.cpp](check_skew.cpp) solves the commutation equations
modulo 17. Since entries lie in $[-r,r]$, centered lifting is unique.
It rejects at full rank for $A$, at failure of the class and row norm
conditions, or when no lift of $B$ gives the integer norm identity.
Large nullspaces are carried to the next stage. At $n=3$ full rank
alone suffices for both new cases.

Here is why so few orientations suffice. Use a bipartite multigraph
with the $2r$ coordinates of $i$ on the left and separate coordinates
for each selected $j$ on the right. Each summand in a $K_{ij}$ entry
is an edge with its prescribed sign times one matching variable.
Changing vertex signs conjugates all the $L_j$ by the same diagonal
sign matrix on the left. This preserves every test. The ratios of two
assignments are vertex switches exactly when their products around
every cycle agree, by fixing signs on a spanning forest. Parallel
edges count separately even if their contributions cancel.

Fundamental cycle parities are binary linear forms on the matching
variables. Enumerate their image by using pivot coordinates only.
On adding another label the old row space is contained in the new
one. Each new pivot bit is corrected on old pivots by triangular
substitution to keep all old forms zero. These vectors give every
extension once, since restriction to the new pivot coordinates is
invertible on the full image. Thus only surviving classes need be
extended. At $(5,3)$ the successive class counts tested are 65536,
368 and 32. At $(7,3)$ they are 65536 and 2816. The separate
[original program](check36.cpp) reproduced [its saved output](check36.out).

## Additional small case at $m=23$

Take $p=13$, $k=10$ as in 2612.10590, Section 6.6.
The smaller matrix exists. The suggested tournament also admits a
signing of both Grams modulo four, saved by [gap_ten.py](gap_ten.py).
Nevertheless **no** $W(32,22)$ has the required support with any
doubled regular tournament on $E$. This proof uses no symmetry of
the signs and no prescribed arrangement of the ordinary holes.
It does assume the tournament form of the exceptional support.

### A necessary parity equation

More generally let $m\equiv3\pmod4$ and write the internal exceptional
support as $U\otimes J_2$, where $U$ is a regular tournament on
$u=k-1$ points. Write $x$ for half the difference of the two rows
of $P$ over point $i$. It is integral because the two supports agree.
Its dots with these rows are $\pm(m-1)/2$, both odd, and all other
row dots vanish. Let $v_j$ be the sum modulo two of its entries in
exceptional column pair $j$. The outside columns contribute a common
bit $c$ to its dots with the exceptional rows, so

$$
U v=e_i+c\mathbf1,\qquad
\operatorname{supp}v\subseteq\operatorname{supp}U_{i,*}.
$$

Column sums of $U$ are even since $k\equiv2\pmod4$. Summing shows
$c=1$. A one in $v$ means that the two signed rows disagree in
exactly one position of this cell. Its order-two block is Hadamard.

Fix the outneighbours of vertex zero to be 1 through 4 by relabelling.
Enumerating the remaining edges by row degree gives 46144 tournaments.
Exactly 64 pass this test at every vertex. In each, $v$ is unique and
is the entire row of $U$. The program also checks that grouping rows
with at least three common neighbours gives three triples, each a
directed triangle. Between triples the edges are uniform, so regularity
makes the triples a directed triangle too. These checks include
noncirculant inputs.

### Spectrum forced by the ordinary rows

Write $P=\bigl(\begin{smallmatrix}A&X\\Y&B\end{smallmatrix}\bigr)$,
with $A$ of order 14 and $B$ of order 18. The rectangles are full.
The rows and columns of $A$ have weight four. Partition the 14 rows
by the product of the 18 signs in the corresponding row of $X$.
Within either class two outside rows have even distance and hence
dot product $2\bmod4$. Their internal supports must meet in at least
two places since intersections are even. A row meets other rows with
total multiplicity $4\cdot3=12$, so each class has at most seven rows.
Both have seven. Every intersection within a class has size two and
all cross intersections are empty. Each class therefore uses exactly
seven columns, also of weight four.

In each square of size seven the support $D$ satisfies
$DD^t=2I+2J$, hence $D^tD=2I+2J$ by regularity and invertibility.
The two internal dot contributions of a row pair must agree in sign,
since the outside dot is $2\bmod4$. Denote their common sign by
$\epsilon_{ij}$. On any triple sharing a column the three edge
signs multiply to one. For a fixed pair, four of the other five rows
share a column with that pair. Indeed their two common columns each
contain two further rows and these sets are disjoint by $D^tD$.
For a triple with no shared column, take any fourth row. Each of
the three triangles formed with this fourth row shares a column.
Multiplying gives the same sign identity for the original triangle.
Switching row signs thus makes the Gram $2I+2J$ in each class.

Consequently $A^tA$ has eigenvalues 16 twice and 2 twelve times.
Compare $Y^tY=22I-A^tA$ with $YY^t=22I-BB^t$, adding four zero
eigenvalues to pass to the second. It follows that

$$
M=BB^t/2-I
\quad\text{has eigenvalues }10,7,0
\quad\text{with multiplicities }4,2,12.
$$

### Finite test for the exceptional rows

In the cyclic triple order the diagonal block of $B$ at $i$ is $D_i$,
a permutation of three order-two Hadamard blocks, and its block
at $(i,i+1)$ is $S_i$, a full three by three array of such blocks.
Indices are taken modulo three. Put $R_i=S_i D_{i+1}^t/2$.
Each cell of $R_i$ is a signed permutation of order two. Direct
multiplication gives $M_{ii}=G_i=R_i R_i^t$ and $M_{i,i+1}=R_i$.

Positivity of $M$ implies $\ker G_i\subseteq\ker R_{i-1}$ by testing
a null vector supported at $i$. Going round the cycle forces all
ranks equal, say $t$, and
$\operatorname{im} R_i^t=\operatorname{im}R_{i+1}$.
Three necessary tests suffice to reduce the blocks.

1. Since $M^2\ge7M$ and $\operatorname{tr}G_i=18$, the diagonal
   block trace gives $\operatorname{tr}G_i^2+36\ge126$.
2. Eliminate $G_i$ on its image in the principal two-block matrix
   at $i,i+1$. The remaining block is $G_{i+1}$ minus the orthogonal
   projection onto $\operatorname{im}R_i^t$. Indeed
   $R_i^tG_i^+R_i$ is that projection, with $+$ the pseudoinverse.
   The total rank is at most six, so $G_{i+1}$ has eigenvalue one
   with multiplicity at least $2t-6$.
3. The diagonal block of $10M-M^2\ge0$ is
   $9G_i-G_i^2-R_{i-1}^tR_{i-1}$. An eigenvector for eigenvalue
   nine of $G_i$ would have to be killed by $R_{i-1}$, impossible
   on $\operatorname{im}G_i$.

For a single $R_i$, signed permutations within pairs normalize
its first block row and column to identities. Of $8^4=4096$ choices
the three tests reject 1716, 2325 and 37 respectively in that order.
The code checks that each of the 18 left has rank four and, up to
permuting pairs, the form

$$
R=\begin{pmatrix}A&A&B\\A&A&B\\C&C&CA^tBJ\end{pmatrix},
\quad
J=\pm\begin{pmatrix}0&1\\-1&0\end{pmatrix},
$$

where $A,B,C$ here are signed permutations of order two.

For clarity, these forms can be used **simultaneously**. In the
displayed coordinates the column and row spaces both consist of
$(x,x,y)$ because they are four dimensional. In the original
coordinates the repeated pair can differ by a signed permutation.
At each vertex the incoming row space and outgoing column space
are equal. A single change of coordinates there therefore puts both
in the displayed space. The two tied pairs are intrinsic to this
space, since the third varies freely. Further changes preserving
it permute the tied pairs and act on them by the same signed
permutation. The corner formula persists, since the last right
factor conjugates $J$ to $\pm J$.

Use the changes at vertices zero and one to set $A=B=C=I$ for
$R_0$ and fix the positive choice of $J$ by simultaneous conjugation.
At vertex two the remaining right action makes $A=B=I$ in $R_1$.
There are $8\cdot2$ choices left there and $8^3\cdot2$ in $R_2$.
None of the 16384 triples satisfies
$M^3-17M^2+70M=0$. This contradicts the required spectrum.

## B. Open orders

### Arithmetic for the original array

I used the supplied 29 December 2026 list, with 4348 and 7924
removed as requested. [orders.txt](orders.txt) is the resulting
input. The literal criterion of 2612.10589, Sections 2 and 3, needs
$m=28h-7$ and $p=m-8$ a prime power. Only 9716 has integral $h$.
There $p=2421=3^2\cdot269$. Thus the number of original four-word
searches is zero at every order, even before any coset restriction.

One direct generalization would replace seven by an odd $u>1$,
retain $2h$ identical blocks of size $2u$ for the holes, and reserve
one for $E$. Then $w=4hu$, $m=u(4h-1)$ and $k=u+1$. These equations
alone leave very few choices. The table gives all of them.

| Order | $u$ | Reason for exclusion |
|---:|---:|:---|
| 7716 | 3 | $k=4$ fails on $E$ |
| 7716 | 643 | $p=1285=5\cdot257$ |
| 8380 | 5 | $k=6$ fails the two-square condition |
| 9716 | 7 | $p=2421$ as above |
| 9716 | 347 | $k=348=4\cdot3\cdot29$ fails the two-square condition |

### Cyclic first matrices with a separate exceptional block

I then let the cycle length $q$ and $u$ differ. I tested every odd
$q$ from 3 through 19, including composite lengths. This reaches the
first larger working cycle and includes a composite length with a
substantial sign search. Require $2q\mid p+1$, $p=m-k\equiv1\pmod4$
a prime power, $k$ a sum of two squares and $2\le k<2q$. At $k=2q$ an orbit
would require $H(2q)$, which is impossible.

Use $T$ from 2612.10589, Lemma 2, $J=T^{a/2}$ and $X=T^{-2a/q}$.
Then $X$ has order $q$ and commutes with both $J$ and $C$.
For ternary words $f,g$ of length $q$ set $A=f(X), B=g(X)$ and

$$
V=A+JB,\qquad V'=A^t+JB^t.
$$

This extends 2612.10590, Section 6.6. The two terms have disjoint
supports since $J$ switches the two cycles on each orbit. Transposing
the first term and replacing the second by its negative transpose
gives $|V'|=|V|^t$. The signs of commutation with $C$ give
$C(V')^t=VC$. Multiplying the two Grams reduces the remaining tests to

$$
ff^*+gg^*=k,\qquad fg^*=gf^*
\quad\text{in }\mathbb Z[z]/(z^q-1),\qquad f^*(z)=f(z^{-1}).
$$

This tests the commuting powers construction. Proposition 12 of
2612.10590 uses a different reflection, so failures here do not
exclude all complementary pairs.

[orbits.cpp](orbits.cpp) starts with $\binom{2q}{k}2^k$ signed
pairs. The single complex word $f+ig$ has periodic norm $k$.
Reducing modulo $1+i$ shows that the symmetric difference of the
supports must have even weight and even intersection with every
nontrivial shift. For equal supports divide the word by $1+i$ first.
Its reduction is then the common support, with even intersections at
nonzero shifts. Keep the least support pair under simultaneous cyclic
translation. Independently negate the words to make both sums
nonnegative, requiring the squares of those sums to add to $k$.
All remaining sign assignments are checked on half the nonzero
shifts. The other half follows by transposition.

The following counts are shared by all targets with the same
$(q,k)$. The first row checks the implementation against the original
seven-cycle example. The search counts normalized signed pairs, with
no claim of inequivalence.

| $q$ | $k$ | Raw pairs | Support pairs after parity and shifts | Signs tested | Pass |
|---:|---:|---:|---:|---:|---:|
| 7 | 8 | 768768 | 98 | 788 | 2 |
| 7 | 10 | 1025024 | 32 | 1592 | 4 |
| 11 | 10 | 662165504 | 2 | 200 | 0 |
| 11 | 16 | 4889837568 | 0 | 0 | 0 |
| 11 | 18 | 1917583360 | 0 | 0 | 0 |
| 13 | 10 | 5439216640 | 0 | 0 | 0 |
| 13 | 18 | 409541017600 | 4 | 28224 | 8 |
| 15 | 18 | 22673679974400 | 10762 | 37655100 | 0 |
| 15 | 26 | 1839118417920 | 0 | 0 | 0 |
| 19 | 10 | 484079366144 | 0 | 0 | 0 |
| 19 | 18 | 8802271391907840 | 20 | 141120 | 0 |
| 19 | 36 | 48309792145408 | 0 | 0 | 0 |

### Cost of longer cycles

I stopped at 19 because the cost rises sharply at the next odd
length. The open cases through 19 took 37,826,236 signed tests
together. Length 21 alone adds about $1.83\cdot10^{13}$. Extending through 31 adds
19 distinct $(q,k)$ cases and about $6.29\cdot10^{20}$ tests with
the same filters. Nearly all come from $(31,34)$ at order 6332.
Even at a billion tests per second that would take about 20,000
years. This estimates the present enumeration only.

I counted the tests without running the longer sign searches. For
each even-intersection difference mask of even size $j$, place
$(k-j)/2$ common entries outside it, then assign each of its $j$
entries to one of the two words. At $j=0$ apply the additional
common-support test above. A support of size $b$ with sum $s$ has
$\binom b{(b-s)/2}$ signings, taken as zero for invalid indices.
Multiply for the two words and sum over nonnegative sums whose
squares add to $k$. Average this count over rotations, counting only
support pairs fixed by the rotation, with signs free. This counts
each support orbit once with its full signing count. The calculation
reproduces every signed count in the open cases through 19.
For the dominant case the nonempty difference masks at length
31 have counts 3720, 65720, 139934, 39432 and 1240 at weights
8, 12, 16, 20 and 24 respectively. Every such orbit has size 31.

### The two surviving cyclic constructions

At $(q,k)=(7,10)$ the example in 2612.10590, Section 6.6, works.
Six primes occur, together with $2197=13^3$ at order 8828.
At $(13,18)$ take $f=g=$ `-+-.++++-.+..`, where `.` is zero,
with the constant term first. Direct multiplication gives $ff^*=9$.
Thus $V=(I+J)f(X)$ works at $m=1499$, $p=1481$, giving a concrete
first ingredient for order 5996. The holes on $A$ are 57 copies
of an order-13 circulant of row weight nine tensored with $J_2$,
using the transposed support for $V'$.

[screen.py](screen.py) independently multiplies the small circulants
for a representative on each surviving support pair. For each field
it finds $g+\sqrt D$ whose powers traverse the $p+1$ projective
lines and return to a nonsquare scalar, as in 2612.10589, Section 2.
The recorded $g,D$ and the signed shift specify the whole conference
matrix. Its first row $c$ consists of the quadratic characters of
the second coordinates of these powers. Check that $c$ has zero
negacyclic autocorrelations at all nonzero shifts and that
$C_{ij}=(-1)^i c(j-i)$ with antiperiodic extension is symmetric.
The field of order 2197 uses $t^3=2$ over $\mathbb F_{13}$ and
base-13 digits in increasing powers of $t$.

For each surviving gap I enumerated all circulant exceptional
tournaments, choosing one of each pair of opposite nonzero offsets.
For $u=9$, four of 16 pass the necessary half-row test above. For
$u=17$, none of 256 pass. It suffices to test row zero because
translation transports the binary equation. This exclusion at
5996 holds for **all signs** on those tournament supports.

There is also an obstruction to a cyclic signing of $P$ for every
regular tournament in both cases. Suppose an order-$q$ symmetry
acts on rows and columns, preserves $A$ and $E$, and is free on
ordinary columns. Signed permutations of odd prime order can be
made unsigned by switching individual rows and columns, since
the product of the signs around each cycle is positive.

The exceptional support $U\otimes J_2$ determines its duplicate row
pairs and column pairs. Distinct tournament rows differ at one of
their two indices, and likewise for columns. The induced permutations
of points need not agree. Here $q$ is prime, $q>k/2$ and $q$ does not
divide $u$. There is a fixed row point. If the columns had a cycle
of length $q$, this row could not meet the cycle since its degree is
$k/2-1<q$. Only $u-q<k/2-1$ columns would remain. Hence all column
points are fixed and so, by distinctness, are all row points.
Odd order prevents any swap within a pair.

Two exceptional rows now have outside dot product divisible by $q$,
since they are constant on the ordinary column cycles. Their internal
dot product is even by the doubled support, with absolute value at
most $k-2<2q$. Orthogonality forces both dot products to vanish.
Compressing the ordinary cycles would give $2u$ orthogonal sign rows
of length $(p+1)/q\equiv2\pmod4$. This is impossible. It rules out
the direct reuse of the simultaneous cyclic symmetry of the blocks
in 2612.10589, Section 3. The argument does not impose symmetry on
an arbitrary solution of the matching lemma.

### Results by order

Every row has zero original 7924 word candidates. The pairs shown
are the arithmetically eligible generalizations $(q,k)$. Tests count
normalized signed pairs for that row, summed over its eligible pairs.
The same computation is reused when a pair recurs. A zero with a
listed pair means that parity eliminated the supports before signs
were enumerated. A surviving field is given as $p$ in the last
column. For each such field the number of exact signings of $P$
with the specified order-$q$ symmetry is zero by the proof above.
No unrestricted search of the large $P$ matrices is claimed.

| Order | $m$ | 7924 applies | $(q,k)$ | Tests | Outcome |
|---:|---:|:---:|:---|---:|:---|
| 3452 | 863 | no | (7,10) | 1592 | $p=853$, no invariant $P$ |
| 3628 | 907 | no | none | 0 | No parameters |
| 3788 | 947 | no | (7,10), (15,18) | 37656692 | $p=937$, no invariant $P$ |
| 4076 | 1019 | no | none | 0 | No parameters |
| 4748 | 1187 | no | none | 0 | No parameters |
| 5276 | 1319 | no | none | 0 | No parameters |
| 5468 | 1367 | no | none | 0 | No parameters |
| 5692 | 1423 | no | none | 0 | No parameters |
| 5708 | 1427 | no | (15,18) | 37655100 | No first pair |
| 5756 | 1439 | no | (11,10), (13,10) | 200 | No first pair |
| 5804 | 1451 | no | none | 0 | No parameters |
| 5884 | 1471 | no | none | 0 | No parameters |
| 5948 | 1487 | no | none | 0 | No parameters |
| 5996 | 1499 | no | (13,18), (19,18) | 169344 | $p=1481$, no cyclic tournament |
| 6236 | 1559 | no | none | 0 | No parameters |
| 6268 | 1567 | no | none | 0 | No parameters |
| 6284 | 1571 | no | none | 0 | No parameters |
| 6316 | 1579 | no | none | 0 | No parameters |
| 6332 | 1583 | no | none | 0 | No parameters |
| 6476 | 1619 | no | (7,10) | 1592 | $p=1609$, no invariant $P$ |
| 6652 | 1663 | no | none | 0 | No parameters |
| 6988 | 1747 | no | none | 0 | No parameters |
| 7148 | 1787 | no | (7,10) | 1592 | $p=1777$, no invariant $P$ |
| 7324 | 1831 | no | none | 0 | No parameters |
| 7388 | 1847 | no | none | 0 | No parameters |
| 7484 | 1871 | no | (7,10), (19,10) | 1592 | $p=1861$, no invariant $P$ |
| 7628 | 1907 | no | (15,18) | 37655100 | No first pair |
| 7716 | 1929 | no | (11,16) | 0 | Parity |
| 7916 | 1979 | no | none | 0 | No parameters |
| 7948 | 1987 | no | none | 0 | No parameters |
| 8108 | 2027 | no | none | 0 | No parameters |
| 8156 | 2039 | no | (7,10) | 1592 | $p=2029$, no invariant $P$ |
| 8252 | 2063 | no | (13,10) | 0 | Parity |
| 8348 | 2087 | no | (15,18) | 37655100 | No first pair |
| 8380 | 2095 | no | (15,26) | 0 | Parity |
| 8396 | 2099 | no | (11,10), (19,10) | 200 | No first pair |
| 8812 | 2203 | no | none | 0 | No parameters |
| 8828 | 2207 | no | (7,10) | 1592 | $p=2197$, no invariant $P$ |
| 9004 | 2251 | no | none | 0 | No parameters |
| 9148 | 2287 | no | none | 0 | No parameters |
| 9356 | 2339 | no | none | 0 | No parameters |
| 9388 | 2347 | no | none | 0 | No parameters |
| 9484 | 2371 | no | none | 0 | No parameters |
| 9596 | 2399 | no | none | 0 | No parameters |
| 9692 | 2423 | no | none | 0 | No parameters |
| 9716 | 2429 | no | (19,36) | 0 | Parity |
| 9836 | 2459 | no | (11,18) | 0 | Parity |

## The partial signing in Theorem 16

There is a restriction on sign choices even though the progression
itself lies beyond the table. In 2612.10590, Section 6.5, Theorem 16,
the proof assigns ten signs of each kind in the changed rectangles
of $M_{10}$. One natural choice, repeating the same split, cannot
extend to the target Gram for large parameters.

Use the notation of that proof, with $g=127$, $c=39e$ and
$8l=273e+s-1$. Fix one changed residue rectangle, a column index
$\alpha'$ in $B_*$, and one pair of seven-coordinates on which
$M_{10}$ is one in that rectangle for neighbours of $\alpha'$.
There are $e/g$ choices for each of $v,v'$ in the two given residue
classes. The twenty row neighbours of $\alpha'$ do not depend on
$v,v'$. If the split depends only on the fixed indices, then the
resulting $20e/g$ by $e/g$ submatrix has identical columns of signs.
Its squared operator norm is $20(e/g)^2$. Every submatrix of an
exact $T$ would have squared norm at most $4l$ because $TT^t=4l I$.
The former grows quadratically in $e$ and the latter linearly
since $s/2\le e/g$. Thus this allowed partial signing fails
regardless of the two unassigned diagonal blocks. Varying the split
within a rectangle is still possible. This argument does not exclude
the support of Theorem 16.

## Reproduction

Run from `math/hadamard/paired-widths` using Bash, Python 3.10 or
later with NumPy, and a C++17 compiler. The recorded run used
Python 3.12 and NumPy 1.26.4. Leave assertions enabled.
Choose an output directory for the generated data. These commands
use the task workspace when run from this checkout.

```sh
out="$PWD/../../../run/reproduction"
mkdir -p "$out"
bash reproduce.sh "$out" > "$out/results.txt" 2>&1
diff -u experiments.out "$out/results.txt"
```

[reproduce.sh](reproduce.sh) gives the individual compilation and
run commands. The comparison should produce no differences.
The `p*k*.npz` files (named, for example, `p13k10.npz`) contain
`W2`, `support` and `partial`. In the partial array an unassigned
cell on the support is zero. The `h*.int8` files are the expanded
Hadamard matrices. The `w*x*` text files give $n,r$, the labelled
witness in consecutive label blocks and the unsigned row pairs.
The last two columns of the skew output count cases deferred
because of nullity and cases passing the current tests. Both must
be zero at the last stage of each run.
