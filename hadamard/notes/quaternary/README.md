# Quaternary matrices of order twice an odd integer

The third question in Farrell,
[2612.12670v1, Section 6](https://hexagonmath.org/2612.12670v1),
asks for quaternary Hadamard matrices of order $r=2m$ for a positive
proportion of odd $m$. The signed construction in Farrell,
[2612.12647v1, Theorem 1 and Section 6](https://hexagonmath.org/2612.12647v1),
reaches $4m$ for almost all such $m$. Here we allow any
$Q=R+iS$ with entries in $\{1,-1,i,-i\}$. The equations are

$$
 RR^T+SS^T=rI,\qquad RS^T=SR^T.
$$

We drop the individual weighing identities in the
[matching square question](../matching-quaternary/README.md).
The positive proportion question remains open in these notes.

* With at most three imaginary entries per row, at least one of
  $r-1,r-5,r-9$ must be a sum of two squares for $r>20$. This gives
  density zero. We impose no column bound.
* More generally, any fixed finite list from which all eigenvalues
  of $S^TS$ must come gives density zero. This covers any fixed
  bound on the sizes of the connected components of the imaginary
  support. The proof below also allows a singular $S$.
* [Searching for signs](signs.md) gives a binary parametrization for
  general supports and an exact search for pairs of periodic sequences.
  Two very similar supports give different outcomes at $r=34$.

These are working arguments on paper. No Lean check or claim of
novelty. The two density arguments are independent. The first gives
an explicit arithmetic test without number fields. Multiplying
individual rows and columns by fourth roots is allowed before
applying any test, since the resulting matrix still satisfies the
same equations. Interchanging real and imaginary entries is allowed
as well.

## 1. At most three imaginary entries per row

Let $r=2m>20$, $m$ odd. Assume a quaternary Hadamard matrix has
this property. Put $D=|S|$ entrywise. We first work over $\mathbb F_2$.

### Reduction to an orthogonal binary matrix

Consider two columns. In their entrywise quotient the counts of $1,-1$
are equal, say $a$ each, and those of $i,-i$ are equal, say $b$ each.
Thus $a+b=m$, their products have ratio $(-1)^a$ and their supports
differ in $2b$ places. Write all column weights as $2k_j+w$ for the
same $w\in\{0,1\}$, and the products as $i^w(-1)^{p_j}$. For distinct
columns $j,l$ with overlap $h_{jl}$,

$$
 b=k_j+k_l+w-h_{jl},\qquad
 h_{jl}\equiv1+w+c_j+c_l\pmod2,\qquad c_j=p_j+k_j\pmod2.
$$

If $w=0$, at least $r/4$ columns have weight at most two by the
total weight bound $3r$. Each meets at most four others and must
meet all others of its own $c$ class. Only one class can have size at
most five, a contradiction. So $w=1$. If every column has weight at
least three, all have weight three. Each then meets at most six
others. Two nonempty classes are impossible since each column
must meet all of the opposite class. Thus $D^TD=I$ in this case.

Otherwise take a column with one entry. Its opposite class consists
of the $h\le2$ other columns meeting its row. All singleton columns
are in the original class and occupy distinct rows. Indeed two on
the same row would have opposite classes but identical overlaps
with a third column. Each of the $s$ singleton rows therefore meets
every column in the opposite class and no other column in its own
class besides its singleton.

Multiply the $h$ opposite columns by $i$. This complements those binary
columns and makes the resulting mask $Y$ orthogonal, since all
column weights were odd, each cross overlap changes parity and
within-class overlap parities are unchanged. The $s$ singleton rows
and columns now form isolated pairs. If $h=0$ the original bound on
the rows still holds. If $h=1$ the new row weights are odd and at most
four, so at most three.

For $h=2$, call the two complemented columns special and put
$t=r-s$. The other $t-2$ remaining columns still have weight at least
three. In the original mask, among the $t$ rows no row can meet both
special columns. It would have a single ordinary entry after the
change, forcing a singleton ordinary column by orthogonality. Each
ordinary column must meet each special column in the original mask,
within the remaining rows. Each row meeting one special column can
supply at most two such meetings. Thus at least $t-2$ rows meet one
special column. The number missing both is even, as it is their
overlap after complementation. If two miss both, each of the $2(t-2)$ pairs consisting of one
ordinary and one special column meets exactly once.
For each special column the rows meeting it have disjoint ordinary
supports. Two of these rows would intersect in exactly one position
after complementation. Thus each group has at most one row, so
$t\le4$. In every case the new rows have odd weight at most three.

### Small blocks and their signs

Continue writing $R+iS$ for the resulting matrix. The binary support
of $S$ is now orthogonal with row weights one or three. It splits
up to permutations into singletons and $J_4-I_4$ blocks. To see this,
a singleton forces an isolated column. Among triples, intersection
of size two is transitive on distinct rows since two pairs in a
triple intersect. A family of triples pairwise meeting in two places
either shares a pair or is contained in four points. Indeed, start
with $123,124$. A triple missing the common pair must be $134$ or
$234$, after which every triple lies in these four points.
A shared pair would give duplicate columns. Each connected block
is square by independence of its rows and columns. The only remaining
block consists of all four triples on four points.

Normalize signs on singleton entries of $S$ and on diagonal entries
of $R$ in each four-block to $+1$. Then $S$ is symmetric. Here are
the details for a four-block. Let $s_j$ be the product of the three
signs of $S$ in row $j$. The products of the full quaternary rows in
this block are equal, by the quotient count with $b=1$. Thus the
products of the $r-4$ external signs in two rows agree exactly when
$s_j=s_l$. Since $r-4\equiv2\bmod4$, the external dot is nonzero
modulo four exactly in that case. By $RR^T+SS^T=rI$ this is exactly
when the two shared imaginary positions give a nonzero dot.
The product of the two terms there is $s_j s_l S_{jl} S_{lj}$.
Consequently $S_{jl}=S_{lj}$.

### The arithmetic test

The eigenvalues of $S^2$ are among $1,5,9$. Each eigenspace has
a rational orthonormal basis. For a signed four-block multiply rows
and corresponding columns by signs so the first off-diagonal row
is positive. Up to permutations, overall negation and sign changes,
there are only two cases, according as the other triangle has
all signs equal or mixed. In the first case use $J_4-I_4$. Its
constant unit vector has entries $1/2$, and the three balanced
Walsh vectors divided by two give its orthogonal complement.
In the other case take just one negative edge. Squaring gives
diagonal three and two disjoint off-diagonal pairs of magnitude
two. Each eigenspace has an orthogonal basis $u,v$ of squared norm
two, one sum or difference from each pair. Use $(u+v)/2,(u-v)/2$.

Since $Q$ is square, $R^TR=rI-S^2=RR^T$. Hence $R$ commutes with
$S^2$. In each rational orthonormal basis the restriction of $R$
is a rational square matrix of weight $r-\lambda$. The dimensions
sum to $r\equiv2\bmod4$, so some positive dimension is not divisible
by four. In odd dimension determinants force that weight to be a
square. In dimension two modulo four clear denominators and apply
the [arithmetic argument for weighing matrices](../matching-quaternary/README.md#density-and-the-repair-threshold).
The extra denominator square does not change valuation parities.
Thus at least one of

$$
 r-1,\qquad r-5,\qquad r-9
$$

is a sum of two squares. Each alternative has density zero, by
the same prime sieve with the variable $r=2m$. For example at
$r=218$ the three numbers are $7\cdot31$, $3\cdot71$ and
$11\cdot19$. This rules out the sparse representation only.

## 2. A finite list of squared singular values

Fix a finite set $\Lambda$ of real numbers. The odd $m$ for which
some $Q=R+iS$ as above has every eigenvalue of $S^TS$ in $\Lambda$
have density zero. Here is a proof using the finiteness of the
ideal class group, the unit theorem and the Chebotarev density
theorem. For the simpler bounded-component case one can skip the
ideal class and unit arguments below.

Write $H=S^TS,\ H'=SS^T$. Then

$$
 R^TR=rI-H,\qquad RR^T=rI-H',\qquad RH=H'R.
$$

The spectra of $H,H'$ agree with multiplicity. Discard unused
eigenvalues from $\Lambda$. Since these are symmetric integral
matrices, the remaining numbers are algebraic integers with only
real conjugates. They lie in a fixed totally real Galois field $K$.
We can discard bounded $r$ and assume $r>\max\Lambda$.
For each eigenvalue $\lambda$, $R$ carries its right space (for $H$)
to its left space (for $H'$), multiplying squared lengths by $r-\lambda$.
At least one multiplicity $d$ is not divisible by four.

### Uniform control of Gram determinants

Use the standard dot product on the left $\lambda$-space over $K$.
Its Gram determinant is well defined modulo squares and totally
positive since every embedding is real. Only finitely many such
square classes occur as $r$ varies. For bounded connected components
of the bipartite support of $S$, this is immediate. There are
finitely many possible signed component matrices, including isolated
vertices, and the eigenspace is an orthogonal sum. Each component
determinant matters only to the parity of its multiplicity.

In general, away from the fixed finite set $F$ of primes of $K$
dividing nonzero differences of elements of $\Lambda$, the projector

$$
 \prod_{\mu\in\Lambda,\ \mu\ne\lambda}
 \frac{H'-\mu I}{\lambda-\mu}
$$

is integral. It is self-adjoint and splits the local standard lattice
as an orthogonal direct sum of unimodular lattices. Thus each Gram
determinant has even valuation outside $F$, since a change of basis
contributes a square. There are finitely many square classes with
this property. In the ring of $F$-integers the principal ideal of
such an element is the square of a fractional ideal. Its square
root represents a class in the finite two-torsion of the class
group. Two elements giving the same class differ by a square times
an $F$-unit, and the $F$-units modulo squares are finite by finite
generation.

### Local obstruction and sieve

Adjoin to $K$ square roots of totally positive representatives of these
finitely many classes and take the normal closure $L$ over the
rationals. All conjugates of the roots are real. Hence $L$ is
totally real. The primes $p$ splitting completely in $L$ with
$p\equiv3\bmod4$ have positive density by Chebotarev applied to
complex conjugation in $L(i)$, so their reciprocal sum diverges.
Discard primes below $F$ and fix an embedding into $\mathbb Q_p$
for each remaining $p$.

Fix $\lambda$ and consider orders where its multiplicity $d$ is
not divisible by four. At any such prime the projectors on both
sides give integral direct summands. In local integral bases let
$G,G'$ be their unimodular Gram matrices and $T$ the matrix of
$R$ between them. Then

$$
 T^T G' T=(r-\lambda)G,\qquad \det G'\text{ is a square unit}.
$$

If $v_p(r-\lambda)=1$, taking determinants gives
$v_p(\det T)=d/2$. This excludes odd $d$. Otherwise the rank of
$T$ modulo $p$ is at least $d/2$, by Smith form. Its image is totally
isotropic, so the rank must equal $d/2$. Extending a basis of this
image gives a Gram determinant equal to $(-1)^{d/2}$ times a nonzero
square modulo $p$. This contradicts the square determinant of $G'$
since $d/2$ is odd and $p\equiv3\bmod4$.

For each prime this rules out $p-1$ classes of $m$ modulo $p^2$,
since $2m$ must avoid valuation exactly one at the chosen local
value of $\lambda$. The Chinese remainder theorem bounds the upper
density among odd $m$ by the product of $1-1/p+1/p^2$ over any
finite set of these primes. These products tend to zero. Take the
finite union over $\lambda$.

### What this leaves open

Bounded component size gives a finite list of eigenvalues, even
with arbitrary signs. A fixed row weight bound beyond three need
not give bounded components by binary orthogonality alone.
For example, group $2m$ coordinates into pairs in an odd cycle of
length $m\ge5$. Put ones on the diagonal and at every position
between neighboring pairs. This is $I+(P+P^T)\otimes J_2$ for a
cyclic shift $P$. It is orthogonal over $\mathbb F_2$ because
$J_2^2=0$ there. Each row has weight five and the support is
connected. No quaternary signing is asserted for this example.

The finite-list hypothesis refers to the same list for every order.
A bounded number of eigenvalues whose values vary with $m$ does
not by itself meet that hypothesis.
