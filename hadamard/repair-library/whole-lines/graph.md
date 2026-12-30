# The list after random line loss

Fix a labelled real Hadamard matrix $H$ of order $n$. Lose
independent uniform sets $R,C$ of $r,c$ rows and columns and
retain their common surviving rectangle. As in [the entry](README.md),
identify completions under independent signed permutations within
the lost rows and within the lost columns. These operations act on
the corner too.

Form a bipartite graph $G$ whose two vertex sets consist of the
closed quadruples contained in $R$ and in $C$, respectively.
A quadruple is closed if the product of its four lines is constant.
Join $Q$ to $P$ exactly when $H[Q,P]$ is Hadamard.

For $r,c\le K n^{1/4}$ with $K$ fixed, with probability tending
to one the completion classes correspond bijectively to the
independent sets of $G$, uniformly in $H,r,c$. In particular,
$z$ vertices on one side alone give $2^z$ classes, while two
vertices joined by an edge give three classes. The empty set
represents the original square. The graph uses the original
square, so this description does not by itself find the list
from the visible rectangle.

## The sign lines in a border

Write $H$ in blocks as
$\left(\begin{smallmatrix}A&X\\ B&D\end{smallmatrix}\right)$,
with $A$ visible and $D=H[R,C]$. For $rc<n$, the rows of $B$ and
columns of $X$ are independent, by the rank argument in the entry.
In particular the coefficient vector of any real sign combination
in either border is unique and rational by elimination.

We use the estimates in the entry under "At the critical scale",
on each axis. Here are the details of the step where a closed
quadruple can occur. Outside an event of probability $o(1)$ the
exceptional row quadruples in $R$ (those with $|T_Q|>1/2$) are
disjoint, and each nonclosed exceptional quadruple has a surviving
column with product opposite in sign to $T_Q$. Here $T_Q$ is the
mean column product on $Q$. On the same event the following
conclusions hold simultaneously for every $x$ with $x^T B$ a
sign row.

If only one coefficient is nonzero it is a sign. Otherwise take
the two largest magnitudes $a\ge b>0$. The largest-pair and tail
estimates in the entry put their indices in a common exceptional
$Q$. Number its indices so these are $1,2$, and put
$e=\sum_{i\notin Q}x_i^2$. We may use the fixed tolerances

$$
 |x_1x_2+T_Q x_3x_4|\le ab/32,\quad
 e\le a^2/32,\quad |\|x\|^2-1|\le a^2/32,\quad
 \sum_{i\notin Q}|x_i|\le1/8 .
$$

The first inequality forces opposite signs on the two summands.
Since $|T_Q|\le1$ and $|x_3|,|x_4|\le b$, both magnitudes are
at least $31a/32$. In particular $b\ge31a/32$. The norm bounds
now give $1\le(4+2/32)a^2$ and
$1\ge(1+3(31/32)^2-1/32)a^2$. Hence every magnitude on $Q$
lies in $[7/16,9/16]$.

Replace these coefficients by their signs times $1/2$ and set the
others to zero. Every surviving coordinate changes by at most
$4/16+1/8=3/8$. The four coefficient signs have product
$-\operatorname{sgn} T_Q$. If $Q$ is nonclosed, at a surviving
minority column the four terms have an even number of negative
signs. Their rounded sum belongs to $\{-2,0,2\}$, impossible
within $3/8$ of a sign. This argument tests only the selected $Q$.

If $Q$ is closed, every column instead gives an odd number of
negative signs. The rounded sum is a sign everywhere. On the
survivors it must equal the initial sign, so independence of the
rows of $B$ forces equality of the coefficients. Conversely every
such choice of signed halves gives a sign row. Thus the complete
list of coefficient lines consists of the coordinate lines and,
on each lost closed $Q$, the signed halves of opposite parity.
The transposed assertion holds at the same time by a union bound.

## Bases and completion classes

The two Gram equations for the known rectangle fix $B^TB$ and
$XX^T$. For example, if $B'$ is another border and $BL=I$, then
$U=B'L$ satisfies $U^TU=I$ and $U^TB'=B$, so $B'=UB$. On the
other axis $X'=XV^T$ for an orthogonal $V$. The corner is forced
to be $UDV^T$. Indeed, these transformations preserve both Gram
equations, and $A(B')^T+X'(D')^T=0$ determines $D'$ since $X'$
has full column rank. Thus one needs two orthonormal bases in
coefficient space whose borders and transformed corner are signs.
Left multiplication of $U,V$ by signed permutation matrices
is exactly the allowed equivalence, by uniqueness of the factors.
These statements include dimensions zero.

On a closed $Q$ there are eight allowed vectors of signed halves,
giving four lines. Representatives of two different lines differ
in two signs, hence are orthogonal. Each line has nonzero inner
product with every coordinate line of $Q$. As the blocks are
disjoint and a basis must span each block, it must take either
all four coordinate lines or all four new lines there. Outside
the blocks only coordinate lines are available. Each basis up to
signs and order is therefore specified by the set of blocks on
which the new lines are taken.

For a representative on $Q$ choose any column pattern $u$ of
$H[Q,*]$ and use the reflection $I-uu^T/2$. Its rows are exactly
one representative of each new line, since it is orthogonal and
each row of doubled entries has product $-T_Q$. The reflection
negates precisely those columns equal to $\pm u$ on $Q$, fixing
the others by parity. This is the closed quadruple switch of
Orrick, arXiv:math/0507515v4, Section 3.2, Proposition 3.2.
Use the analogous reflection on each selected column block.

## The corner test

Where at most one chosen block acts, entries remain signs. For
a chosen row block $Q$ and column block $P$, put $K=H[Q,P]$.
Its columns have common product $\sigma$ and its rows common
product $\tau$. Up to column signs, the possible columns are

$$
 (1,a,b,\sigma ab)^T,\qquad a,b\in\{1,-1\}.
$$

After making the first row positive, every row product is
positive, since that normalization multiplies each by $\tau$.
Thus the counts with $a=-1$ and with $b=-1$ are both even.
Together with total count four, this says the multiplicities
of all four patterns have the same parity. They are odd exactly
when each occurs once, which is exactly when $K$ is Hadamard
because the four patterns are mutually orthogonal.

The row reflection flips one pattern class in this corner, even
if that class is empty. The product of each row of the corner
therefore stays $\tau$ in the even case and becomes $-\tau$
in the odd case. A column reflection on $P$ uses a vector $v$
with product $\tau$. A sign row $w$ of product $\tau$ gives
$w v=0$ or $\pm4$, so it is fixed or negated. For product
$-\tau$ the dot product is $\pm2$, giving only even entries
after reflection. Thus simultaneous selection is possible
precisely for nonedges. Distinct pairs of chosen blocks test
disjoint submatrices. This proves necessity and sufficiency,
and the basis description proves the bijection.

## The Walsh limit

Let $H_{xy}=(-1)^{x\cdot y}$ on $\mathbf F_2^k$, $n=2^k$,
and suppose $r/n^{1/4}\to u$ and $c/n^{1/4}\to v$. Order the
vertices on each side uniformly and independently given the graph.
In the limit their numbers are independent Poisson variables with
means $\alpha=u^4/24$ and $\beta=v^4/24$. Given the numbers, the
edges are independent with probability $3/8$. Equivalently, for
each fixed zero-one matrix $F$ of size $a$ by $b$ with $m$ ones,
the probability of these sizes and this ordered incidence matrix
tends to

$$
 e^{-\alpha-\beta}\frac{\alpha^a}{a!}\frac{\beta^b}{b!}
 (3/8)^m(5/8)^{ab-m}.
$$

The limiting list size is the number of independent sets of this
random graph. The displayed masses sum to one, so pointwise
convergence on this countable space gives convergence in total
variation by truncating to a finite set of arbitrarily large
limiting mass. Apply the independent-set count and the preceding
probability bound for the bijection. This argument asserts no
convergence of the mean list size.

### Removing the specified planes

The closed quadruples are exactly sets of four distinct labels
summing to zero, since the dot product is nondegenerate. They
are affine planes. On either axis intersections of distinct
lost planes have probability $o(1)$ by the overlap bound in
the entry. Count the disjoint case directly. More precisely, let
$N_F(R,C)$ count the pairs of orderings of the two complete
families of lost planes that give $F$. Set it to zero if the
sizes are wrong or if two planes on the same side intersect.
The mass to be estimated is
$$
 \frac{\sum_{|R|=r,\ |C|=c}N_F(R,C)}
 {\binom nr\binom nc a! b!}.
$$
Its difference from the requested probability is at most the
probability of an intersection on either side.

On the row side suppose $r\ge4a$. Choose $a$ independent uniform
triples $(t_i,x_i,y_i)$ of binary vectors and an independent
uniform $(r-4a)$-set $S$. Use the four slots

$$
 t_i,\quad t_i+x_i,\quad t_i+y_i,\quad t_i+x_i+y_i
$$

for plane $i$. Require that all slots are distinct and avoid
$S$, and that the only closed quadruples of their union with
$S$ are the specified planes. Make the independent construction
on the column side with $b,c$. Require incidence matrix $F$.

To recover the probability in the original experiment restricted
to disjoint planes, multiply the probability of these requirements
by the two factors $D(n,r,a)$ and $D(n,c,b)$, where

$$
 D(n,r,a)=\frac{n^{3a}\binom n{r-4a}}
 {24^a a!\binom nr}
 =\frac{n^{3a}(r)_{4a}}{24^a a!(n-r+4a)_{4a}}.
$$

Indeed each ordered family on a given lost set has a unique
remainder and $24^a$ descriptions, since any ordering of the four
points determines one triple per plane. Uniform ordering of the
vertices contributes the factorial.

For each fixed $j$, if $z/w\to t$ and $w\to\infty$ with $z$ a
nonnegative integer, then $(z)_j/w^j\to t^j$ by taking the limit of
each factor. Apply this to $(r)_{4a}$ with $w=n^{1/4}$ and to
$(n-r+4a)_{4a}$ with $w=n$. The row factor tends to $\alpha^a/a!$
and the column factor to $\beta^b/b!$. If there are too few slots
for some positive requested count, the disjoint event is empty and
the corresponding limit is zero along that subsequence. A requested
count zero uses factor one.

For fixed $S$, a collision involving a slot costs $1/n$ per
pair. Any four distinct positions involving a slot, other than
one prescribed group, use a nonempty proper subset of some
group. The sum of any such subset is a nonzero linear form in
its three independent vector variables. This holds for one
point, two different points, or three points since the sum of
all four is zero. Thus the probability that the four labels sum
to zero is $1/n$, even with $S$ fixed. There are
$O_a((r+1)^3)$ choices to check, including collisions. Their
total probability is $o(1)$, also on the column side. This bound
is unconditional on the desired edges, so imposing those edges
changes the absolute error by at most the same amount.

We are left with avoidance in the two remainder sets and the
incidences of the sampled directions. The three events are
independent. The avoidance law in the entry applied at sizes
$r-4a,c-4b$ gives the product $e^{-\alpha-\beta}+o(1)$.

### Pairings of directions

Translating either plane to the origin changes only row or
column signs of its corner. On the direction spaces its corner
is a character table exactly when the binary matrix of the four
pairings of the two ordered bases is invertible. A singular
pairing repeats a row, while a nonsingular one gives all four
distinct characters, hence orthogonal rows.

The $2a$ independent uniform row direction draws are linearly
independent except with probability at most
$\sum_{i=0}^{2a-1}2^i/n$. Given independence, the map taking a
column vector to its pairings with these directions is onto
$\mathbf F_2^{2a}$, hence has equal fibres. Applying it to the
$2b$ independent column directions gives $4ab$ independent fair
bits. The disjoint two by two matrices are invertible with
probability $3\cdot2/16=3/8$ each. One may test this determinant
even on degenerate draws, since any degenerate plane has a
collision already charged above. This gives the edge factor
and finishes the limit.
