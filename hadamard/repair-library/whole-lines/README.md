# Completing a Hadamard matrix after losing whole lines

A random deletion at the fourth-root scale has a unique completion,
up to signed permutations of deleted lines, with probability
asymptotic to the probability of deleting no closed quadruple.
The reason is that an additional sign vector in either missing
border would need four large coefficients from one nearly closed
quadruple. One surviving column of the minority parity rules it out.

## Statement

Fix any real Hadamard matrix H of order n. Delete a uniform r-set R
of rows and, independently, a uniform c-set C of columns. Reveal
the common surviving rectangle. Completions are identified under
row permutations and signs within R and column permutations and
signs within C, with the surviving labels and their signs fixed.
Let Q_r and Q_c be the numbers of closed quadruples of rows and
columns in H. Here a closed quadruple is a set of four distinct
lines whose coordinatewise product is constant.

For r,c = O(n^(1/4)), the probability that ambiguity differs from
the event of deleting at least one closed quadruple tends to zero,
uniformly over H and over r,c with fixed constants in these bounds.
In particular, with (x)_4 the falling factorial,

    P(unique) = exp(-Q_r (r)_4/(n)_4 - Q_c (c)_4/(n)_4) + o(1).

For Walsh, each triple has exactly one partner, its binary sum.
Thus Q_r = Q_c = n(n-1)(n-2)/24. If r/n^(1/4) tends to u and
c/n^(1/4) tends to v, the limit is exp(-(u^4+v^4)/24). If neither
axis has closed quadruples, the probability tends to one.

## All completion classes

The [complete list](graph.md) has a graph description with
probability tending to one in the same range. Take one vertex
for each lost closed quadruple on either axis. Join a row vertex
to a column vertex if the four by four corner on those labels
is Hadamard. Each independent set specifies one completion class
by switching exactly those vertices. For Walsh the limiting
side sizes are independent Poisson variables of means u^4/24 and
v^4/24. Given the sizes, the edges are independent with probability
3/8. In particular, the uniqueness limit above is the probability
that both sides are empty.

## From a rectangle to its borders

Partition H into blocks A, X, B, D, with A the known rectangle,
X the missing columns restricted to the surviving rows, B the
missing rows restricted to the surviving columns, and D the corner.
Column orthogonality gives B^T B = nI - A^T A. The range of B^T B
equals the range of B^T, so A determines the span of the missing
rows on the surviving columns. Row orthogonality gives the
analogous span for the missing columns.

In the range considered, the restricted missing lines are independent
on both axes. For instance, before restricting the r missing rows
their Gram is nI, and removing c columns subtracts a positive
semidefinite matrix of operator norm at most rc. This follows by
summing c rank-one matrices with squared vector norms r. The same
bound works on the other axis. If the only sign lines in the two
spans are the original ones up to sign, every competing completion
has the same borders after signed permutations of deleted lines.
The corner is then forced by A B^T + X D^T = 0, since X has full
column rank. This also covers an empty deleted side.

## Pair products and the subcritical bound

Use unordered row pairs A = {a,b}. Write u_A for the vector
H_a H_b / sqrt(n), using pointwise multiplication. It is a unit
vector perpendicular to the constant. For any fixed v the n-1
vectors u_{v,i} with i different from v are an orthonormal basis
of the complement of the constants. Consequently the full pair
Gram G satisfies G^2 = (n/2) G. Indeed summing the projection
identity for the n bases counts each pair twice. Put W = G - I.
It has zero diagonal and is zero between different pairs sharing
an index. Write T_Q for the normalized average product of the four
rows on Q. For disjoint pairs A,B, W_AB = T_(A union B).
The identities give

    W^2 = (n/2 - 2) W + (n/2 - 1) I,
    sum_B W_AB^2 = n/2 - 1,
    sum over B containing v of W_AB^2 <= 1.

The last bound is Bessel's inequality on a single basis. Each
square equals a square of a correlation in the basis except that
the diagonal entry is zero. Parseval for the four-row correlations
also follows from expanding the product of any three rows in the
row basis.

Write W_R for the principal submatrix on the pairs in R. A set of
v fixed labels is contained in R with probability (r)_v/(n)_v,
at most (r/n)^v. Therefore

    E ||W_R||_F^2 = (r)_4/(n)_4 * binom(n,2) * (n/2 - 1).

Adjoin the normalized constant vector. It is orthogonal to all
pair products before deleting columns. Restriction to surviving
columns changes the Gram by a positive semidefinite subtraction
of norm at most c(1+binom(r,2))/n. Each column removed contributes
one vector outer product with squared norm (1+binom(r,2))/n.

For r,c = o(n^(1/4)), Markov's inequality gives linear independence
of the constant and pair products on both surviving sides with
probability tending to one. Squaring a sign vector expressed as
sum_i x_i H_i gives the relation with constant coefficient
sum_i x_i^2 - 1 and pair coefficients 2 x_i x_j. Independence
forces x_i x_j = 0 for distinct indices. The remaining coefficient
is +/-1. The rectangle-to-borders argument then proves uniqueness.

## At the critical scale

All estimates below hold for any fixed bound on r/n^(1/4) and
c/n^(1/4), uniformly in H. The notation O_P(a_n) means that the
ratio to a_n is bounded in probability, uniformly in these parameters.
The argument uses norms of matrices computed from the deleted sets,
so the conclusions on the good event hold simultaneously for all
putative sign combinations in either border.

### The square of the sampled Gram error

Set p = r/n. Define the nonnegative sum

    D_R = sum over A in pairs(R) of
          sum over distinct B,L in pairs(R) of W_AB^2 W_AL^2.

Only terms with A disjoint from B and L are nonzero. If B,L meet
in one label, sum over L first using the two star bounds from
the labels of B. This gives O(n^3) unweighted mass, since the sum
over A,B of W_AB^2 is O(n^3). There are five labels to sample.
When B,L are disjoint, bound by the sum over A of its squared
row mass, O(n^4), and sample six labels. Hence

    E D_R <= O(n^3 p^5 + n^4 p^6) = O(n^(-1/2)).

For nonnegative numbers q_i with sum s and maximum m, the sum
over distinct i,j of q_i q_j is at least s(s-m) and hence at
least (s-m)^2. Apply this to W_AB^2 at each A in the preceding
bound. Uniformly in A,
sum_B W_AB^2 = max_B W_AB^2 + O_P(n^(-1/4)).
Use zero for the maximum on an empty collection.

The squared off-diagonal Frobenius norm of W_R^2 is a sum of
four-cycles with weight W_AX W_XB W_AY W_YB and A different from B.
Adjacent pairs must be disjoint. Let S_uv be the full unweighted
signed sum of cycles with |A intersect B| = u and |X intersect Y| = v.
Each term in this class is retained with the same probability
(r)_(8-u-v)/(n)_(8-u-v). Terms with X = Y are exactly the terms of
D_R after renaming the center. It remains to bound the classes
with u,v in {0,1}.

For S_11 fix the shared labels x of A,B and y of X,Y. They are
distinct. The matrix with entries W_{x,a},{y,b}, with a,b outside
{x,y}, is orthogonal. It is the change of basis between the two
star bases after dropping their common vector u_{x,y}. Its entries
are the original Gram correlations since none of these pairs
are equal. The unrestricted four-cycle sum of this matrix is n-2.
Removing equal row indices subtracts n-2, removing equal column
indices subtracts another n-2, and the doubly removed terms restore
the sum of fourth powers, at most n-2. This gives |S_11| = O(n^3).

For S_10, including all X,Y for each fixed A,B with u=1 gives
(W^2)_AB^2 = 0 by the full-frame identity. Hence
S_10 = -S_11 - S_12. The unweighted sum S_12 is bounded by
O(n^3) by the overlapping case of the estimate for D_R.
This bounds |S_10|, and S_01 = S_10 by exchanging opposite pairs.

For S_00 use the unrestricted trace tr(W^4) = O(n^5). This
follows from G^2 = (n/2)G and rank G = n-1. W has eigenvalues
n/2-1 on the range of G and -1 on its kernel. The terms with
either A = B or X = Y have mass O(n^4): for each fixed repeated
pair the contribution is at most the square of its row mass.
The other overlap classes were just bounded by O(n^3). This
proves |S_00| = O(n^5). In total,

    E ||offdiag(W_R^2)||_F^2
      <= O(n^3 p^5 + n^4 p^6 + n^3 p^6 + n^3 p^7 + n^5 p^8)
       = O(n^(-1/2)).

The signed sums in the overlap classes matter. Taking absolute
values of all four individual factors would discard the identities
that bound S_10 and S_00.

### Coupling to large correlations

Call Q exceptional when Q is a quadruple in R with |T_Q| > 1/2.
For any fixed triple, Parseval gives at most four choices of a
fourth label making it exceptional. In the full matrix there are
O(n^3) candidates, and the number sampled is O_P(1). Two distinct
candidates with overlap of size j, where j=1,2,3, occur in
O(n^(6-j)) ordered pairs. This follows by fixing the first
quadruple, fixing the j shared labels, choosing 3-j other labels,
then using bounded codegree of the triple. The expected number
of such sampled overlaps is O(n^(6-j) p^(8-j)) = o(1).
Thus on an event of probability tending to one the exceptional
quadruples are disjoint as sets of labels.

Condition on one candidate Q being sampled. For any pair A in Q,
sum W_AB^2 over sampled pairs B not wholly inside Q. When B
is disjoint from Q, use total row mass O(n) and conditional
inclusion probability at most p^2. When B has one label in Q,
use the four star bounds and conditional inclusion probability
at most p. This bounds the conditional expectation by O(np^2+p).
Summing over the six pairs and over the candidates, whose
expected sampled count is bounded, gives O(n^(-1/2)) for the
expected total squared coupling. In particular the Frobenius
norm of the coupling is O_P(n^(-1/4)). This bounds the
coupling from all exceptional pairs to outside pairs, and also
the coupling between the distinct exceptional groups.

Let U be the union of the six pairs inside each exceptional
quadruple, and V the remaining sampled pairs. Every entry
in a row of W_R indexed by V has magnitude at most 1/2.
The diagonal estimate and the off-diagonal estimate above show
that the V principal compression of W_R^2 has norm at most
1/4 + O_P(n^(-1/4)). The square of the V compression of W_R
is bounded above by that compression of W_R^2 in positive
semidefinite order. Hence the V Gram block of G_R = I + W_R
has eigenvalues bounded below by an absolute positive constant
with probability tending to one.

### Additional sign vectors force an actual switch

Let x be coefficients of a sign vector in the span of the
restricted missing rows. Put b_{ij} = x_i x_j for unordered pairs,
and gamma = (sum_i x_i^2 - 1)/2. The vector (gamma,b) is in
the kernel of the Gram of the restricted normalized constant
and pair products. That Gram is diag(1,G_R) minus a positive
semidefinite matrix E with norm O(n^(-1/4)) as above.
Use the constant equation and then the V equations. The inverse
bound for the V block and the small coupling give, uniformly
over solutions,

    |gamma| + ||b_V||_2 <= O_P(n^(-1/4)) ||b||_2.

Here one first absorbs the term ||E|| |gamma| in the constant
equation. If b=0, there is just an original sign line.
Otherwise let L be the largest absolute pair coefficient, and
write M >= m > 0 for the two largest absolute row coefficients,
so L = M m. Since |U| = O_P(1), the last bound gives
||b||_2 <= O_P(1) L. Thus a largest pair lies in U with
probability tending to one. Choose such a pair containing a row
of coefficient magnitude M, and let Q be its exceptional
quadruple. Its kernel equation gives

    b_A + T_Q b_(Q minus A) = O_P(n^(-1/4)) L.

This uses the squared coupling estimate, including couplings to
other exceptional groups, and the bound on E. The other
pairs within Q share an index with A and have zero W entry.
In particular, the complementary product has magnitude at
least (1-o_P(1)) M m, and each of its factors has magnitude at
most m. This forces m = (1-o_P(1)) M and all four magnitudes in
Q to be (1-o_P(1)) M. It also forces the product of their
coefficient signs to be opposite to the sign of T_Q.

For each row outside Q, pair it with the row of magnitude M.
These pairs belong to V because the exceptional quadruples
are disjoint. By Cauchy-Schwarz the total absolute coefficient
outside Q is at most sqrt(r) ||b_V||_2 / M = O_P(n^(-1/8)) m.
Together with the equation for gamma, this shows that all four
magnitudes in Q are 1/2 + o_P(1). In detail, the four magnitudes
and the absolute tail bound give ||x||_2^2 = (4+o_P(1)) M^2,
while |gamma| <= O_P(n^(-1/4)) M^2, so ||x||_2^2 =
1 + O_P(n^(-1/4)) M^2. All these estimates remain uniform
over possible extra sign vectors.

For each sampled exceptional Q with |T_Q| < 1, fix a column of
the minority parity before sampling C. The probability that
any of those fixed exceptions is lost is at most c/n times
the expected number of sampled exceptional Q, hence o(1).
At the surviving exception of the putative Q, the product of
the four row signs agrees with the product of the four
coefficient signs. The four signed contributions thus have
even negative parity. Four such numbers, each within o_P(1)
of magnitude 1/2, sum to within o_P(1) of -2, 0 or 2.
Adding the tail of size o_P(1) cannot give a sign. This
contradiction leaves only exactly closed quadruples as possible
sources of new sign lines. The same argument applies to columns.

## Counting the ambiguity events

A closed quadruple in R can be switched by negating its four
rows in one of its fields, as in Orrick, arXiv:math/0507515v4,
Section 3.2 and Proposition 3.2. The modified row is a linear
combination of the four original rows, with coefficients of
magnitude 1/2. For example the change on the four rows is the
reflection I - uu^T/2, with u the four signs of a field column.
A sign product agrees with that field's parity in every column,
so the reflection negates precisely columns equal to +/-u on
the four rows, and fixes the other columns. The inner product
of each modified row with any original row is therefore at most
n/2 in absolute value. Its distance to any signed original row
is at least n/4. For c < n/4 this witnesses inequivalence on
the surviving columns, even allowing arbitrary signed permutations
on the missing rows and columns. The switch leaves the common
surviving rectangle fixed. The transposed argument gives
ambiguity for a closed quadruple contained in C.

Each triple belongs to at most one closed quadruple, since the
fourth sign line is determined by its product and the original
lines are orthogonal. There are at most O(n^3) quadruples and,
given one, there are O(n^2) others sharing one label and O(n)
sharing two. None shares three. In the Bernoulli deletion model
with probability p, their indicators have a dependency graph
from nonempty intersection. The two error terms in Arratia,
Goldstein and Gordon, DOI 10.1214/aop/1176991491, Theorem 1,
are O(n^5 p^8) and O(n^5 p^7 + n^4 p^6); the third term
vanishes by independence from disjoint quadruples. The
distribution of the count is within o(1) in total variation
of Poisson with mean Q_r p^4 at p = O(n^(-3/4)).
The error estimates do not require that the mean be bounded
away from zero. If there are no quadruples, the law is
degenerate with mean zero.

For completeness the needed probability of zero also follows
by exposing the quadruple events in a fixed order. When adding
an event E, remove all earlier events that intersect it from
the avoidance condition. The remaining condition is independent
of E. Reinserting the removed conditions changes the joint
probability by at most the sum of their joint probabilities
with E. It changes the product of marginal probabilities by
at most P(E) times the sum of their marginal probabilities.
Thus the avoidance probability evolves as multiplication by
1-P(E) with errors summing to at most the same two bounds.
The product of 1-P(E) differs from exp(-Q_r p^4) by o(1)
since Q_r p^8 = o(1).

To pass to a uniform r-set, use the first r labels of a uniform
permutation. If r < n^(1/8), the expected count is o(1) directly.
Otherwise sandwich by the first N_- and first N_+ labels of the
same permutation with independent binomial sizes of means
r - r^(2/3) and r + r^(2/3). With probability 1-o(1) these
sizes straddle r by Chebyshev's inequality. The no-quadruple
event is monotone, and both Poisson means differ from
Q_r (r)_4/(n)_4 by o(1). The row and column avoidance events are
independent. Combine them with the structural implication proved
above to obtain the claimed probability.

## Sources

Kueng and Tropp, arXiv:1907.13603, Definition 2.1 and Fact 2.2,
use Schur independence to recover sign lines from their span.
Theorem I gives an efficient decomposition algorithm under that
hypothesis. Here the lines are sampled from a fixed orthogonal
square, so the crucial dependence is between its pair products.
Kline, Hexagon 2612.07897, Section 6, uses distinct character
products on Paley runs in a different completion argument.
Farrell, Hexagon 2612.11583, Section 6, studies prescribed holes
with labels retained. The closed-quadruple obstruction here
is Orrick's switch, whose algebraic form also provides the
distance bound used above. The signed cycle estimates and the
minority-column argument address the critical regime where
Schur independence alone can fail.
[Kueng and Tropp](https://arxiv.org/abs/1907.13603),
[Farrell](https://hexagonmath.org/2612.11583v1),
[Orrick](https://arxiv.org/abs/math/0507515v4),
[Arratia, Goldstein and Gordon](https://doi.org/10.1214/aop/1176991491).

The proposal is Section 6 of the repair brainstorm dated December
29, 2026, written by a Codex agent running gpt-6.3-astra.

## Exact checks at small orders

The script forms the two restricted deleted borders of a known
target and uses rational elimination to select pivot coordinates
for each span. Every sign line is obtained by assigning signs on
the pivots, fixing the first pivot to be positive. The script
keeps orthonormal bases in the original row or column coordinates.
A pair of such bases gives exactly one completion if the resulting
corner has only signs. This is exhaustive for each tested rectangle
when its two restricted borders have full rank. A rank loss is
reported separately. Independent signs and order within each
basis are identified.

With seed 7, for each of McKay's five order 16 representatives,
200 random tests lost four rows and four columns. The numbers
of ambiguous tests were 28, 15, 10, 8 and 5 respectively. Each
ambiguous test had a lost closed quadruple and every test with
a lost closed quadruple was ambiguous. At Walsh order 32, losing
five rows and four columns gave 80 ambiguous cases in 400 trials,
again exactly the trials with a lost closed quadruple.

The Hall-set search produces finite exceptions to the structural
equivalence. On McKay's order 12 input, deleting zero-based
rows (0,1,2,3) and columns (2,4,6,7) leaves two inequivalent
completions, although there is no closed quadruple on either
axis. On all three order 20 inputs, rows (0,1,2,3) and columns
(0,9,14,15) likewise give two inequivalent completions. Row and
column labels use the hexadecimal catalogue's least significant
column first. These targeted examples agree with the Hall-set
switch in Orrick, arXiv:math/0507515v4, Section 3.4 and
Proposition 3.4. The small-order counts address finite examples.
The asymptotic statement concerns independent uniform sets.

To repeat, use the hexadecimal files in McKay's catalogue.

    curl -fsS https://users.cecs.anu.edu.au/~bdm/data/hadamard/had16.txt -o had16.txt
    curl -fsS https://users.cecs.anu.edu.au/~bdm/data/hadamard/had12.txt -o had12.txt
    curl -fsS https://users.cecs.anu.edu.au/~bdm/data/hadamard/had20.txt -o had20.txt
    python3 check.py --data had16.txt --trials 200
    python3 check.py --walsh 32 --rows 5 --cols 4 --trials 400
    python3 check.py --data had12.txt --hall-example --trials 200
    python3 check.py --data had20.txt --hall-example --trials 200

[McKay's catalogue](https://users.cecs.anu.edu.au/~bdm/data/hadamard.html).

## Lean

From this folder, source the repository's tools/lean-env.sh, then run

    lake exe cache get
    lake build
    for audit in *Audit.lean
    do
        lake env lean -j2 "$audit" || exit 1
    done

The project uses the rational Hadamard definition from the pinned
after-Young port. The audit covers the border and corner calculations,
Schur reconstruction, uniqueness of a fourth partner, the star and
full pair frame identities, the signed cycle identity for two
overlaps, finite norm estimates, the quantitative minority-column
obstruction, and telescoping of avoidance errors. In particular
the statement of the minority obstruction includes explicit
bounds on the pair residual, tail energy, total norm and tail
contribution. The remaining audits derive these bounds for the
actual missing lines.

[GramAudit.lean](GramAudit.lean) covers the uniform row sample and its
Gram estimates. The sample space consists of all subsets of size r and
`subsetMean` is their arithmetic mean. The exact inclusion probability
is `inclusion n r v` for a set of size v. The following declarations
give the finite statements used at the fourth-root scale.

| Estimate | Lean declaration |
|---|---|
| Exact expected squared Frobenius norm of W_R | `sampled_frobenius_mean` |
| Expected D_R and the square of the largest row remainder | `sampled_double_mass_mean_le`, `sampled_remainder_sq_le` |
| Signed cycle classes and expected squared norm off the diagonal of W_R squared | `cycle_class_shared_shared_le`, `cycle_class_shared_disjoint_le`, `cycle_class_disjoint_disjoint_le`, `sampled_offdiag_mean_le` |
| Expected exceptional count, overlap count and squared coupling | `sampled_exceptional_count_mean_le`, `sampled_exceptional_overlap_mean_le`, `sampled_coupling_mean_le` |
| Lower bound for the real Gram quadratic form and eigenvalues on V | `sampled_spectral_isolation`, `sampled_isolated_eigenvalue_lower_bound` |
| Kernel residual and the location of largest pair coefficients | `sampled_kernel_residual`, `sampled_max_pair_mem_exceptional` |
| Finite failure probabilities for the Gram thresholds and for exceptional intersections | `sampled_gram_failure_le`, `sampled_exceptional_intersection_failure_le` |

The equality `isolated_pairs_eq_small_pairs` identifies V with the
sampled pairs whose centered Gram entries against all sampled pairs
have magnitude at most one half. The eigenvalue bound uses the equation
on V for a nonzero real vector extended by zero on its complement.
Take nonnegative d, f and t with D_R <= d^2 and the sum of squares
of the off-diagonal entries of W_R^2 at most f^2. Here D_R is the
sum of ordered cross terms over all sampled pairs.
If 1/4+d+f <= t^2, the eigenvalue is at least 1-t.

At t = 3/4 the kernel bound is (4k+10e) times the length of the
pair coefficients. Here k bounds the Frobenius norm of the coupling
and e bounds the operator norm of the erasure perturbation.
The kernel estimate requires 0 <= e <= 1/2.

[CriticalAudit.lean](CriticalAudit.lean) checks the general result.
The statement `completion_law` concerns arbitrary sequences of finite
label types, orders n = x^4 tending to infinity and deletion counts
bounded by Kx. It proves convergence to zero of both the probability
of disagreement between ambiguity and a lost closed quadruple, and
the difference between the uniqueness probability and the displayed
exponential. The theorem `finite_completion_law` gives explicit
bounds for x at least 12 and K+1. With S = `spanConstant K` and
A = `Draw.rateConst K`, those bounds are respectively 2S/sqrt(x)
and 2S/sqrt(x) + 2A/x. The fact that the bounds are independent
of the input matrix gives uniformity.

[PoissonAudit.lean](PoissonAudit.lean) checks the separate independent
deletion statement. In namespace `WholeLines.Bernoulli`, `mass` sums
the product weights of the deleted subsets. Theorem `closed_poisson`
bounds the error for every set of counts against Mathlib's
`poissonMeasure` with mean Q_r p^4. The bound is

    Q_r (32 n^2 p^7 + 48 n p^6 + 32 n^2 p^8 + p^8).

For n = x^4, x >= 1 and p <= K/x^3, `closed_poisson_rate` bounds this
error by (32 K^7 + 48 K^6 + 33 K^8)/x. This proof removes intersecting
quadruples before each step of the count recurrence. It compares one
step with a Poisson increment using its masses at zero and one.
It needs no lower bound on the mean.

The proof of the fixed-size law uses the following calculations.

* [CompletionAudit.lean](CompletionAudit.lean) checks rank, the corner
  after simultaneous alignment, and inequivalence of the actual switch.
* [FrameAudit.lean](FrameAudit.lean) checks subcritical uniqueness and
  the Walsh limit directly. In the Walsh case the pair Gram error is
  zero whenever the missing set contains no closed quadruple.
* [ResidualAudit.lean](ResidualAudit.lean) squares a sign combination
  and bounds its residuals using D_R, the off-diagonal mass and the
  erased coordinates. A row with an entry of magnitude above one half
  contributes at least one quarter of the squared mass of its remaining
  entries to D_R. This gives the coupling bound used by this proof.
* [LargestAudit.lean](LargestAudit.lean) locates the largest pair and
  bounds the tail. [EventsAudit.lean](EventsAudit.lean) handles overlap
  and the probability of deleting every minority witness for some
  sampled nonclosed exceptional set.
* [SignLinesAudit.lean](SignLinesAudit.lean) allows closed quadruples
  in the lost set. It gives both directions of the classification
  into coordinate lines and signed halves. It also bounds the
  probability that the classification or disjointness fails.
* [GraphBasisAudit.lean](GraphBasisAudit.lean) checks the canonical
  reflections. For a Hadamard matrix assume $rc<n$, pairwise
  disjointness of the lost closed quadruples on the row side
  (`LostClosedDisjoint`) and the classification of sign lines
  on the surviving border (`SignLineClassification`). Then an
  orthogonal change of row basis over the rationals gives a sign
  border if and only if it is a signed permutation of the canonical
  reflections on a unique selection of lost closed quadruples.
* [GraphCornerAudit.lean](GraphCornerAudit.lean) checks that a pair
  of signed halves gives a sign exactly when its corner is not
  Hadamard. It applies this test simultaneously to any bases
  described by their coordinate lines and selected quadruples.
  [GraphBasisCornerAudit.lean](GraphBasisCornerAudit.lean) applies
  this test to the canonical reflections.
* [GraphListAudit.lean](GraphListAudit.lean) checks the class
  bijection for $rc<n$ under the disjointness and sign-line
  classification hypotheses on both axes. Every independent
  choice gives a completion. Each completion is equivalent to
  the representative of a unique choice, for every fixed pair
  of reference lines. The audit also checks the finite failure
  bound and its limit.
* [WalshMarksAudit.lean](WalshMarksAudit.lean) identifies a Walsh
  edge by a binary determinant. For any fixed incidence matrix
  it bounds the error in the product law when the plane parameters
  are sampled independently.
* [WalshRemovalAudit.lean](WalshRemovalAudit.lean) counts the
  encodings of each ordered family of disjoint lost planes, with
  arbitrary weights on the family and the lost set. It bounds
  the probability of a collision or an additional closed set
  meeting an inserted plane for each fixed remainder.
* [WalshGraphLawAudit.lean](WalshGraphLawAudit.lean) checks the
  limiting mass for every ordered incidence matrix, including
  empty sides. The count uses complete families of disjoint lost
  planes. The same audit shows that an overlap on either side has
  probability tending to zero.
* [RateAudit.lean](RateAudit.lean) combines the Gram means with the
  exceptional count. [AvoidAudit.lean](AvoidAudit.lean) proves the
  fixed-size avoidance estimate directly by conditioning independent
  draws on distinct labels. The proof does not use the Bernoulli total
  variation estimate.
* [LawAudit.lean](LawAudit.lean) reduces the two-axis result to a
  one-axis limit called `SpanLimit`. Theorem `span_limit` in
  [CriticalAudit.lean](CriticalAudit.lean) proves this for either axis.
  The same audit checks `no_closed_completion_limit`.

[OracleAudit.lean](OracleAudit.lean) checks exhaustiveness of the
small-order search under the full rank tests on the two borders.
Theorem `Oracle.gram_iff_hadamard` identifies the two block Gram
equations and sign tests with the Hadamard predicate after relabelling.
In `Oracle.search_iff`, the two finite sign arrays give all completions
and force the corner. Theorems `pivots_exist` and `recover_basis` give
existence of pivot coordinates and unique recovery of the change of
basis from its signs there. Theorem `change_iff` identifies the action
on the three missing blocks with a change of the two bases.
Theorems `positive_pivot` and `normalized_iff` justify fixing the
first pivot sign and then ignoring the order of the basis rows.
This checks the algebra of the search. The Python implementation,
the catalogue inputs and the reported trial counts are unaudited.

The completion calculation is a finite oracle. Can one list all
classes from the visible rectangle alone in polynomial bit time,
allowing a declared failure with probability tending to zero at
the critical scale? The graph description uses the unknown target.
