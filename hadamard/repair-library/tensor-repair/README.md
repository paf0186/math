# Repair cost after tensoring

Repairing copies jointly can cost less than repairing each copy
separately. The all-ones sign square J of order eight has nearest
distance 22. At factor order twelve, a Hadamard repair of order 96
uses 96 fewer edits than separate repairs. Its normalized cost is
64/3, which is also the optimum of the average-Gram linear program.

For a sign square X of an order admitting a Hadamard matrix, let D(X)
be its nearest Hamming distance. Let D_st(X) be the infimum of
D(B tensor X)/t^2 over Hadamard factors B of order t. Let F(X) be the
minimum expected distance from X over laws of sign squares Y of the
same order with E(YY^T) = E(Y^T Y) = nI. The general inequality is

    F(X) <= D_st(X) <= D(X).

The upper bound follows from t = 1. An attained normalized cost is
available at every further Hadamard multiple by tensoring the repair
and the input with the same Hadamard matrix. In particular the strict
gain for J persists at every such multiple of twelve.

The [Lean inventory](../../near-miss/levels/LEAN-STATUS.md) lists the audited statements,
checked computations and remaining external inputs.

## The relaxation

For any repaired Hadamard H of order tn, multiply its block H_pq by
B_pq to get Y_pq. For each p, summing Y_pq Y_pq^T over q gives tnI,
since B_pq^2 = 1 and this is the diagonal block of HH^T. The analogous
column sum over p is tnI. Uniformly choosing a block therefore gives a
law feasible for F. The block edit counts add to the full count because
removing B_pq preserves disagreement with X.

For coefficient matrices R and C and a scalar l, a pointwise inequality

    l + <R, YY^T> + <C, Y^T Y> <= d(X,Y)

certifies the lower bound l + n tr(R) + n tr(C). It suffices to check the
inequality on the finite sign space. Since the Gram matrices are
symmetric, replacing either coefficient by its symmetric part
preserves the bound. The feasible set is a compact
rational polytope. It contains point masses at Hadamard matrices, and
a linear objective with rational coefficients attains its minimum at
a rational vertex. The Lean infimum over rational finitely supported
laws therefore represents the same value. Repeated tiles in this
formulation can be combined.

For Mark's order-eight matrix, use column pairs (0,2), (1,5), (3,7),
and (4,6), whose products in the input are respectively -4, 4, -4,
and -2. Within each pair twice the number of edits bounds the absolute
change of the inner product. Take the signed direction of each input
inner product, sum the four inequalities, and average over the law.
The four pairs are disjoint, and the mean repaired inner products
vanish. This gives F >= 7. Mark's seven-edit witness then gives
F = D_st = D = 7 and exact distance 7t^2 at every Hadamard factor.
The input and witness come from the deposited proof of Farrell
2612.11970, Proposition 7.1, which gives that tensor distance.
Mark aiXiv 2611.03103, Theorems 7.1 and 7.3, gives the layer method
and the repair.

## The all-ones example

For an order-eight sign tile write s for any column sum. It is even,
so (s-2)(s-4) >= 0. Sum this inequality over columns. The mean of the
sum of the squared column sums is 64 by the row Gram constraint.
It follows that the mean total sign sum is at most 64/3 and the mean
distance to J is at least 64/3. The same proof applies to rows. For the
base distance, integrality already rounds the lower bound up to 22.
Negating column zero of Walsh order eight and then negating all
nonzero indexed rows gives row sums 6,2,2,2,2,2,2,2, attaining 22.

There is a particularly small optimal law. Let A and C be the
circulant sign squares on Z/8 with minus sets {0,4} and {0,1,3}.
They have distances 16 and 24. The off-diagonal autocorrelation of
A is 8 at shift four and zero elsewhere. For C it is -4 at shift
four and zero elsewhere, since the six ordered nonzero differences
of {0,1,3} are all distinct. Thus weights 1/3 and 2/3 give both
required mean Grams and attain 64/3. Averaging the uniformly row
and column permuted two-minus and three-minus regular squares also
works at these weights, because the mean squared line sum is eight.
The two circulants have the additional relation AC^T = CA^T.
Indeed A is symmetric, and summing the length-eight sequence of C
over positions four apart gives a symmetric sequence on Z/4.
This also follows from the explicit Gram checks below.

## Arranging the optimal law

Suppose B = S+T is a sign matrix, where S and T have disjoint support,
and satisfy

    SS^T = aI,    TT^T = cI,    ST^T + TS^T = 0.

Then S and T are the coefficient matrices of a two-variable
orthogonal design. If sign tiles A,C have AC^T = CA^T and
aAA^T+cCC^T = tnI, the square S tensor A + T tensor C is Hadamard.
Its off-diagonal mixed terms vanish by the two displayed mixed
identities. On each tile the de-signing recovers A or C according
to the support of S or T.

For J use the order-twelve design with (a,c) = (4,8). Its four
length-three sequences for the Goethals-Seidel array are

    (x, y, y),  (-x, y, y),  (-y, x, y),  (-y, x, y).

The sum of their periodic correlations at shift one is zero
as a polynomial: the first two cancel their mixed terms, and
each of the last two contributes -y^2. Shift two gives the same
identity. At shift zero the sum is 4x^2+8y^2. Replacing the two
variables by one gives B. Using the two circulants for the inner
tiles gives the order-96 repair. There are 48 tiles of cost 16
and 96 of cost 24. Thus the full cost is 3072, against 3168
for separate repairs. The label order and the four-block array
are specified in the Lean witness and in the verifier.

The Goethals-Seidel array for four complementary sequences on a
finite abelian group is reviewed in Alvarez et al., Mathematics
8 (2020), 24, Section 1, equations (1) and (2). The two-variable
substitution is a case of the orthogonal design calculation. The
new comparison here is the exact repair cost. The form with two
tiles at equal weight and factor two uses a Hadamard block
[[A,C],[C,-A]]. It is equivalent to the realification of the
quaternary matrix (A+C)/2 + i(A-C)/2. See Heikoop et al.,
Bulletin of the ICA 90, pp. 50 to 51, for the Cohn and Turyn doubling.

For the binary translation proposal, take B_pq = (-1)^(p dot q)
and Y_pq = A_(p+q). Comparing the p and p+s block rows gives,
up to a common sign, the sum

    sum_z (-1)^(s dot z) A_z A_(z+s)^T.

The mean row Gram and the vanishing of these sums suffice.
If s dot s = 1 and the translated products in each pair are
equal, each pair z,z+s cancels. More generally, the same proof
works with any bilinear sign character in place of the dot
product. A dyadic factor cannot attain 64/3 exactly, since
64t^2/3 is not an integer for a power of two. The two-tile optimum
above has unequal weights and uses the order-twelve design
instead of a dyadic translation.

## Small factors and the equality constraint

At factor two, no gain for J is possible. In any block row with t
tiles, the column-sum inequality and its block row Gram give a
de-signed total sign sum at most 64t/3. The total in each block row
is divisible by four. In fact the eight full rows have the same
parity of negative counts, because orthogonal rows differ in 4t
positions. De-signing tiles preserves that parity, as each tile is
eight entries wide. The aggregate bound at t = 2 rounds down to
40 per block row, giving at least 88 edits, which is the separate
repair cost. At t = 4 the bound is 84 per block row, leaving
overall excess 324, 328, 332 or 336 as possible strict gains.

The gap in the column-sum proof is the expected sum of
(s-2)(s-4) over columns, divided by twelve. The row version gives
the same gap. A line outside {2,4} contributes at least eight.
Consequently a law of value 64/3 plus epsilon assigns probability
at most 3 epsilon to tiles having any line outside {2,4}. The
order-96 construction attains this condition with every tile in
the equality set.

It remains open whether F = D_st for arbitrary X. The result for
J shows that the mixed-product constraints do permit exact
attainment for at least one nontrivial optimum. Diakin 2612.00559,
Theorem 2 and Section 6, and 2612.10770, Part II, Theorem 1 and
Section 2, separate fractional Gram feasibility from simultaneous
completion in related partial-array problems. Those obstructions
do not give a gap for this tensor infimum.

## Computation and Lean

Run `python3 verify_witness.py` with NumPy. It reconstructs the
order-twelve factor and the order-96 witness from fixed data,
checks both Grams and all tile line sums, and counts the edits.
Lean checks both the short two-tile witness and the independent
four-word witness. In the namespace `FourWords`, `same_factor`
identifies the outer factor, `correlations` and `hadamard` check
orthogonality, and `column`, `row` and `counts` give 48 tiles of
line sum four and 96 of line sum two after correcting their signs.
The theorem `cost` gives 3072 edits. The proof uses the displayed
masks directly and does not depend on the search history.

`python3 search_goethals_seidel.py` reproduces the original
independent Fourier search with a fixed seed. That search uses
four complementary words on Z/3 times F2^3. Its frequency
conditions determine the counts of the exceptional triple
directions, after which a two-pair enumeration of translates
enforces the correlations on Z/3. The shorter two-circulant
witness above was found after this search.

`python3 search_excess.py 4 --trials 3000` requires NumPy and
SciPy. It tests signed permutations of the tensor base Walsh
matrix of order 32. The best tested value including separate
repairs is 320. All four candidate strict-gain totals remain
open for general order-32 repairs.

Run `python3 check_translation.py` to test a four-slot law with A,
two copies of C, and the 22-edit repair or its transpose. Its mean
Grams hold and its average cost is 21.5. All 144 combinations of
tile placements and characters fail a mixed equation. For the
displayed order and the standard character, entry (0,5) of the
shift-one sum is -8.

Lean imports the rational sign and Hadamard predicates from the
deposited after-Young port, and the two Mark matrices from the
deposited near-miss proof. The audit includes the exact lifting
identities, the Mark minimum at each factor, the values of F, D_st
and D for both Mark and J, and persistence under further Hadamard
factors.

The theorem `realLP_minimum` identifies the rational infimum with
the minimum of the real linear program and produces a rational
vertex attaining it. The audit checks the compactness of the
feasible set, the merging of repeated outcomes, weak duality over
the reals, and the effect of symmetrizing the dual coefficients.

The audit checks the line inequality, the two-copy lower bound,
divisibility by four of the sign sum in each block row, and the
four possible excesses for a strict gain at factor four. Both slack
identities, the probability bound for a tile outside the equality
set, and membership of every order-96 witness tile are in the audit.

The audit also checks the circulant correlations, the uniformly
permuted regular law, the Walsh repair description, the design word
correlations and color counts, the realification identity, the binary
character and the dyadic exclusion. It checks the uniform law for the
four-slot example and the obstruction to arranging it. Entry (2,6)
of the shift-one mixed sum is nonzero for every placement and every
admissible character row.

From this project directory on Sookie, run:

```sh
. ../../../tools/lean-env.sh
lake exe cache get Mathlib.Tactic Mathlib.LinearAlgebra.Matrix.NonsingularInverse Mathlib.LinearAlgebra.Matrix.Kronecker Mathlib.Algebra.Star.Rat \
  Mathlib.Analysis.Convex.Topology Mathlib.Analysis.Convex.Extreme \
  Mathlib.LinearAlgebra.Basis.VectorSpace Mathlib.Algebra.BigOperators.ModEq \
  Mathlib.Basic.Complex.Basic
lake build
lake env lean -j1 Audit.lean
```
