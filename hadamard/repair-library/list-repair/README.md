# Listing Hadamard matrices near a sign square

For each fixed integer D >= 1, a deterministic algorithm takes an
n by n sign matrix X and an integer cutoff k <= Dn. It lists all
labelled Hadamard matrices within k changes of X. For a fixed real
C >= 1, use D = ceil(C) and supply k = floor(Cn). The time and worst
case output size are exp(O_C(log^2(2n))). The list can be empty.
For a nonempty list, taking the least distance gives the nearest
distance to X.

The proof locates a set of O_C(n) cells outside which a predicted sign
square agrees with each possible target, using a different sample
record for each target. It enumerates all records and uses a
[direct completion search](nested.md) on the nested sets of holes
in the resulting partial squares.
All arithmetic in the record search can be rational. One can use an
integer upper bound for C throughout the localization and keep the
specified integer distance cutoff for final verification.

## Fresh observations

Given a target in the list, a [fresh sample](fresh.md) identifies
it with error at most n^(-2) when n p rho^2 >= A_C log^2 n. Each
entry is retained independently with probability p and each
retained sign flipped independently with probability (1-rho)/2.
Minimize disagreements over the list. At powers of two, for
0 < rho <= rho_0 < 1, a smaller constant times the same scale
forces worst case success to tend to zero. With no flips, the
lower bound concerns unique consistency with the sample.

## Cubic prediction

Fix a target H, write X = H + 2D, and let t, r_i, c_j count the changed
cells, the changes in row i and the changes in column j. Thus D is
zero outside the edits and D_ij = X_ij on each edit. Put
A = XX^T - nI and R = D H^T D. Expanding and using H^T H = nI gives

    AX = 2nD + 2 X D^T X + 4R,       |R_ij| <= r_i c_j.

A uniform edited cell (a,b) gives the sign X_ib X_ab X_aj with
expectation (X D^T X)_ij/t. For t > 0 use m independent samples with
replacement. Hoeffding bounds the chance that any one unscaled entry
estimate E_ij has error more than n/8 by
2 exp(-m/(128 C^2)). With m = O_C(log(2n)), the union bound over n^2
entries is less than one. The record contains t and the sampled
coordinates, so E is computable from X. Handle t = 0 by checking X.

Round ((AX)_ij/2 - E_ij)/n to the nearer of 0 and X_ij, with ties
going to zero. If r_i c_j < n/8, the distance to the true D_ij is
less than 1/8 + 2/8, so the prediction is correct. This also proves
the result when the target's maximum row load times its maximum
column load is less than n/8, with no erasure step.

## Locating large products

Write L = 4C, b = 32L, eta = 1/(64b^2) and K = 2 + 8C. The squared
operator norm of X is at most K n since X = H + 2D, H has operator
norm sqrt(n), and the squared Frobenius norm of D is t. The observable
row bound g_i = sum_k A_ik^2/(eta n) has total O_C(n). In fact
A = 2D H^T + 2X D^T, so its squared Frobenius norm is at most
8(1+K)nt.

Here is the witness estimate for a pair with |R_ij| >= n/8 and
r_i c_j <= Ln. Write r = r_i and S_ik = (D H^T)_ik. If g_i >= r,
use g_i directly. Otherwise extract summands from
R_ij = sum_k S_ik D_kj. Drop those with r_k > 16Cr, whose total
absolute contribution is at most n/16 since sum_k r_k <= Cn
and |S_ik| <= r. Drop those with |S_ik| < r/b, at cost at most
r c_j/b <= n/32. At least n/(32r) indices remain. At most
n/(64r) indices have |A_ik| >= r/b, since sum_k A_ik^2 < eta nr.
At the remaining indices,

    r/(2b) <= |(X D^T)_ik| <= r_k <= 16Cr.

The first inequality follows from A_ik/2 = S_ik + (X D^T)_ik.
A draw of k with probability r_k/t therefore finds one such
index with probability at least p0 = 1/(128bC). Its normalized
score satisfies |(X D^T)_ik/r_k| >= alpha = 1/(32Cb).

Draw k with that distribution, record its load r_k, and record a
constant number of independent uniform edits in that row. Their
mean sign X_ib X_kb estimates the normalized score simultaneously
for every i. Choose the number of edits so that at any fixed i,k
the probability of error at least alpha/4 is at most p0/16.
Hoeffding permits a number depending only on C. A draw passes
for i if the estimated score has magnitude at least alpha/2.
Call a passing draw false if the true magnitude is smaller than
alpha/4.

Now repeat the whole draw O_C(log(2n)) times independently. For
each uncharged row needing a witness, the probability of a passing
witness is at least p0(1-p0/16). For each row the probability of a
false pass is at most p0/16. Hoeffding and a union bound guarantee
a record with at least a p0/2 fraction of passing witnesses in
every row needing one, and at most a p0/4 fraction of false
passes in every row. The witness set here can be chosen once per
row, from any one of its pairs satisfying the two conditions.
Its load floor r_i/(2b) is independent of that choice.

Define h_i as the largest observed load for which at least a
p0/2 fraction of the draws pass at that load or above. If no such
load exists set h_i = 0. Take u_i = max(g_i, 2b h_i). The record
just proved to exist has u_i >= r_i at every row of interest.
For the total mass, if h_i > 0 at least a p0/4 fraction of the
draws have true magnitude at least alpha/4 and load at least h_i.
For any sampled k,

    sum_i ((X D^T)_ik)^2 <= K n r_k.

The number of rows with true magnitude at least alpha/4 is thus
at most 16 K n/(alpha^2 r_k). Charge h_i to the genuine passes in
the preceding fraction of draws, using h_i <= r_k on each one.
Summing gives sum_i h_i <= 64 K n/(p0 alpha^2). The bound applies
to the whole load range at once. The transposed construction
gives v_j >= c_j where needed and sum_j v_j = O_C(n).

## Prescribed erasures and the algorithm

Let P be the set predicted as edits. Mark cells where
u_i v_j >= n/8. This first mark has size at most
8 sum_i u_i sum_j v_j / n. All wrong predictions with true load
product from n/8 through Ln are marked, because a wrong prediction
requires |R_ij| >= n/8. The size of P is at most (C + 8C^2)n,
since even its false positives must have true load product >= n/8.

Let U be the union of P and the first mark. An edit in row i missed
by U must have r_i c_j > Ln. There are at most r_i/4 such columns
since sum_j c_j <= Cn and L = 4C. The same applies to column j.
So the row and column counts of U, doubled, dominate the true
loads. Apply the product test at n/8 using these doubled counts
and call the result G. Now every wrong prediction is in G. Its
size is at most 32 |U|^2/n = O_C(n).

Enumerate t and every coordinate and load record of the lengths
above, including repeats. For each record compute P, u, v, U and G.
Discard records exceeding the proved mass and mask bounds. Erase G
from the square obtained by changing P in X. Order columns by
decreasing count in U. Each row of G is a prefix in this order,
so the [nested search](nested.md) lists all completions in
2^O(B^2) n^O(1) for at most Bn holes, even on inconsistent records.
Keep only actual Hadamard matrices within the input distance cutoff
and deduplicate. The good record
for any target passes every size check and preserves all of its
entries outside G. Verification makes arbitrary bad records harmless.
There are n^O_C(log(2n)) records, and the cost per record is polynomial
in n for fixed C. For n = 1, check both signs directly.

## Sources and lower bound

Kline 2612.04862, Section 5, Proposition 5.2, bounds the logarithm
of the list at radius Cn by O_C(sqrt(n) log^2(2n)). The same section
uses sampled rows with their changes for that bound. Kline 2612.07930,
Corollary 2 and Part V, treats random sign flips. The deterministic
result for fewer than n/2 arbitrary flips and the basic cubic score
are in Kolpakov, Butson Towers 9ad9e0e, hadamard_decoding_radius.md,
"Recognizing and recovering individual rows", and
cubic_sign_decoder.md, "What the score measures". The use of the score
here estimates and subtracts the term X D^T X, then locates the
remaining uncertain cells. For arbitrary prescribed holes see
Hexagon 2612.04791, Section 5, Proposition 5.6 and Theorem 5.5.
The nested case uses the dimension estimate of Lemma 5.1 there.

The quasipolynomial scale is necessary on powers of two. For order
2^k, the Walsh matrix has a distinct size-n rectangular trade on
U times U^perp for each floor(k/2)-dimensional binary subspace U,
as in Hexagon 2612.04791, Theorem 11.5 and its proof. In particular
take the graphs of every linear map from a fixed floor(k/2)-space
to a complementary space. There are 2^(floor(k/2) ceil(k/2)) such
graphs, all distinct, giving that many different targets at distance
n. For context on minimum trades at arbitrary orders, see Farrell
2612.11583, Section 3.

## Small checks

Run `python3 check_small.py` with NumPy. It checks lists at radius four
for 12 order-four centres against all 768 labelled order-four Hadamard
matrices. To test the mask construction, it generates a record from each
target and uses exhaustive completion at order four. At orders 8, 16
and 32 the cubic estimates use fixed-seed edited-cell samples, with
exact estimates on the separate Walsh-trade examples. The load
estimator in these checks uses each row with its exact edit frequency
and the full edited-row mean. These cases produced 901 wrong cubic
predictions, all inside the final masks. This script checks the
individual stages at small orders. It does not enumerate the sample
records or time the prescribed erasure algorithm.

The graph trade check verifies 4, 16 and 64 distinct labelled trades
at orders 8, 16 and 32, respectively.

## Lean and remaining work

The Lean project imports the rational sign and Hadamard predicates
from the deposited after-Young v2 port. The fresh observation proof
also imports `Switch.Bound` from the frozen minimum trade project.
The rational formulation suffices for real sign matrices because
every entry, Gram and count is rational. `Audit.lean` prints the
statements and axioms. It covers the two Grams, the cubic
decomposition, the edit sample mean identity, rounding, the Gram and
score energy bounds, the weighted witness bound, simultaneous finite
sampling, and the construction, coverage and size of the final
erasure mask. The simultaneous sampling lemma uses an exponential
potential and yields the same logarithmic sample length with its own
constants.

[TailAudit.lean](TailAudit.lean) checks the individual Hoeffding
bound with exponent -m/(128 C^2) and the union bound over all cells.
The probability in `cubic_tail` and `cubic_union` is a finite average
over ordered tuples of edits with replacement. The same audit checks
the Euclidean energy bound `real_energy` for every real vector.
For small products of loads, `cubicList_iff` gives the exact list
directly from the cubic samples. The enumeration bound
`cubic_record_growth` uses no erasure solver.

[WalshAudit.lean](WalshAudit.lean) checks the Walsh lower bound.
Theorem `subspace_hadamard` in `ListRepair/Subspace.lean` covers
every binary subspace U. Theorems `annihilates_iff`, `subspace_diff`,
`subspace_distance` and `subspace_injective` give the exact rectangle
U times its annihilator, distance n and distinct targets.
In `ListRepair/Walsh.lean`,
`walsh_list_lower` constructs one centre and a finite set of distinct
targets for every exponent k, with the exact cardinality and distance
above. The shear of row and column labels fixes the centre and moves
one rectangular trade to the graph of each binary matrix and its
annihilator. The proof uses the character square in
`../Identification/Walsh.lean` and does not assume a trade theorem.

The audit also covers the cubic record, the size-biased law of the
row draws, the simultaneous pass counts, the quantile estimate of
the observed loads, and the existence of a record that preserves
each positive-distance target off a linear mask. The inner draw
uses the finite second-moment bound. Its length depends only on C.
The two outer lengths are explicit multiples of
`Nat.log2 (2 * n) + 1`.

`mem_repairList_iff` proves the verified, deduplicated output agrees
with the radius cutoff. It includes the zero-edit and order-one
cases. `repairList_real_radius` uses an integer upper bound for the
record search with the original real radius in the final filter.
`repairList_empty_iff` characterizes an empty result, and
`repairList_nearest` gives the nearest distance when the output is
nonempty. `sampleRecord_card` counts every record and
`repairRecord_card_bound` bounds the number of erasure calls.
`repairList_erasure_work` sums the step limits of those calls.
`repairList_card_bound` bounds the output using the published
completion count. The prescribed erasure algorithm and completion
bound from 2612.04791, Proposition 5.6 and Theorem 5.5, enter as
explicit hypotheses. The final translation from arithmetic and
operand bounds to a bit cost remains on paper. The script checks the
reduction at small orders.

[FreshUpperAudit.lean](FreshUpperAudit.lean) checks the product law
with erasures and sign flips, including ties in the failure event.
Theorem `Fresh.exhaustive_fresh_failure_le_inv_sq` applies the
bound to the exact list at real radius Cn.
[FreshLowerAudit.lean](FreshLowerAudit.lean) gives a set of
$2^{ab}$ Walsh neighbours at distance $n$ on which the average
success bound holds for any disjoint decision events. The bound
tends to zero at the stated noise levels. The paper proof in
[fresh.md](fresh.md) uses the graph trades as explicit witnesses.
[CleanAudit.lean](CleanAudit.lean) checks the graph trade intersection
size, moments and both limits for missing a whole trade without
sign flips. The latter limits concern the indicated family of
trades, which suffices for the lower bound on unique consistency.

[NestedAudit.lean](NestedAudit.lean) checks the pivot coordinates,
trial count, dimension drop and bound on partial extensions in each
group of rows. Theorem `erasedProblem_nested` applies to every
record. Theorem `repairList_nested_card_bound` needs only solver
correctness and gives the bound 1 + N 2^(16 B^2), where N counts
all records and B is the erasure budget. With the finite exhaustive
solver, `exhaustive_repairList_growth` gives both exact membership
and a quasipolynomial bound on the list size without either published
hypothesis. The bit cost of the direct search is proved in
[nested.md](nested.md).

[SearchAudit.lean](SearchAudit.lean) checks the combined bound.
Theorem `exhaustive_list` gives exact output for every real radius
constant at least one using a finite exhaustive solver. Its
correctness does not need a published result. The machine time
guarantee in this audit uses the general solver. Theorem
`listing_quasipolynomial` selects one solver and one exponent for
all orders and inputs at a fixed radius constant. It assumes only
`PrescribedErasureListing`. It bounds the output cardinality plus
`searchWork` by 2^(A L^2) for n at least two, where L is `Nat.log2
(2*n) + 1`. This argument needs no separate bound on the number of
completions.

The work measure counts the sample terms and quantile comparisons
on both axes, square and cubic loops per record, solver step limits,
verification of the proposals, and entry comparisons for all ordered
pairs of proposals. A solver can return repetitions. Theorem
`output_length_le` bounds the raw length of even such a list in its
output encoding by the input length plus the step limit times a
constant of the machine. It counts the maximum number of pushes in
the finite program for one step. The search bound concerns the sizes
of the indicated loops and the erasure machine, with the bit cost
within a loop left to the implementation argument above.

[ArithmeticAudit.lean](ArithmeticAudit.lean) checks the version with
a supplied integer cutoff. Theorem `listing_at_cutoff` uses one solver
and one exponent for all orders and cutoffs up to Dn. Theorem
`FractionBound.compare` gives integer cross products, magnitude bounds
and equivalence for strict and weak rational comparisons. The bounds
apply to all guessed records. For example, the cubic prediction score
after multiplication by the input sign has denominator 2m and
numerator bounded by 4 n^2 m. The inferred row loads have denominator
n and numerator at most `loadBound D n`, a cubic polynomial for
fixed D. The audit covers the products, sums, draw estimates,
quantiles and mask counts. Here a denominator means a choice of
common denominator. The individual fractions can reduce further.

From this project directory on Sookie, run:

```sh
. ../../../tools/lean-env.sh
lake exe cache get
lake build
lake env lean -j1 Audit.lean
lake env lean -j1 SearchAudit.lean
lake env lean -j1 NestedAudit.lean
lake env lean -j1 ArithmeticAudit.lean
lake env lean -j1 TailAudit.lean
lake env lean -j1 WalshAudit.lean
lake env lean -j1 FreshUpperAudit.lean
lake env lean -j1 FreshLowerAudit.lean
lake env lean -j1 CleanAudit.lean
```
