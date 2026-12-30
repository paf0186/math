# Maximal cutoff for the primes

The proof reduces the maximal cutoff estimate to published inverse
theorems, nilmanifold estimates and bounds for arithmetic convolutions.
The major arc estimate follows from the GRH proof in the port.

The Lean conclusion is the large X case of Teravainen, arXiv:2610.03707v2,
Proposition 7.2 with the Cramer model. The source is in ../tera-primes.
The entry point imports Teravainen.Inputs through Teravainen.Cubes.
Lean checks the following signature.

```lean
TeraPrimes.maximalCutoff (S : TeraPrimes.NilData) (h : TeraPrimes.Inputs S) :
    Teravainen.MaximalCutoff
```

## Published hypotheses

Inputs S quantifies over the admissible k and e. InputsAt S k e has
nine fields. The bridge proves the expansion and derives freezing from
rational translation, leaving the eight estimates in [plan.md](plan.md).
Every row names one Prop in the TeraPrimes
namespace. The last column uses R for the input and B for the output of
Efficient, defined below. Write N for the number of
integers in the interval. The sources are Teravainen (T),
[arXiv:2610.03707v2](https://arxiv.org/abs/2610.03707v2), Leng (L),
[arXiv:2312.10772v5](https://arxiv.org/abs/2312.10772v5), Leng, Sah
and Sawhney (LSS), [arXiv:2402.17994v3](https://arxiv.org/abs/2402.17994v3),
and Matomaki, Shao, Tao and Teravainen (M),
[arXiv:2204.03754v4](https://arxiv.org/abs/2204.03754v4).

| Field | Lean Prop | Paper and location | Normalization used |
| --- | --- | --- | --- |
| inverse | LSS | LSS Theorem 1.2 and Definition 1.1 | U^k on [N], threshold 1/R, degree k-1, correlation at least N/B before division by K <= B |
| vertical | VerticalReduction | T Lemma 3.10, (3.5) to (3.6) | Restrict to the progression and divide by R, giving threshold 1/R^2 |
| freeze | FrozenTests | T Proposition 7.1, (7.13), L Lemmas B.3, B.4, B.6, B.9, B.12, B.13(iii), B.15 | Error at most B^2 times distance divided by N within a fixed class |
| expansion | HeathBrown | M Lemma 4.3(i) to (iii) and its proof, Lemmas 2.16, 2.17 and 2.20, T (6.27) | Only von Mangoldt, with polylogarithmic cost and a balanced product in the Type II case |
| frequency | HighFrequency | T Lemma 6.6, proof of (6.26) for (6.27) on pp. 37 to 39, T Lemma 6.5, M Lemma 3.5(ii) | Twist exp(i T log n), B X/N <= abs(T) <= X^(k+1), saving R^4 |
| first | TypeIInverse | T Proposition 4.3, (4.16) to (4.19) | Type I support up to R X^(5/8), threshold N/R |
| second | TypeI2Inverse | T Proposition 4.5, (4.31) to (4.34) | Type I squared support up to R X^(7/16), threshold N/R |
| nonabelian | Nonabelian | T Proposition 5.2, (5.12) and (5.13) | A single dyadic block of the first Type II variable, step at least two |
| abelian | Abelian | M Theorem 4.2(iii), T (6.37) and p. 46 | Step one, total variation modulo some q <= B after removal of the twist |

The last four inputs retain the alternative N <= B X^(5/8). All apply
only on intervals in [X,3X] with X^(5/8+e) <= N <= X^(1-e). To pass
from the left endpoint in the papers to X, use T (7.7). The ratio is
between 1/2 and 3 for large X. Bounds on the three arithmetic classes
may use any U between 1 and R. Enlarging the complexity or support
bounds and decreasing the threshold only costs fixed powers of R.
Efficient also requires log X <= R and a fixed lower bound on log R.

## Major arcs and the Cramer weight

TeraPrimes.major proves T Proposition 6.8 (6.44) at the maximal cutoff
with no analytic hypothesis. It gives N/w for every progression of
modulus at most w inside the given interval of N integers. It suffices
that N >= X^(7/12). Smaller subsets on which the progression is taken
can be arbitrarily short. The power saving in the GRH estimate allows
us to use the difference of two complete sums.

The general estimate for a reduced residue class comes from
[goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/79306879f3475bbd0b984b1d96b944b4eb342a72/lean/Conjectures/QuadraticPrimes/LeventGrhRootProgressions.lean),
commit 79306879f3475bbd0b984b1d96b944b4eb342a72,
[Apache 2.0](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/79306879f3475bbd0b984b1d96b944b4eb342a72/LICENSE).
The file credits dingpengcheng323-droid, PR 43, revision
99f9886f432f35614b8c19ed15e8ddaf8ba3d58f. The script prepare.sh imports
the unmodified file with its attribution and checks the SHA256 digest.
Goldbach.uniform_smoothed_dirichlet_estimate takes the zero-line
statement proved by LFunction_eq_zero_re in the GRH package of the port.
GoldbachProgression.progressionBound_of_smoothedTwistedBound then gives
an absolute error at most C sqrt(t) log(2rt)^2 up to integer t, including
the endpoint, with main term t/phi(r). For a nonunit class the model is
zero and the Mangoldt sum is bounded by log of the upper endpoint.
Every index of a nonzero term is a power of the same common prime,
and summing log of that prime costs at most log of the endpoint.

For the model sum in T (6.56) I used Young.FM.Bonf.sieve_main with the
primes dividing r removed. Each subset gives one residue class by CRT.
Young.FM.Count1.convex_count gives an error at most one per subset.
Euler's product for phi reduces the main term to the interval length
divided by phi(r). Room.model gives error N/w^2. The same truncation
at floor(20 log w) gives trunc_bound by Young.FM.Bonf.bonf_point.
This is the part of T Lemma 6.1 needed in Section 7. It uses the weaker
error N/w^2 and the explicit squarefree divisors up to w^floor(20 log w).
No exceptional twist occurs in this argument.

## Normalizations

A weight is a function from the integers to the complex numbers.
A progression is a nonempty intersection of an integer interval and
one residue class, with the interval contained in the ambient interval.
Big I P f F R means that the absolute value of the sum of f times F on
P is at least |I|/R. The absolute value is taken after summing. In
particular the denominator is independent of P, as in T Section 2.

NilData supplies predicates for polynomial nilsequences, vertical
nilcharacters, and factorizations. These explicit parameters let the
proof use the same classes in all the statements without postulating
the existence of any objects in Lean. Their intended interpretation
uses T Definitions 3.1 to 3.7 and 3.11. For indices k,s,B the degree
is at most k-1, the step is exactly s, the dimension at most log B,
and the complexity and Lipschitz norm at most B. Test takes the
closure under integer shifts and smaller bounds, requires the unit
bound, and imposes constancy at step zero. Vertical additionally
requires a one-dimensional last lower central group and nonzero
frequency of size at most B. A factorization is through a subgroup
of step strictly below s, with period, smoothness, rationality and
induced complexity bounded by B.

Efficient P fixes an integer C >= 2 and requires P X R B when R = exp(t),
B = exp(t^C), log X <= R and B <= w. The lower thresholds for X and t
are uniform. A bound R^((D+2)^O(1)) with D <= log R has this form after
enlarging C. In Efficient.use the proof chooses t = (log X)^(b/C)
to meet an arbitrary final budget exp((log X)^b), 0 < b < 1/10.
Only finite compositions of those estimates are used.

## Inverse theorem

LSS is Leng, Sah and Sawhney, arXiv:2402.17994v3, Theorem 1.2 with
s = k-1 and delta = 1/R. Their Section 1 uses the quotient of cyclic
norms after zero extension. The group has order (2k+2)(N+1), which
exceeds 2kN. The two averaging factors cancel. The proof of cyclicNorm_eq
uses the port's cube_lift for the numerator and denominator. The returned
function is written as K times its normalization by max(1,sup |F|),
where K <= B. The lower bound for the original correlation is N/B.
The complex conjugate in the convention of LSS can be absorbed in the
function. Inverse.lean proves T Lemma 3.9 in the range used here by
translation and division by K. It also proves the passage to T (7.24)
and the endpoint rounding (7.17), the latter in Scales.lean.

## Step reduction

VerticalReduction is T Lemma 3.10. Restrict f to P, divide by R
and translate the interval. The correlation is then at least R^(-2)
in the lemma's average convention. For the zero frequency take the
quotient by the last lower central group. For nonzero frequency take
the quotient by the connected kernel there, as in T (7.2) and (7.3).
In each case return a function bounded by one.

FrozenTests is the coordinate estimate in T Proposition 7.1, (7.13)
and the discussion on pp. 47 to 49. It uses Leng, arXiv:2312.10772v5,
Lemmas B.3, B.4, B.6, B.9, B.12, B.13(iii) and B.15. Freeze the smooth
factor at m and take the rational factor modulo the lattice at m.
On the same residue class modulo the period t <= B, the error at n
is at most B^2 |n-m|/|I|. The frozen sequence must be a test of lower
step with bound B. Partition.lean and Freeze.lean prove the passage to
T (7.12) from this estimate by intersecting progressions, summing over
the short intervals and residue classes, and bounding the change of the
test. Plain.lean proves the step zero case (7.28) using the major arcs.

Types.lean uses T Definition 4.1 with delta = 1/R and bounds
R X^(5/8), R X^(7/16), and [X^(3/8)/R, R X^(5/8)] respectively.
Only agreement on I matters. The variation is the sum over the q
classes of the supremum plus total variation there, as in T Section 2.
brun_expansion and brun_type prove the Type I assertion of T Lemma 6.6
for the truncated model, including the second moment of its coefficients.

## Arithmetic decomposition

HeathBrown is the von Mangoldt part of Matomaki, Shao, Tao and
Teravainen, arXiv:2204.03754v4 (M), Lemma 4.3(i) to (iii) with its
proof. Use M Lemma 2.16 with L = 10, the partition in M Lemma 2.20,
and M Lemma 2.17 with modulus one for the short second moment, as in T
Lemma 6.6, p. 37. The coefficient mass, number of components and
bounds on moments can be taken below any R >= (log X)^C for a fixed C.
The powers of X in the support bounds have slack by a factor R.
Balanced records T (6.27), with a possible truncation of each block
at the upper endpoint. A map to three labels gives the partition
before (6.28). Coefficients of the identity are outside the Dirichlet
convolutions. The lower endpoint of each Moebius block
is at most (3X)^(1/10), as after T (6.27). The weights are compared
only on I. The checked proof uses a short divisor argument in place
of M Lemma 2.17. See the coefficient moments in [plan.md](plan.md).

HighFrequency is the estimate for those balanced products in T Lemma
6.6, proof of (6.26), pp. 37 to 39. It uses T Lemma 6.5 and M Lemma
3.5(ii), with the Dirichlet polynomial bound verified in T (6.29) to
(6.31). Take A at least max(4,k+1), and use R^K in place of R if
necessary to meet the lower bound in (6.21). Increasing C in Efficient
absorbs the resulting fixed powers in the lower bound for |T|. We need
a saving R^4, a subinterval of length at least |I|/R^4 and modulus at
most R^4. The twist is exp(i T log n).

arithmetic_decomposition combines the two parts of T Lemma 6.6 in the
range used here. It fixes w at the maximal cutoff and takes the input
and frequency thresholds on two scales exp((log X)^a) and
exp((log X)^b), with 0 < a < b < 1/10. This does not give the full
polynomial relation between thresholds in (6.25). For the application,
the exponents can be chosen backwards starting from any such b.
decompose and select_component prove the versions of (6.22) to (6.24)
and (7.6) with coefficient mass at most R+1, error at most N/w^2
and correlation at least N/R^3. exclude_high proves the use of (6.26)
in (7.9) to (7.11), including the short progression case by
Cauchy-Schwarz.

VariationOn stores first
values and first differences along residue classes. Their total mass
is bounded by the sum of the supremum and variation norms in M Section
2. partial_summation proves the bound used in M Lemma 2.2(iii) with a
factor two of slack. twist_variation gives 1 + |T| |I|/X for the twist.

## From the inverse estimates to the endpoint

For Type I squared, the exponent in T (4.33) is
1/3 + (2/3)(7/16) = 5/8. For Type II, dyadic_split restricts the
first convolution factor to A < d <= 2A, preserving both moment
bounds. The loss is at most the number of bins. A nonzero block
has A <= R X^(5/8) and 2A >= X^(3/8)/R. Thus both A and X/A are
at most 2R X^(5/8), as needed in T (5.13). In all cases not_short
rules out the length alternative by the fixed positive margin e.

For step one the observable is a constant of modulus at most one
times a polynomial phase, as on T p. 46. The constant can be
retained in the variation bound. M Theorem 4.2(iii) bounds the
frequency by a fixed power of R times (X/N)^k, so X^(k+1) suffices.
The fourth moment of the second variable supplies its second moment
bound in M (4.3) by Cauchy-Schwarz. abelian_reduction applies the
variation estimate to the selected component to rule out large |T|
and then to the original error weight to obtain a plain correlation.
This proves the use of T Lemma 6.7 without assuming that lemma.

vertical_factor treats the four cases in T (7.6) to (7.11). step uses
the vertical reduction and freezing arguments to prove the step drop.
uniform iterates this by induction, choosing exponents backwards from
step zero. In particular, the scale is independent of the choice of
interval at each step. from_major combines this with cutoff_of_quiet,
and maximalCutoff supplies major. The conclusion uses the owner's
integer interval norm, with a positive exponent depending on k and e
and an eventual multiplicative constant of one.

## Search and build

I searched the Lean sources of Mathlib 3b556f815b, TauCeti 234714a1a4,
the port and its dependencies. TauCeti has additive twists in
NumberTheory/CircleMethod/BilinearSum.lean and adapted bases in
Algebra/Lie/Filtration/AdaptedBasis.lean. Its box norm library does
not supply the quasipolynomial inverse theorem. I found no complete
Lean proof for any of the nine estimates in those trees or in public searches
for the authors, theorem names, nilcharacters, nilsequence inverse
theorems, Heath-Brown decompositions, Shiu bounds and the short
interval trilinear estimate. Public search for GRH and prime
progressions found the dependency used above. The downstream bridge in
../teravainen/bridge instantiates NilData as Teravainen.Malcev.data.
Its geometry modules derive FrozenTests from RationalTranslate.
Its arithmetic modules prove HeathBrown for e > 0.

Use Lean v4.38.0-rc2. Follow the [reproduction instructions](plan.md#reproduction)
through the first check script. From the `teravainen` directory run
the following commands.

```bash
../tera-primes/prepare.sh
lake env bash ../tera-primes/check.sh
```

The script compiles the external file unchanged, checks the local
files with warnings promoted to errors, and checks the audit files
TeraPrimes/Audit.lean, TeraPrimes/PrimeAudit.lean and TeraPrimesAudit.lean.
The final audit prints the type of maximalCutoff as well as its axioms.
The explicit arguments to maximalCutoff remain mathematical hypotheses
even when its axiom list is clean.
