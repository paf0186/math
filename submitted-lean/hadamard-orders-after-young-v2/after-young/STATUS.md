# Lean status of the Hadamard order results

The [four companion results](#headline-results) now have a single
hypothesis. Lean supplies Khale's zero-free regions from GRH, leaving
only Teravainen's estimate (arXiv:2610.03707v2, Theorem 1.1).

Lean proves positive lower density for real Hadamard orders without
hypotheses. The proof uses the six product construction for the widths
and the circle method for the count of prime pairs.

[Young.positiveDensity_six](BV/WithBV/Density.lean) gives a single
positive constant for both counts in [PositiveDensity](Young/Endpoint.lean).
For every sufficiently large real x, at least that constant times x
orders up to x admit a real Hadamard matrix. The same lower bound
holds for odd m up to x with a matrix of order 64m.

[SixWidths.lean](Young/SixWidths.lean) supplies the widths.
[WS/Final.lean](Young/WS/Final.lean) proves the weighted sieve bounds.
[LinMain.lean](BV/WithBV/Circle/LinMain.lean) proves LinearForms.
[Dyadic.lean](BV/WithBV/Dyadic.lean) supplies the relative prime counts.
The separate proof using 2612.09452, Appendix A, Young.Analytic.young_density_final2,
still assumes DrappeauShaoSquares.

## Restrictions on complementary sequences

The separate [obstructions package](../obstructions/README.md)
proves Farrell 2612.09452v1, Theorems 7.1 to 7.3. The clean build
took 27.88 seconds with four workers and cached Mathlib. Its six
audits gave nine axiom lists for seven distinct declarations. Each
reported exactly the same three axioms. The [combined audit](../obstructions/Audit.lean)
printed the following lists.

```text
'Obstructions.prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Obstructions.prefix_bound_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'Obstructions.finite_rules' depends on axioms: [propext, Classical.choice, Quot.sound]
'Obstructions.square_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Lean port

The current project uses Lean 4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. The
[Lake manifest](lake-manifest.json) pins Tau Ceti to `v4.38.0-rc2`
and riemann-hypothesis to `cd181234705059a5719c24808d66945e79a23cab`.
The original submission linked in 2612.09452, Appendix A, is unchanged.

The results of 2612.09452, Sections 3 to 5, use a Lean proof of the
two regions of Khale, arXiv:2210.06457v1, Theorem 1.1.
[The GRH statement](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Statements.lean)
quantifies over every Dirichlet character at every nonzero modulus.
For q >= 3, log q > 1. At height |t| >= 10 both log |t| and log log |t|
are positive. Each denominator D is therefore greater than 2, so
1 - 1/D > 1/2. The height also gives s != 1, even for the principal
character. [ShortKhale.khaleThm11](BV/WithBV/ShortKhale/GRH.lean)
therefore follows from `LFunction_ne_zero_of_half_lt_re`, with Y0 = 10
in the second region.

## Headline results

D(x) counts the distinct positive real Hadamard orders at most x.
T(m) denotes 2^(2^(2^m)). Each row lists the propositions that the
caller must supply. Numeric ranges are part of the conclusions.

| Result | Lean theorem | Remaining hypotheses |
| --- | --- | --- |
| Positive lower density of orders and of odd m with H(64m) | `Young.positiveDensity_six` | None |
| D(x) >= x/2^1678 for x >= 1, and D(x) > x/3264000000 for x >= T(1769) | `Young.Published.sharp_weak` | `ReviewCutoff.BMORTheorem12`, `Young.Explicit3.HelfgottWeak` |
| D(x) >= x/2^29393 for x >= 1 | `ReviewCutoff.uniform_of_published_weak` | `ReviewCutoff.BMORTheorem12`, `Young.Explicit3.HelfgottWeak` |
| D(x) > x/3264000000 for x >= T(29996) | `ReviewCutoff.cutoff_of_published_weak` | `ReviewCutoff.BMORTheorem12`, `Young.Explicit3.HelfgottWeak` |
| Positive lower proportion of odd m with H(16m) | `Young.Published.four_doublings` | `Review.Lemma1.TeravainenThm11` |
| H(64m) for all but o(x) odd m up to x | `Young.Published.six_doublings` | `Review.Lemma1.TeravainenThm11` |
| H(4096P) for all but o(x/log x) primes P up to x | `Young.Published.prime_targets` | `Review.Lemma1.TeravainenThm11` |
| H(4P) for almost all primes P congruent to 1 modulo 64 | `Young.Published.primes_one_mod_64` | `Review.Lemma1.TeravainenThm11` |
| H(16m) proportion from the form and interval estimates | `Young.Review.four_doublings_final_two` | `Young.FM.FormsHyp`, `Young.Review.ShortFour` |
| H(16m) proportion from the eighteen-form estimate | `Young.Review.four_doublings_of_khale` | `Young.FM.FormsHyp`, `ShortKhale.KhaleThm11` |
| H(64m) for almost all odd m from Lemma 1 | `Young.Headlines.Khale.six_doublings` | `Review.Almost.Lemma1AlmostFromTwo`, `ShortKhale.KhaleThm11` |
| H(4096P) for almost all primes from Lemma 1 | `Young.Headlines.Khale.prime_targets` | `Review.Almost.Lemma1AlmostFromTwo`, `ShortKhale.KhaleThm11` |
| H(4P) for almost all primes congruent to 1 modulo 64 from Lemma 1 | `Young.Headlines.Khale.primes_one_mod_64` | `Review.Almost.Lemma1AlmostFromTwo`, `ShortKhale.KhaleThm11` |
| Smooth sums with exponent 200 from 2^3900 | `Young.threeLogSmooth` | None |

## Explicit density

[Young.Published.sharp_weak](BV/WithBV/Sharp/SharpUniform.lean) assumes
[BMOR Theorem 1.2](BV/WithBV/Sharp/PublishedBMOR.lean) and the two
[HelfgottWeak estimates](BV/WithBV/Explicit3/SupC.lean) for smoothed
prime sums. [ReviewEstimates.lean](BV/WithBV/Sharp/ReviewEstimates.lean)
uses these estimates directly in the prime-pair count.
[ReviewCutoff.lean](BV/WithBV/Sharp/ReviewCutoff.lean) derives the two
earlier bounds from the sharper ones by monotonicity.

The derivation of the coefficient 0.5 in the published minor arc
estimate is disputed. The original `Young.Published.sharp`,
`ReviewCutoff.uniform_of_published` and `ReviewCutoff.cutoff_of_published`
remain available as conditional results. They still take
[HelfgottMain](BV/WithBV/Explicit3/Helfgott.lean) and call the weak
versions through `helfgottWeak_of_main`. The two bounds in
`HelfgottWeak` remain explicit hypotheses.

The proof by codex-young-two uses [finite packet certificates](BV/WithBV/Sharp/MeshData.lean)
through [SharpPackets.lean](BV/WithBV/Sharp/SharpPackets.lean).
[SharpLevels.lean](BV/WithBV/Sharp/SharpLevels.lean) gives the exceptional
count at cost 831, the short correction at cost 835 and exact packets at
cost 2091. [SharpCutoff.lean](BV/WithBV/Sharp/SharpCutoff.lean) supplies
the strict bound above T(1769). Below the cutoff, at least half the
lengths in each relevant initial segment have packets at cost 1677.
Counting their distinct orders and order one gives the uniform bound.

The [two-product proof](Young/Two/Top.lean) uses [Young.Filler.Setup](Young/Filler/Defs.lean)
for an interval with some fillers missing. Young.Six.Setup still uses
the full interval. [WindowProof.lean](Young/Two/WindowProof.lean)
rechecks the dependent declarations in the Lean kernel at the altered
prime scale. The earlier cutoff sections below describe separate bounds.

## Companion results

[Published.lean](BV/WithBV/Published.lean) and [FourPublished.lean](BV/WithBV/Four/FourPublished.lean)
give the original implications. [AfterYoung.lean](BV/WithBV/AfterYoung.lean)
supplies the Khale proof, leaving Teravainen, arXiv:2610.03707v2,
Theorem 1.1, as the only input. The [Teravainen statement](BV/WithBV/Review/Lemma1/Tera.lean)
is shared. For almost.tex the proof uses [lemma1_weak](BV/WithBV/Review/Lemma1/Weak.lean)
for fixed z. This gives Forms18 directly, without assuming the stronger
quantitative Lemma1AlmostFromTwo. For four-density.tex the transfer
in [FD/Final.lean](BV/WithBV/FD/Final.lean) and [FM/Model6.lean](BV/WithBV/FM/Model6.lean)
gives FormsHyp for growing z. The [Khale statement](BV/WithBV/ShortKhale/Regions.lean)
supplies both short-interval estimates.

[IntermediateWidth](BV/WithBV/Review/Almost/Width.lean) asks for valid
triples for all but o(X) odd n in [X,2X], uniformly for 2^k <= log log X.
The width is at most 200 times the square of exp((log X)^(9/10)).
[Intermediate.lean](BV/WithBV/Intermediate.lean) derives AlmostTuples
using the auxiliary reciprocal sum. With ThreeLogSmooth it also derives
AlmostWidth by constructing a matrix at the triple's actual width.
AlmostTuples alone only controls exceptions for selected auxiliary
primes. [Top.lean](BV/WithBV/Review/Almost/Top.lean) proves the
auxiliary-prime estimate once for either kind of witness. It gives
AlmostTuples from IntermediateWidth, and AlmostCounts from AlmostWidth
with the proved smoothness bound.

In [Headlines.lean](BV/WithBV/Headlines.lean) each of six_doublings,
prime_targets and primes_one_mod_64 has two forms with one input.
The Review.Almost.IntermediateWidth namespace takes the arithmetic
statement. The Young.PrimesReview.AlmostWidth namespace takes the
matrix width statement of almost.tex Theorem 1.

The BV package includes claude-review-primes'
[PrimesClosed.lean](BV/WithBV/PrimesClosed.lean), its natural-number
sieve proofs and the transfer from Bombieri-Vinogradov. In Young.Headlines,
prime_targets and primes_one_mod_64 take ThreeLogSmooth and
IntermediateWidth. The [core versions](Young/Headlines.lean) remain
available as prime_targets_of_shiftedTuples and
primes_one_mod_64_of_shiftedTuples. The latter also takes ProgressionCount.

[ShiftedTuples.lean](BV/WithBV/ShiftedTuples.lean) proves ShiftedTuples
from IntermediateWidth directly. [PrimesTransfer.lean](BV/WithBV/PrimesTransfer.lean)
counts failures of any criterion preserved by increasing the auxiliary
divisor. It suffices to use the cofactor scales X with X <= x <= X^3.
There the exponent chosen at x still satisfies 2^k <= log log X.
The proof applies to both tuple witnesses and matrix widths.

## Almost-all reduction

[KhaleResults.lean](BV/WithBV/KhaleResults.lean) applies
[short_of_khaleThm11](BV/WithBV/ShortKhale/Final.lean) by claude-short-khale.
[GenFinal.lean](BV/WithBV/ShortKhale/GenFinal.lean) gives the real-scale
version for moduli up to any fixed power of log X. These intermediate results
still take `KhaleThm11` explicitly. The headline proofs supply
`ShortKhale.khaleThm11` for this argument.

[AlmostAssembly.lean](BV/WithBV/AlmostAssembly.lean) combines the
reduction by claude-young-review with Siegel-Walfisz in residue classes
from claude-lean-analytic. [Lemma51.lean](BV/WithBV/Review/Lemma51.lean)
and [Published52.lean](BV/WithBV/Review/Published52.lean) from
claude-review-base supply the integer sieve estimates, including
arbitrary natural powers of the weight for a single form.

Review.Combined.almostWidth_of_short, almostTuples_of_short and
shiftedTuples_of_short use [Lemma1AlmostFromTwo](BV/WithBV/Review/Almost/Forms18Of.lean) and
[Short](BV/WithBV/Review/Almost/ShortDef.lean). The first is the
eighteen-form estimate with the fixed cutoff z >= 2 of almost.tex.
The earlier Lemma1Almost, which ranges over every natural z, implies
it by Lemma1Almost.fromTwo. Short is the mean square bound for products
in short intervals with moduli up to the square of log X.

[ModelOf.lean](BV/WithBV/Review/Almost/ModelOf.lean) by claude-young-review
derives the exceptional count for the model weights. The prime number
theorem and Siegel-Walfisz inputs are proved in the library, so
Review.Combined.model_of_short only takes Short.
[ModelInputs.lean](BV/WithBV/ModelInputs.lean) also supplies the harmonic
estimate used by [MainTerm.lean](BV/WithBV/Review/Almost/MainTerm.lean).

## Four-doubling reduction

[FourKhale.lean](BV/WithBV/FourKhale.lean) applies the real-scale
ShortGen estimate from KhaleThm11. The residue class calculation
needs all fixed powers of log X in the modulus bound.
[FourHeadline.lean](BV/WithBV/Four/FourHeadline.lean) by claude-review-four
proves four_doublings_final_two from FormsHyp and ShortFour.
[Main.lean](BV/WithBV/FM/Main.lean) by claude-review-base supplies
FourthMoment from FormsHyp. [CMFinal.lean](BV/WithBV/Four/CMFinal.lean)
supplies ClassMass from ShortFour.

[FourReview.lean](BV/WithBV/FourReview.lean) combines claude-review-four's
[replacement argument](BV/WithBV/Four/RepMain.lean) with the proved
integer sieve estimates. Young.Review.fourTuples_of_fourthMoment and
four_doublings_of_fourthMoment require only
[FourthMoment](BV/WithBV/Four/RepAssembly.lean) and
[ClassMass](BV/WithBV/Four/ClassMass.lean). [GcdFinal.lean](BV/WithBV/Four/GcdFinal.lean)
and Young.Review.youngLemma52 prove the gcd weight bound off the
diagonal, Young.Review.holderGcd_unconditional.
FourthMoment includes the diagonal and
uses the unnormalized correlation, hence the bound Y^7 / (log X)^12.
ClassMass supplies the mass in residue classes for odd squarefree moduli
up to arbitrary fixed powers of log X.

[RepPairs.lean](BV/WithBV/Four/RepPairs.lean) expands the replacement
error as a sum over shifts. [RepCount.lean](BV/WithBV/Four/RepCount.lean)
gives the nonzero shift bound using the same YoungLemma51Two as the
almost-all proof.

Young.Review.secondMoment is unconditional. The proof uses
[Four52.lean](BV/WithBV/Four/Four52.lean) from claude-review-base
with the library definitions for one or two integer linear forms of
slope one or two and arbitrary natural powers of the weight.

Young.Review.fourLarge_unconditional proves the weighted bound of
four-second.tex. The count Nq includes the four prime logarithms.
[Arithmetic.lean](BV/WithBV/Four/Arithmetic.lean) maps subsets of
sieving primes to squarefree moduli and uses
[ArithSieve.lean](BV/WithBV/ArithSieve.lean) from claude-lean-analytic.
[FourLargeLS.lean](BV/WithBV/Four/FourLargeLS.lean) absorbs the factor
36 in its constant. The original LS.ArithLargeSieve with factor one
remains unchanged and is no longer required.

## Arithmetic inputs

* [Young.threeLogSmooth](Young/Three/Top.lean) gives exponent 200 from
  2^3900, using the stronger exponent 150 proved in the same file.
  ThreeLogSmooth supplies representations as sums of three smooth
  integers. The proof uses this to select a constant C for the exponent
  k = C times 3 raised to the iterated logarithm of 8x.
* FourTuples requires auxiliary primes with reciprocal sum at least one.
  For each p it requires at least c x/p distinct odd values n from the
  five prime conditions of FourTuple, with pn at most x and
  lcm(u,v) times 2^k at most p. [TwinAssembly.lean](Young/TwinAssembly.lean)
  proves Results.fourConstruction from each such tuple.
* AlmostTuples requires a large reciprocal sum and a uniform bound on
  exceptions among odd n with x <= pn <= 2x. An exception lacks a valid
  triple of value n with lcm(u,v) times 2^k at most p.
* ShiftedTuples requires LowCount for primes with few eligible divisors
  of the odd part of P-1. Tuples.BadCount bounds the total number of
  eligible pairs whose cofactor lacks the required triple.
* ProgressionCount, proved in WithBV, supplies a lower bound of c x/log x for primes
  congruent to one modulo 64. This converts an absolute error to a
  relative error.

[TupleCounts.lean](Young/TupleCounts.lean) proves almostCounts and
shiftedCounts from the arithmetic hypotheses. TupleAt.width uses
Triple.Valid and pairConstruction to supply the required matrix.
The set inclusions exceptions_sub and bad_sub transfer the bounds.
The original definitions in Results.lean remain unchanged.

[ThreeLog.lean](Young/ThreeLog.lean) proves ThreeLogSmooth from
ThreeSmallProducts, which bounds each factor by 16 times the 128th
power of the binary logarithm. [DrappeauShao.lean](Young/DrappeauShao.lean)
also proves the reductions from the stated smooth sum hypotheses.

## Six product cutoff

[Six/Top.lean](Young/Six/Top.lean) proves Young.Six.six_products
without hypotheses. The finite prime bound comes from the central
binomial coefficient. The proof establishes the Fourier estimates
and positivity of the integral, then applies the support argument.

Young.Six.smallerCutoff_of_moments and Young.Six.uniform_of_moments
need only MomentEstimates on the specified intervals. The former
gives D(x) > x/3264000000 above the triple exponential with exponent
800000. The latter gives D(x) >= x/2^777679 for real x >= 1.

## Three product cutoff

[Greedy.lean](Young/Greedy.lean) proves the initial packet bound through
3900 bits at cost 377. [Three.lean](Young/Three.lean) proves the recurrence
and comparison in three.tex. The theorem Three.cutoff gives D(x) >
x/3264000000 above the triple exponential with exponent 31000.
Three.uniform gives D(x) >= x/2^29867 for every real x >= 1.

[Three/Top.lean](Young/Three/Top.lean) proves Young.Six.circlePos_three
and Young.Six.three_products without hypotheses. The assembly by
claude-six-products uses the general truncated main term in
[MainSum3.lean](Young/Three/MainSum3.lean) from claude-review-base.
The common six-product estimates apply with h = 3. The cubic proof
adds the box energy estimate and sums it over the tails.

Three.cutoff_of_moments and Three.uniform_of_moments require only
MomentEstimates on the indicated intervals. This includes the prime
reciprocal sum and the first and second moment bounds for valid triples
in [FiniteInput.lean](Young/FiniteInput.lean).

Young.Six.threeSmallProducts retains the factor bound before rounding
to packet sizes. [ThreeSmooth.lean](Young/ThreeSmooth.lean) then gives
Young.Six.threeLogSmooth150 at exponent 150 and Young.Six.threeLogSmooth
at exponent 200, both unconditionally from 2^3900.

## Balanced products

[BalancedStep.lean](Young/BalancedStep.lean) proves the three stages
of balanced.tex Section 2 assuming BalancedProducts. This hypothesis
specifies a sum of three products with bounds on factor sizes and counts.
The initial bound through 1391 bits at cost 229 is proved.

[BalancedLift.lean](Young/BalancedLift.lean) proves (9) from (7),
called Residues. [Balanced.lean](Young/Balanced.lean) derives exact
packets at cost 8293 and the new density estimates. Balanced.cutoff
uses the triple exponential with exponent 8500. Balanced.uniform gives
D(x) >= x/2^8293 for every real x >= 1. Both assume BalancedProducts,
Residues, Products 3 for the upper range, and MomentEstimates on the
specified intervals. The Products 3 input is now proved.

The variants cutoff_of_products and uniform_of_products replace
Residues with ResidueProducts. [BalancedResidues.lean](Young/BalancedResidues.lean)
derives the packet for each odd residue from four products of small factors.

## Two product cutoff

[Young/Two/Top.lean](Young/Two/Top.lean) proves the first range from
the stated progression estimate. [Young/Two/Levels.lean](Young/Two/Levels.lean)
proves the middle and upper ranges without hypotheses. This uses a
separate Setup for subsets of the filler interval. The original
full-interval Setup is unchanged.

[Two.lean](Young/Two.lean) proves the exceptional count (12) in two.tex
from Few and Short. The proof bounds the image of a finite set of
triples consisting of a remainder, a residue class and a bad quotient.
Few bounds failures of the weak packet at cost 1839 in each bit range.
Short supplies the residue correction at cost 925 with excess three.
The proof derives Short from RepsAt 921. A separate weak bound at
cost 2759 together with RepsAt 921 gives exact cost 3693 for every
positive length in range.

[TwoCount.lean](Young/TwoCount.lean) charges the discarded primes against
the reciprocal sum and proves the density bound from the triple exponential
with exponent 2900. Two.uniform gives D(x) >= x/2^3693 for x >= 1.
Both assume Weak, RepsAt 921, Few, Windows and UpperRange. Windows
includes the prime sum before discarding, with an explicit allowance for
losses, and the two moment estimates for each prime. UpperRange is the
bound above the previous cutoff. Two.upper_of_products derives it from
the balanced product and counting assumptions.

## Golay cutoff

[Golay.lean](Young/Golay.lean) proves the counting argument of golay.tex.
Golay.cutoff gives D(x) > x/3264000000 from the triple exponential
with exponent 1800. Golay.uniform gives D(x) >= x/2^2285 for x >= 1.

Both assume Golay.Weak at cost 1703, Balanced.RepsAt 569, Golay.Few
at cost 1135, Golay.Windows, Two.Windows and Two.UpperRange.
The first three imply the previous packet hypotheses by widening.
Lean checks the exceptional count at cost 1719, the retained prime
sum using 2^79/10, the loss of 5/10^12 in the support bound and the
sum over the disjoint scales.

[GolayCover](Young/GolayCover.lean) proves that one cover works for
all shorter extensions, accounting for the saved powers of two.
[GolayCertificate](Young/GolayCertificate.lean) proves the interval
overlap check and propagates the listed extensions through 1413 bits
at cost 141 and 1630 bits at cost 149. A further 32 greedy steps give
3918 bits at cost 277.

[ReviewGolay.lean](Young/ReviewGolay.lean) proves Lengths by checking
the seed pairs, applying Turyn's product and constructing a packet
of cost one for every length 10^a times 26^b. ReviewGolay.base1413_of_cert,
base1630_of_cert and base3918_of_cert require only BaseCertificates.
These older implications still take the rows for the 36 listed
extensions as an input. Young.Published.sharp_weak uses checked mesh
certificates and has no BaseCertificates argument.

## Build and audits

The clean `lake build` of the port took 44 minutes and 17.57 seconds.
It used up to seven workers and one Lean thread per module. The time
includes the project and the builds of BombieriVinogradov,
PrimeNumberTheoremAnd, Robin1984 and LeanArchitect.
It excludes cache downloads, preparation and the audits. Mathlib, Tau
Ceti and riemann-hypothesis came from their upstream caches. This run
checks the project against those compiled dependencies.

All ten audit files ran with Lean 4.38.0-rc2.
[LibraryAudit.lean](BV/LibraryAudit.lean) checks the imported Young,
WithBV and ButsonTowers modules, including their private lemmas.
It loads the private proofs once and shares Lean's axiom collector
across all project theorems. It rejects project axioms, unresolved
dependencies and axioms outside the three listed below.

```text
Checked 12390 theorems in 573 project modules.
```

[SharpAudit.lean](BV/SharpAudit.lean) separately checked that the three
weak bounds do not use HelfgottMain.

## Integrated checks for version 2

The [restoration audit](../after-young-restore/Audit.lean) checked
95 declarations, including the 79 distinct names
in 2612.09452v1, Appendix A. The regenerated mesh matched all
525,868 bytes. The sequential check took 7 minutes and 48 seconds.
The four declarations `ReviewGreedy.Len.double`, `ReviewGreedy.Len.scale`,
`ReviewGreedy.binary` and `ReviewGreedy.binomial` used only `propext`.
The other 91 used exactly `[propext, Classical.choice, Quot.sound]`.

The three sequential check scripts for the
[reduction](../teravainen/plan.md) took 45 minutes and 8 seconds
against the clean port. Their ten audits gave 332 axiom lists for
329 distinct declarations. Each list was exactly
`[propext, Classical.choice, Quot.sound]`.

[TeravainenBridge.theorem11](../teravainen/bridge/TeravainenBridge.lean)
takes the family of eight estimates for k >= 2 and 0 < e < 3/16.
It gives the imported form of arXiv:2610.03707v2, Theorem 1.1.
The four applications in [BridgeAudit.lean](../teravainen/bridge/BridgeAudit.lean)
take only `TeravainenBridge.Estimates 17 (1/64)`. The estimates are
still hypotheses. The original four results in `Young.Published`
continue to take only `Review.Lemma1.TeravainenThm11`.

## Lean axiom output

Teravainen's theorem is an explicit argument to each of the four
companion results. Lean reports the same three foundational axioms for
each result, for the proof of Khale's regions and for the imported GRH
theorem. GRH introduces no further axiom. The first audit checks the
statements with the real matrix predicates expanded.

The lists below record all 375 `#print axioms` results by audit file.
Only `Young.Explicit.Golay.bits32` uses no axioms. The other results
all use exactly the three listed for GRH.

### [BV/AfterYoungAudit.lean](BV/AfterYoungAudit.lean)

```text
'LFunction_ne_zero_of_half_lt_re' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShortKhale.khaleThm11' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.four_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/Audit.lean](BV/Audit.lean)

```text
'Young.Analytic.bv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.progressionCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.dyadicRelative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.relativeCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.density_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.siegelWalfisz_li' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.young_density_final' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.young_density_DS' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.young_density_final2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.pntAP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Analytic.siegelWalfiszAP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Linear.linearForms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.positiveDensity_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Tuples.width_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.youngLemma51' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.youngLemma52' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.bvPi_of_bv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.shiftedCounts_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.prime_targets_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.primes_one_mod_64_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.almostTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.almostWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.six_doublings_of_intermediate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.rareFailures' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.shiftedTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.IntermediateWidth.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.auxiliary_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.AlmostWidth.almostCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.AlmostWidth.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.AlmostWidth.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PrimesReview.AlmostWidth.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [ResultsAudit.lean](ResultsAudit.lean)

```text
'Young.Headlines.four_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.prime_targets_of_shiftedTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.primes_one_mod_64_of_shiftedTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.fourConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Tuples.TupleAt.width' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Tuples.almostCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Tuples.shiftedCounts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.greedyBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.allExact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.uniform_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.stages' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.exactPackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.residues' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.cutoff_of_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.uniform_of_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.exactPackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.exceptional_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.cost_of_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.upper_of_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.exactPackets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.exceptional_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.numerical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.on_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.earlier_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.row_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.cover_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.follow_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.cover_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.iterate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.base1413' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.base1630' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.bits32' does not depend on any axioms
'Young.Explicit.Golay.base3918' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.golay_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.lengths_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.base1413_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.base1630_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.base3918_of_cert' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.AppendixA.fiveLogSmooth_of_drappeauShao' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.AppendixA.threeLogSmooth_of_drappeauShao' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.AppendixA.threeLogSmooth_of_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.weightedSieves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.six_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.smallerCutoff_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.uniform_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.A11.widths_of_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.A11.density_six_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.fourierPower_of_circlePos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.products3_of_circlePos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeSmallProducts_of_circlePos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeLogSmooth150_of_circlePos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeLogSmooth_of_circlePos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.Setup.main_sum3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.Setup.box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.Setup.tail_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.Setup.circlePos3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.circlePos_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.three_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeSmallProducts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeLogSmooth150' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.threeLogSmooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.cutoff_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.uniform_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.threeLogSmooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Window.twoProducts_elementary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Filler.twoProducts_first' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Filler.twoProducts_middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Filler.twoProducts_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Filler.threeProducts_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/ReviewAudit.lean](BV/ReviewAudit.lean)

```text
'Review.Almost.almostTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.almostTuples_of_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.siegelWalfiszAP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.intermediateWidth_of_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.almostTuples_of_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.recipAP' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.firstMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.model_of_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.modelMass_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.secondMoment_of_parts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.holderI1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.holderI2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_52' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_52' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.youngLemma51Two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.youngLemma51One' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.intermediateWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.almostTuples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.six_doublings_of_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourLarge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve2.arith_large_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.LS.arithLargeSieve36' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourLarge_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.youngLemma52' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.thetaPNT' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.harmonic_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.kernel_le_F' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.prod_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.crt_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.youngLemma52One' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.replace_of_lemma1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.width_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.almostTuples_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.shiftedTuples_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.six_doublings_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.prime_targets_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.primes_one_mod_64_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.main_value' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.youngLemma51Two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.rep_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.N2_le_lemma51' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.Lemma1Almost.fromTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.forms18_of_fromTwo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.model_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.almostTuples_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Almost.six_doublings_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.model_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.width_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.almostWidth_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.almostTuples_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.shiftedTuples_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.six_doublings_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.prime_targets_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.primes_one_mod_64_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.replace_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_rep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.wA_relax' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.replace_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.holderGcd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_rep2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.holderGcd_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.replace_of_fourthMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.fourTuples_of_fourthMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_fourthMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/KhaleAudit.lean](BV/KhaleAudit.lean)

```text
'ShortKhale.short_of_khaleThm11' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShortKhale.short_of_khaleRegion12' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShortKhale.Gen.shortB_of_khale' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShortKhale.YR.shortGen_of_khale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.Khale.intermediate' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.Khale.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.Khale.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Headlines.Khale.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/FourAudit.lean](BV/FourAudit.lean)

```text
'Young.Review.classMass_of_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.short_of_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.shortFour_of_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.shortGen_of_yr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.shortFour_of_khale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.FM.fourthMoment_of_forms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_final_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_of_khale' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/PublishedAudit.lean](BV/PublishedAudit.lean)

```text
'Review.Lemma1.lemma1_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.siegelZeroFree_proved' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.width_of_tera' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.width_of_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.six_doublings_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.prime_targets_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Review.Combined.primes_one_mod_64_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.FD.transferHyp_of_tera' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.FM.formsHyp_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Review.four_doublings_two_theorems' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [BV/SharpAudit.lean](BV/SharpAudit.lean)

```text
'Young.Explicit3.pairCountPos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.pairCount_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.moments_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.three_cutoff_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshBound.cutoffWith_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshBound.cutoff_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshBound.uniform_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshPairBound.cutoff_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshPairBound.uniform_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshProgressions.windows_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshProgressions.cutoff_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'MeshUniform.uniform_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.cutoff_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.uniform_exact_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.golay_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.uniform_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.sharp_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.uniform_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.cutoff_of_published_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.uniform_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.cutoff_of_published' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.uniform_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.golay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.block' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.good_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.count_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit3.pairCountPos_of_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.pairCount' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewCutoff.moments' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Adaptive.Plan.run' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Adaptive.initial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Adaptive.base1391' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Adaptive.small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Adaptive.base3900' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.middle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.initialGood' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.few' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.weak' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Published.packets' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### [Audit.lean](Audit.lean)

```text
'Young.density_of_supply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Pairs.combine' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.R.fill' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.PacketRows.width' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.largePower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.weighingGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.secondMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.density_of_primeData' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Triple.Valid.common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.auxiliaryPrime' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.primeConference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.tripleMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.certificateWidth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.widths_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.density_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.firstMoment' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.finiteTemplateObstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Quaternion.familyGram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Quaternion.families' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.divisorVariance' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.fourInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.odd_orders_of_dense_packets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.compressed_product_two_reindex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.pairConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.density_from_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.cutoff_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Almost.almost_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.exists_sum_gcd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.G_pow_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Almost.density_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.bitScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.chooseScale' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.density_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.exists_blockConference' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.exists_blockConference_two_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.ConferenceFactor.of_isPrimePow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.cutoff_pos_of_estimates' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.young_density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Quaternion.twist_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.skew_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.R.half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.basePacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.costComparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.exactPacket' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.weakStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.primeFill' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.prime4096' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.smallerWidths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.smallerCutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.prime4096_of_odd_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.all_labels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.double_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Triple.Valid.collisionClass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.density_of_sieves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.exists_sum_G_pow_modEq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.largeDivisors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.density' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.density_of_weighted_sieves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.six_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.cutoff_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.four_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.six_doublings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.prime_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.primes_one_mod_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Results.fourConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.primePairs_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.denominator_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.sum_log_div_primesLE_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Three.uniform_of_fourier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.primePairs_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.log_denominator' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.concat_norm_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.iterate_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.concat_gram' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Balanced.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.elementary_sieve' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.affine_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Two.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.periodic_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.input_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Scalar.grid_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.largePrimeBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.density_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Dyadic.count_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.counts_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.density_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.AppendixA.step' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.AppendixA.packet_uniform_widths' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.A11.density_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.cover_range' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Explicit.Golay.base3918' depends on axioms: [propext, Classical.choice, Quot.sound]
'ReviewGolay.lengths_hyp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Sieve.weightedSieves' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.Six.six_products' depends on axioms: [propext, Classical.choice, Quot.sound]
'Young.A11.density_six_of_relative' depends on axioms: [propext, Classical.choice, Quot.sound]
```
