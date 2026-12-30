# Lean declarations in Hadamard orders after Young

Every declaration cited in the verification tables is available. The
port already contains the proof from the published Helfgott estimate
and its numerical certificates. This project restores the seven absent
theorem names and supplies the stronger statements needed where the
table descriptions go beyond the cited types.

The inventory covers all 79 distinct declarations in Farrell
2612.09452, Appendix A, including the named inputs. It records 133
distinct pairs of a declaration and a table row. The seven restored
theorems are B7, B8, C5, the two in D8 and both in G. The files here
import the port at Lean 4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

## Reading the tables

Each reference below gives the item and the row in the corresponding
`lean-*.tex` table in 2612.09452, Appendix A. H means `lean-headlines`.
For example, A1 and H5 cite the same theorem. Rows in a hypothesis
table are counted separately. B-hyp and E-hyp are the lower panels of
B and E. The summary table repeats two named inputs. Namespace and
file names in the captions are not declarations. Each row lists the tables
that name the declaration explicitly. The names are fully qualified,
including those abbreviated in D, F and H.

A linked path starting with `BV/`, `Young/` or `ButsonTowers/` is
relative to the sibling [port](../after-young/). The other files
belong to this package. Each link points to the actual declaration.
The last column records the statement checked against that row.
[RestoreStatements.lean](RestoreStatements.lean) also checks the shared conclusions
and hypothesis lists by type, including the different denominators
in B1 and B2.

In these tables H(n) means a real Hadamard matrix exists at order n.
D(x) counts distinct positive orders up to x, and
tower(k) = 2^(2^(2^k)). The eventual counts in A, B and C use natural
endpoints and quantify over every real e > 0 where applicable. The
bounds on D(x) in items D and E use real endpoints. An axiom audit does not
discharge a theorem's explicit hypotheses. In particular, the word
"verified" in 2612.09452, Appendix A, refers to a repeated check
of the stated implication.

## A. Almost all multiples of 64

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| A1, H5 | `Review.Combined.six_doublings_two` | [BV/WithBV/Published.lean](../after-young/BV/WithBV/Published.lean#L35) | Odd exceptions to order 64m are at most e*x. Assumes Teravainen and Khale. |
| A2 | `Review.Combined.six_doublings_of_short` | [BV/WithBV/AlmostResults.lean](../after-young/BV/WithBV/AlmostResults.lean#L59) | Same count from Lemma1AlmostFromTwo and Short. |
| A3 | `Young.Headlines.six_doublings` | [Young/Headlines.lean](../after-young/Young/Headlines.lean#L15) | Same count from ThreeLogSmooth and AlmostTuples. |
| A4 | `Young.Tuples.almostCounts` | [Young/TupleCounts.lean](../after-young/Young/TupleCounts.lean#L58) | Those two inputs give AlmostCounts, including the matrix witnesses. |
| A5 | `Young.Almost.density_of_estimates` | [Young/Almost.lean](../after-young/Young/Almost.lean#L82) | AlmostCounts gives D(x) >= (1/64 - e)*x eventually. |
| A4 | `Young.Results.AlmostCounts` | [Young/Results.lean](../after-young/Young/Results.lean#L73) | For each e > 0 the matrix form of the estimates holds eventually. |
| A1, A-hyp 1, B1, B-hyp 2, C7, C-hyp2 3 | `Review.Lemma1.TeravainenThm11` | [BV/WithBV/Review/Lemma1/Tera.lean](../after-young/BV/WithBV/Review/Lemma1/Tera.lean#L74) | Normalized Gowers estimate for k >= 2 on (X,X+H] for 2 <= X^(5/8+e) <= H <= X and 2 <= w <= exp(log(X)^(1/10)). |
| A1, A-hyp 1, B1, B-hyp 2, C7, C-hyp2 4 | `ShortKhale.KhaleThm11` | [BV/WithBV/ShortKhale/Regions.lean](../after-young/BV/WithBV/ShortKhale/Regions.lean#L31) | Both zero-free regions for every character of modulus at least 3. The second uses an existential height threshold. |
| A2, A-hyp 2, B3, B-hyp 3 | `Review.Almost.Lemma1AlmostFromTwo` | [BV/WithBV/Review/Almost/Forms18Of.lean](../after-young/BV/WithBV/Review/Almost/Forms18Of.lean#L54) | All 256 choices on the 18 forms, common main factor, local products and error O(Y^7 Delta^(-6) log(Y)^(-A)), for z >= 2. |
| A2, A-hyp 3, B3, B-hyp 3 | `Review.Almost.Short` | [BV/WithBV/Review/Almost/ShortDef.lean](../after-young/BV/WithBV/Review/Almost/ShortDef.lean#L38) | Mean square with measure dt/t for reduced classes, d <= log(X)^2, with the specified smooth weights and coefficients. |
| A3, A-hyp 4, B-hyp 1, C5, C-hyp 1, E2, summary B and E | `ButsonTowers.ShortIntervalLengths.ThreeLogSmooth` | [ButsonTowers/ShortIntervalPrimeFactors.lean](../after-young/ButsonTowers/ShortIntervalPrimeFactors.lean#L19) | Three positive summands for n >= n0. Every prime divisor is at most log(n)^k. E2 uses k = 200 and n0 = 2^3900. |
| A3, A-hyp 5 | `Young.Tuples.AlmostTuples` | [Young/TupleCounts.lean](../after-young/Young/TupleCounts.lean#L46) | For every C and e > 0, reciprocal prime mass at least 8/e and at most (e/4)*x/p odd exceptions to the tuple and width test per prime. |

## B. Prime targets

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| B1, H6 | `Review.Combined.prime_targets_two` | [BV/WithBV/Published.lean](../after-young/BV/WithBV/Published.lean#L39) | At most e*x/log(x) prime exceptions to order 4096P, from Teravainen and Khale. |
| B2, H7 | `Review.Combined.primes_one_mod_64_two` | [BV/WithBV/Published.lean](../after-young/BV/WithBV/Published.lean#L44) | At most a fraction e of primes P = 1 mod 64 miss order 4P, from the same inputs. |
| B3 | `Review.Combined.prime_targets_of_short` | [BV/WithBV/AlmostResults.lean](../after-young/BV/WithBV/AlmostResults.lean#L63) | B1 from Lemma1AlmostFromTwo and Short. |
| B4 | `Review.Combined.primes_one_mod_64_of_short` | [BV/WithBV/AlmostResults.lean](../after-young/BV/WithBV/AlmostResults.lean#L68) | B2 from Lemma1AlmostFromTwo and Short. |
| B5 | `Young.PrimesReview.prime_targets_closed` | [BV/WithBV/PrimesClosed.lean](../after-young/BV/WithBV/PrimesClosed.lean#L24) | B1 from ThreeLogSmooth and AlmostWidth. |
| B6 | `Young.PrimesReview.primes_one_mod_64_closed` | [BV/WithBV/PrimesClosed.lean](../after-young/BV/WithBV/PrimesClosed.lean#L30) | B2 from ThreeLogSmooth and AlmostWidth. |
| B7 | `Young.PrimesReview.prime_targets_final` | [PrimesFinal.lean](PrimesFinal.lean#L10) | B1 from AlmostWidth alone. |
| B8 | `Young.PrimesReview.primes_one_mod_64_final` | [PrimesFinal.lean](PrimesFinal.lean#L16) | B2 from AlmostWidth alone. |
| B7, B8, B-hyp 4, summary B | `Young.PrimesReview.AlmostWidth` | [BV/WithBV/PrimesInputs.lean](../after-young/BV/WithBV/PrimesInputs.lean#L84) | At most e*X odd exceptions on [X,2X] to R(8n,b) with 8 dividing b, 16 not dividing b and b <= 200 exp(2 log(X)^(9/10)). |

## C. Order 16m

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| C1 | `Young.Headlines.four_doublings` | [Young/Headlines.lean](../after-young/Young/Headlines.lean#L11) | At least d*x odd m <= x with H(16m) eventually, for some d > 0. Assumes ThreeLogSmooth and FourTuples. |
| C2 | `Young.Results.fourConstruction` | [Young/TwinAssembly.lean](../after-young/Young/TwinAssembly.lean#L112) | Paired supports at weight 8n and width 2d. Compression gives R(4n,4d). See fourMatrix below. |
| C3 | `Young.Review.four_doublings_class` | [BV/WithBV/Four/FourFinal.lean](../after-young/BV/WithBV/Four/FourFinal.lean#L41) | C1 from ThreeLogSmooth, Replace, ClassMass and SecondMoment. |
| C4 | `Young.Review.four_doublings_parts` | [BV/WithBV/Four/FourFinal.lean](../after-young/BV/WithBV/Four/FourFinal.lean#L49) | C3 with FourLarge and HolderSum in place of SecondMoment. |
| C5 | `Young.Review.four_doublings_52_final` | [FourFinal2.lean](FourFinal2.lean#L10) | C1 from Replace, ClassMass and FourLarge alone. |
| C6, H11 | `Young.Review.four_doublings_final_two` | [BV/WithBV/Four/FourHeadline.lean](../after-young/BV/WithBV/Four/FourHeadline.lean#L31) | C1 from FormsHyp and ShortFour. |
| C7, H8 | `Young.Review.four_doublings_two_theorems` | [BV/WithBV/Four/FourPublished.lean](../after-young/BV/WithBV/Four/FourPublished.lean#L25) | C1 from Teravainen and Khale. |
| C3, C-hyp 2 | `Young.Tuples.FourTuples` | [Young/TupleCounts.lean](../after-young/Young/TupleCounts.lean#L106) | Auxiliary primes of reciprocal mass at least one, each with at least c*x/p admissible odd cofactors with d = lcm(u,v) <= p/2^k. The compressed matrix has width 4d. |
| C5, C-hyp 2 and 3 | `Young.Review.Replace` | [BV/WithBV/Four/FourFirst.lean](../after-young/BV/WithBV/Four/FourFirst.lean#L47) | Squared replacement error summed over p is O(XY^2/log(X)^3) with cutoff log(X)^12. |
| C5, C-hyp 2 and 4 | `Young.Review.ClassMass` | [BV/WithBV/Four/ClassMass.lean](../after-young/BV/WithBV/Four/ClassMass.lean#L27) | Mass M0/phi(d)^3 for allowed classes with d <= log(X)^B, M0 >= aXY, error <= XY/log(X)^A. |
| C4, C-hyp 2, 5 and 6 | `Young.Review.SecondMoment` | [BV/WithBV/Four/FourMoments.lean](../after-young/BV/WithBV/Four/FourMoments.lean#L64) | Sum of T(n)^2 is O(XY^2). |
| C5, C-hyp 6 | `Young.Review.FourLarge` | [BV/WithBV/Four/SecondReduce.lean](../after-young/BV/WithBV/Four/SecondReduce.lean#L27) | Four-class upper bound for the noncoincident pairs in the second moment. |
| C5, C-hyp 6 | `Young.Review.HolderSum` | [BV/WithBV/Four/SecondReduce.lean](../after-young/BV/WithBV/Four/SecondReduce.lean#L35) | The corresponding unnormalized weighted Holder sum is O(Y^4). |
| C6, C-hyp2 1 | `Young.FM.FormsHyp` | [BV/WithBV/FM/Main.lean](../after-young/BV/WithBV/FM/Main.lean#L66) | Fourth moment with 18 forms, cutoff log(X)^12 and error O(Y^7/log(X)^13). |
| C6, C-hyp2 2 | `Young.Review.ShortFour` | [BV/WithBV/Four/CMDefs.lean](../after-young/BV/WithBV/Four/CMDefs.lean#L42) | Short interval estimate for each integer exponent B >= 2 on log(X), hence allowing any fixed power. |

## D. Explicit bounds

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| D1, H2 | `Young.Published.sharp_weak` | [BV/WithBV/Sharp/SharpUniform.lean](../after-young/BV/WithBV/Sharp/SharpUniform.lean#L131) | D(x) >= x/2^1678 for x >= 1 and D(x) > x/3264000000 from tower(1769), given BMORTheorem12 and HelfgottWeak. |
| D2, H3 | `Young.Published.sharp` | [BV/WithBV/Sharp/SharpUniform.lean](../after-young/BV/WithBV/Sharp/SharpUniform.lean#L140) | Same two bounds given BMORTheorem12 and HelfgottMain. |
| D3 | `ReviewCutoff.uniform_of_published` | [BV/WithBV/Sharp/ReviewCutoff.lean](../after-young/BV/WithBV/Sharp/ReviewCutoff.lean#L24) | Same published inputs give D(x) >= x/2^29393 for every real x >= 1. |
| D4 | `ReviewCutoff.cutoff_of_published` | [BV/WithBV/Sharp/ReviewCutoff.lean](../after-young/BV/WithBV/Sharp/ReviewCutoff.lean#L28) | Same published inputs give D(x) > x/3264000000 from tower(29996). |
| D5 | `Young.Six.six_products` | [Young/Six/Top.lean](../after-young/Young/Six/Top.lean#L26) | Six products, each with 2k+2 positive factors below 2^bits(j), in each prescribed bit range. |
| D6 | `ReviewMoments.momentHyp` | [BV/WithBV/Sharp/BridgeArithLS.lean](../after-young/BV/WithBV/Sharp/BridgeArithLS.lean#L17) | The bound with coefficient 34000000 after multiplication by Z, for sqrt(log Z) <= 2^l <= 2 sqrt(log Z). The square count is the number of triples plus ordered collisions. |
| D7 | `ReviewGolay.golay_exists` | [Young/ReviewGolay.lean](../after-young/Young/ReviewGolay.lean#L405) | A binary Golay pair at every length 2^a 10^b 26^c. |
| D7 | `ReviewGolay.lengths_hyp` | [Young/ReviewGolay.lean](../after-young/Young/ReviewGolay.lean#L733) | The order-two packet statement for 10^b 26^c. See all_lengths below for the power of two. |
| D8 | `ReviewGreedy.greedy_base_3957` | [ReviewGreedy.lean](ReviewGreedy.lean#L168) | Exact length n at cost 377 for 1 <= n < 2^3957. |
| D8 | `ReviewGreedy.greedy_base_1391` | [ReviewGreedy.lean](ReviewGreedy.lean#L172) | Exact length n at cost 229 for 1 <= n < 2^1391. |
| D9 | `ReviewEuler.E26_lt` | [BV/WithBV/Sharp/ReviewEuler.lean](../after-young/BV/WithBV/Sharp/ReviewEuler.lean#L243) | The E26 product is <= 16/5 at every truncation. See the strict version below. |
| D9 | `ReviewEuler.E12_lt` | [BV/WithBV/Sharp/ReviewEuler.lean](../after-young/BV/WithBV/Sharp/ReviewEuler.lean#L247) | The E12 product is <= 131/100 at every truncation. See the strict version below. |
| D9 | `ReviewEuler.H_lt` | [BV/WithBV/Sharp/ReviewEuler.lean](../after-young/BV/WithBV/Sharp/ReviewEuler.lean#L251) | The H product including 9/8 is <= 4 at every truncation. See the strict version below. |
| D9 | `ReviewEuler.appB_coefficient` | [BV/WithBV/Sharp/ReviewEuler.lean](../after-young/BV/WithBV/Sharp/ReviewEuler.lean#L258) | The coefficient is strictly below 33100000 for each N. |
| D9 | `ReviewEuler.H_euler` | [BV/WithBV/Sharp/ReviewEuler.lean](../after-young/BV/WithBV/Sharp/ReviewEuler.lean#L492) | The infinite series for H equals the product over prime powers. |
| D1, D2, D3, D-hyp 1 | `ReviewCutoff.BMORTheorem12` | [BV/WithBV/Sharp/PublishedBMOR.lean](../after-young/BV/WithBV/Sharp/PublishedBMOR.lean#L12) | Theta in reduced classes for q >= 3 with threshold <= x0(q) and coefficient <= 1/840 or 1/160. |
| D1, D-hyp 2 | `Young.Explicit3.HelfgottWeak` | [BV/WithBV/Explicit3/SupC.lean](../after-young/BV/WithBV/Explicit3/SupC.lean#L28) | Two bounds for the normalized smoothed sum when log(x) >= 4000, split at q = x^(1/3)/6. |
| D2, D3, D-hyp 3 | `Young.Explicit3.HelfgottMain` | [BV/WithBV/Explicit3/Helfgott.lean](../after-young/BV/WithBV/Explicit3/Helfgott.lean#L40) | Both published ranges with the coefficient 0.5 discussed in Appendix A, item D. |

## E. Positive density and smooth summands

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| E1, H1 | `Young.positiveDensity_six` | [BV/WithBV/Density.lean](../after-young/BV/WithBV/Density.lean#L15) | Positive lower density of odd m with H(64m) and of Hadamard orders, with one positive constant and no hypotheses. |
| E2, H4 | `Young.threeLogSmooth` | [Young/Three/Top.lean](../after-young/Young/Three/Top.lean#L47) | ThreeLogSmooth 200 (2^3900) with no hypotheses. |
| E3 | `Young.A11.young_density` | [Young/A11.lean](../after-young/Young/A11.lean#L293) | E1 given k >= 1, FiveLogSmooth, LinearForms, SiegelWalfisz and UniformBound CollisionBound. |
| E4 | `Young.Analytic.young_density_DS` | [BV/WithBV/Final.lean](../after-young/BV/WithBV/Final.lean#L21) | E1 given DrappeauShaoSquares and LinearForms. |
| E-hyp 1 | `Young.AppendixA.FiveLogSmooth` | [Young/AppendixA.lean](../after-young/Young/AppendixA.lean#L25) | At most five squares of positive log-smooth integers. |
| E-hyp 2 | `Young.AppendixA.DrappeauShaoSquares` | [Young/DrappeauShao.lean](../after-young/Young/DrappeauShao.lean#L15) | Exactly five such squares with positive bases at most sqrt(N), for some exponent and threshold. |
| E-hyp 3 | `Young.LinearForms` | [Young/Normalized.lean](../after-young/Young/Normalized.lean#L88) | The lower bound a*4^s/s^3 for the odd pairs in F9 for some a > 0. |
| E-hyp 4 | `Young.SiegelWalfisz` | [Young/Reciprocals.lean](../after-young/Young/Reciprocals.lean#L15) | Dyadic prime counts for reduced classes modulo powers of two with logarithmic integral main term. |
| E-hyp 5 | `Young.CollisionBound` | [Young/Normalized.lean](../after-young/Young/Normalized.lean#L39) | The per-scale collision inequality. E3 takes its uniform form for s^2/2 <= j <= 2s^2. |

## F. Analytic estimates

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| F1 | `Young.Analytic.bv` | [BV/WithBV/BV.lean](../after-young/BV/WithBV/BV.lean#L17) | Sum of maximal prime count errors over q <= x^theta for theta < 1/2, A >= 1, using pi(x)/phi(q). |
| F2 | `Young.Analytic.siegelWalfisz` | [BV/WithBV/BV.lean](../after-young/BV/WithBV/BV.lean#L23) | Exponential decay for the von Mangoldt sum against each nonprincipal character, modulus <= log(x)^A. |
| F3 | `Young.Analytic.siegelWalfiszAP` | [BV/WithBV/SiegelWalfiszAP.lean](../after-young/BV/WithBV/SiegelWalfiszAP.lean#L22) | Reduced class psi compared with psi(x)/phi(N), including the correction log(N) log(x)/log(2). |
| F4 | `Young.Analytic.pntAP` | [BV/WithBV/PNTAP.lean](../after-young/BV/WithBV/PNTAP.lean#L182) | Prime count compared with li(n)/phi(q), error O(n/log(n)^A) uniformly for q^4 <= n. |
| F5 | `Young.Analytic.siegelLower` | [BV/WithBV/Siegel.lean](../after-young/BV/WithBV/Siegel.lean#L12) | Lower bound on Re L(1,chi) for real nonprincipal primitive characters, q >= 3. See siegelLowerAll below. |
| F5 | `Young.Analytic.siegelZeroFree` | [BV/WithBV/Siegel.lean](../after-young/BV/WithBV/Siegel.lean#L18) | Real zero exclusion above 1 - c(e)*q^(-e) for all real nonprincipal characters. |
| F6 | `Young.Analytic.characterLargeSieve` | [BV/WithBV/BV.lean](../after-young/BV/WithBV/BV.lean#L35) | Multiplicative large sieve with constant 36 over primitive characters. |
| F7 | `Young.Analytic.progressionCount` | [BV/WithBV/BV.lean](../after-young/BV/WithBV/BV.lean#L20) | At least c*x/log(x) primes P = 1 mod 64 for some c > 0. |
| F8 | `RHDirect.Vinogradov.vinogradov_minor_arc_sup_bound` | [BV/WithBV/Circle/VinogradovMinorArcBound.lean](../after-young/BV/WithBV/Circle/VinogradovMinorArcBound.lean#L2535) | Log-weighted prime exponential sum on the minor arcs is O(N/log(N)^A) for each A >= 0. |
| F9 | `Young.Linear.linearForms` | [BV/WithBV/Circle/LinMain.lean](../after-young/BV/WithBV/Circle/LinMain.lean#L268) | LinearForms for the odd pairs (u,v) in [Y,2Y] x [2Y,3Y] with 2u-1, 2v-1 and 2(u+2v)-1 prime. |

## G. Reflected correlations

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| G1 | `Young.Mirror.obstruction` | [ScalarMirror.lean](ScalarMirror.lean#L55) | Zero summed aperiodic correlation on [b,s], 0 < b and 2b <= a <= 2s imply 4 divides r*a. |
| G2 | `Young.Mirror.fold_obstruction` | [ScalarMirror.lean](ScalarMirror.lean#L84) | With c <= b and 2b <= a <= 2(b+c), cancellation at d and a+b+c-d for all 0 < d < a+b+c implies 4 divides r*a. |

## Other rows of the headline table

| Table row | Lean declaration | Source file | Statement |
| --- | --- | --- | --- |
| H9 (A) | `Young.Headlines.Khale.six_doublings` | [BV/WithBV/KhaleResults.lean](../after-young/BV/WithBV/KhaleResults.lean#L13) | A1 from Lemma1AlmostFromTwo and Khale. |
| H9 (B) | `Young.Headlines.Khale.prime_targets` | [BV/WithBV/KhaleResults.lean](../after-young/BV/WithBV/KhaleResults.lean#L17) | B1 from Lemma1AlmostFromTwo and Khale. |
| H9 (B) | `Young.Headlines.Khale.primes_one_mod_64` | [BV/WithBV/KhaleResults.lean](../after-young/BV/WithBV/KhaleResults.lean#L22) | B2 from Lemma1AlmostFromTwo and Khale. |
| H10 (C) | `Young.Review.four_doublings_of_khale` | [BV/WithBV/FourKhale.lean](../after-young/BV/WithBV/FourKhale.lean#L14) | C1 from FormsHyp and Khale. |

## Statement details

The following distinctions matter when using the results in
2612.09452, Appendix A.

* A2, B3 and B4 assume `Lemma1AlmostFromTwo`. The Euler product stops
  at floor(log(Y)^A). One constant works for every integer z >= 2 and
  real A > 0, but the threshold for X may depend on both. Appendix B,
  item A discusses this choice. The proof of A1 uses the weaker relative
  error o(1) described in Appendix A, item A. In C6, `FormsHyp` takes
  z = log(X)^12 and stops the product at floor(Y).
* A2, B3 and B4 use `Short` at natural X. C6 uses `ShortFour` at real X.
  Both integrate over [X,2X], as in A-hyp 3. The short interval lemma
  in Section 3.5 integrates to 2X+1 and assumes 0 <= b <= 1. Both
  Lean hypotheses allow any nonnegative smooth b with the specified
  support and plateau. The particular cutoffs used in the deductions
  satisfy b <= 1 by `Review.Almost.bBump_props` and
  `Young.Review.bB_props`.
* C2 gives the paired supports before compression. The theorem
  `Restore.fourMatrix` in [RestoreStatements.lean](RestoreStatements.lean) applies
  `Young.R.half` to give the matrix in Section 5. The filling argument
  in [Young/Results.lean](../after-young/Young/Results.lean) then uses
  the dyadic width and the auxiliary Hadamard matrix.
* D1 and D2 have the same conclusions. In the port, `sharp` applies
  `sharp_weak` to `Young.Explicit3.helfgottWeak_of_main`. D2 still
  assumes the published estimate with its disputed coefficient. Appendix
  A, item D explains why D1 uses the weak estimate. D3 and D4 in the
  port weaken the stronger bounds. Their types agree with the table,
  although the deduction now uses the two-product proof.
* D7 uses packet cost one for matrices of order two. The cited
  `lengths_hyp` takes only exponents of 10 and 26.
  [PacketChecks.lean](PacketChecks.lean) proves
  `ReviewGolay.all_lengths` at the full length by applying
  `ReviewGolay.packetAt_golay` to `golay_exists`.
* D8 keeps the recovered constructors and the predicate
  `ReviewGreedy.Pk w e n`, meaning length 2^e times n at cost w.
  The draft already states both target bounds. The proof tracks the
  powers of two still needed when a binomial is selected. The port
  supplies the bit limits after 93 and 56 iterations.
  `ReviewGreedy.Len.packet` and `ReviewGreedy.Pk.packet` in
  [PacketChecks.lean](PacketChecks.lean) also interpret the calculus
  in the port's matrix certificates, using the rules of Section 6.2.
* D9 says "below". The cited product theorems use non-strict
  inequalities. [EulerStrict.lean](EulerStrict.lean) reuses the port's
  rational partial products and tail estimates with tighter intermediate
  bounds. `ReviewEuler.E26_strict`, `ReviewEuler.E12_strict` and
  `ReviewEuler.H_strict` give the strict inequalities for every N.
* E3 and E4 say "the same" after the smooth-summands row. Their
  conclusion is E1, as explained in Appendix A, item E. E3 takes
  `1 <= k` in addition to the four analytic inputs. Its collision
  assumption is `Young.UniformBound Young.CollisionBound`.
* F5 omits primitivity for the lower bound.
  [SiegelAll.lean](SiegelAll.lean) proves
  `Young.Analytic.siegelLowerAll` for every real nonprincipal
  character. For d = e/2 apply the primitive estimate at the conductor.
  Every extra Euler factor at 1 is at least 1/2. For p >= 2^(1/d)
  this is at least p^(-d). The finitely many smaller primes cost a
  constant depending only on e. The product of distinct primes dividing
  q is at most q, which supplies the remaining q^(-d).
* G uses r words of each length, indexed from zero. A Boolean true
  represents a minus sign. Adding lags d and a-d counts each bit twice
  among the endpoints, so the sum is r*a modulo four. The two middle
  lags suffice, even if they coincide. In the folded case the shorter
  words vanish on [b,b+c] and the reflected lag is at least a. The
  argument follows wall-4m.md, Section 3.1. These are the two supporting
  identities in Appendix A, item G. The separate Section 7 obstruction
  theorems are outside that table.

## Build and audit

Use the prepared `young` package at `../after-young`.
Follow the [port build instructions](../after-young/README.md#building-and-checking)
once, including its compatibility patches and cached dependencies.
In a new checkout of this directory, the following commands share
those pinned packages, build the restoration and run the audit.

```sh
mkdir -p .lake
ln -s ../../after-young/.lake/packages .lake/packages
export LEAN_NUM_THREADS=2
lake env python3 check.py
```

[check.py](check.py) recompiles each restoration module from source
in dependency order, then runs [Audit.lean](Audit.lean). The default
`lake build` target also compiles the audit. The Python check requires
one result per requested name and rejects any axiom outside
`propext`, `Classical.choice` and `Quot.sound`. The audit includes the
79 citations, the two additional results named in the prose of
Appendix A, items D and F, and 14 local supporting results.
The sequential check and a separate `lake build` against the rebuilt
port produced the same 95 axiom lists. Lake reports local changes in
the three dependencies patched by the port.

## Mesh certificates

The snapshot and port contain identical copies of
[SharpUniform.lean](../after-young/BV/WithBV/Sharp/SharpUniform.lean)
and [MeshData.lean](../after-young/BV/WithBV/Sharp/MeshData.lean).
[make_mesh.py](make_mesh.py) independently regenerates the latter
byte for byte from 2612.09452, Section 6.2.1. It checks the three set
sizes and all nine maximum gaps. It encodes each chosen length using
[AdaptiveMesh.lean](../after-young/BV/WithBV/Sharp/AdaptiveMesh.lean).
Lean checks the gaps and the packet witnesses. Python is not a proof
dependency.

The following comparison should produce no difference. The script
writes only to standard output, so the port stays unchanged.

```sh
python3 make_mesh.py | cmp - ../after-young/BV/WithBV/Sharp/MeshData.lean
```
