# Teravainen and the after-Young proof

The after-Young conclusions still need analytic estimates on nilsequences
and on twisted convolutions. Lean now proves the arithmetic decomposition,
the comparison of the models and the passage from these estimates to the
interval bound. All four conclusions follow from eight explicit estimates
at order 17, with no hypothesis at any other order.

There are three ways to use the reduction.

* [Teravainen.lean](Teravainen.lean) takes `CutoffAt 17 (1/32)`,
  the large X case of T Proposition 7.2 for the Cramer weight.
  [Uniformity.lean](Teravainen/Uniformity.lean) also proves the exact
  imported statement `Review.Lemma1.TeravainenThm11` from
  `MaximalCutoff`, the family of those estimates for all k and e.
* [TeravainenBridge.lean](bridge/TeravainenBridge.lean),
  `cutoff_from_step`, proves that single instance from LSS Theorem
  1.2 and the step reduction of T Proposition 7.1 at the parameters
  below. The major arc estimate on progressions has no open hypotheses.
* The same file proves `cutoff17` and all four conclusions from the
  individual estimates in `Estimates 17 (1/64)`. Its `theorem11`
  proves the full imported statement from the corresponding family
  of estimates. Neither route assumes the imported theorem. The
  estimates remain explicit arguments to Lean theorems.

Both after-Young arguments use the exponent 1/8. The partition in
`choose_blocks` reduces this to 1/32 at the maximal cutoff. Rounding
real endpoints to integers in T (7.17) gives 1/64. The two applications
of `uniform17`, in `forms17` and `transfer17`, avoid requesting other
orders or length exponents. The imported after-Young tree was read only.

## Uses in the port

I searched the port's Lean files for TeravainenThm11 and traced both
destructurings. Paths here are relative to BV/WithBV.

* Review/Lemma1/Tera.lean defines the Prop, the two models, diffT and
  normI. Review/Lemma1/Weak.lean, lemma1_weak, specializes to k = 17
  and eps = 1/8. Review/Lemma1/FinalH.lean, sigma_final, uses the
  estimate twice via FinalG.lean, tera_apply. The two cutoffs are
  L^C1 and L/100. In Steps.lean and FD/TeraSlot.lean, k = 16 in
  Tera2.lean's tera_gS means normI (k + 1).
* Review/Lemma1/Final.lean, almostTuples_of_tera and six_doublings_of_tera,
  pass this through forms18_of_weak. TeraResults.lean has width_of_tera
  and the three resulting theorems. Published.lean has forms18_of_tera,
  width_of_two, six_doublings_two, prime_targets_two and
  primes_one_mod_64_two.
* FD/Final.lean, transferHyp_of_tera, specializes to the same k and eps
  with w = (log X)^(31 * 2^19) in its outer variable. It feeds
  Four/FourPublished.lean, four_doublings_two_theorems.
* AfterYoung.lean gives Young.Published.six_doublings, prime_targets,
  primes_one_mod_64 and four_doublings. BV/AfterYoungAudit.lean and
  BV/PublishedAudit.lean print or test these interfaces.

The intervals in FinalG.X0H0 and FD/Final.interval_facts have comparable
length and starting point. Restricting k alone would save little because
the cube arguments are uniform. Matthiesen, Teravainen and Wang,
[arXiv:2405.12190v3, Proposition 4.6](https://arxiv.org/abs/2405.12190v3),
starts at 1 and requires w >= exp((log log N)^(1/c_k)). This does not
supply the small cutoffs. The qualitative bound in T (1.2) lacks the
rate used to absorb the powers of log in these proofs.

## Dependency tree

T denotes [arXiv:2610.03707v2](https://arxiv.org/abs/2610.03707v2).
Each row gives the children needed in T's proof. A missing row entry
in the library inventory below means I found no matching Lean statement
or proof in the searched sources. This is a map of the published
inputs. The checked reductions below describe the Lean proofs.

| T result | Direct inputs and role |
| --- | --- |
| Theorem 1.1, pp. 51 to 52 | Proposition 7.2 and Lemma 6.4, interval triangle inequality, counting admissible block labels of cubes, Gowers Cauchy-Schwarz and interval cube counts |
| Lemma 6.4, (6.14) | Lemma 6.2, expansion and cancellation in (6.15), Lemma 6.3, exceptional pair cases (6.16) and (6.17), T Section 1, Montgomery and Vaughan I, Corollary 11.10 |
| Lemma 6.3 | Lemma 6.2 at equal cutoffs, TT Lemma 5.6, conductor and totient bounds, freezing the real power in (6.13) |
| Lemma 6.2 | TT Proposition 5.2 and proof of Theorem 2.5 at (5.15), residue classes in the cube polytope, sieve and local factors in T (6.8) and (6.9) |
| Proposition 7.2 | Lemma 6.3 for (7.20), Lemma 3.9 for (7.22), Proposition 7.1 iterated at (7.25), Proposition 6.8 on the final progression, (7.28) |
| Proposition 7.1 | Lemmas 3.10, 6.6, Propositions 4.3, 4.5, 5.2, Lemma 6.7 and Proposition 6.8 for the abelian case, Lemma 3.8, L Lemmas B.3, B.4, B.6, B.9, B.12, B.13 and B.15 for descent |
| Lemma 3.9 | LSS Theorem 1.2 on a translate, with the normalization in LSS Section 1 |
| Lemmas 3.8 and 3.10 | L Lemmas B.13(i), B.14 for periodicity, LSS Lemma 3.10 and L Lemmas A.6 and 2.2 for vertical Fourier reduction |
| Lemma 3.12 and Theorem 3.13 | L Lemmas A.1, B.3 and Theorem 4, T Definitions 3.1 to 3.7 and 3.11 |
| Proposition 4.3 | T Definition 4.1, Theorem 3.13, Lemma 4.2, M Lemma 2.2(iii) |
| Lemma 4.2 | L Lemmas A.9 and A.12, M2 (2.3), M Corollary 2.4, T Lemma 3.12 |
| Proposition 4.5 | M Lemma 2.17 and Corollary 8.2, T Proposition 4.3, Theorem 3.13 and Lemmas 4.4 and 4.2 |
| Lemma 4.4 | L Lemmas A.9 and A.11, T Lemma 3.12, polynomial interpolation along quadratic paths |
| Proposition 5.2 | Four variable corner correlation, L Lemma B.3 and Theorem 4 on product group, T Lemma 5.1 |
| Lemma 5.1 | M2 (2.3), M Corollary 2.4, horizontal characters and commutators, T Lemma 3.12 |
| Lemma 6.6 | Lemmas 6.1 and 6.5, M Lemmas 2.16 (Heath-Brown with L = 10), 2.17 (Shiu), 2.20, 4.3, 3.5(ii) and Proposition 3.4(ii), (3.23) to (3.24) |
| Lemma 6.1 | Iwaniec and Kowalski, Analytic Number Theory, Lemma 6.3 and Mertens product estimate, T (6.1) to (6.5) |
| Lemma 6.5 | M Lemma 3.9(i), partial summation, Vinogradov-Korobov region and reciprocal L bound in T Section 6.2 |
| Lemma 6.7 | M Theorem 4.2(iii), Lemma 2.2(iii), summation by parts on progressions |
| Proposition 6.8 | TZ Theorem 2.1 (2.1), T (6.48) to (6.50), Davenport, Multiplicative Number Theory, 2nd ed., Ch. 17 (9) to (11), Iwaniec and Kowalski Lemma 6.3, MTW Proposition 4.5 |

Here are the source identifiers for those dependencies.

* L is Leng, [arXiv:2312.10772v5](https://arxiv.org/abs/2312.10772v5).
  LSS is Leng, Sah and Sawhney, [arXiv:2402.17994v3](https://arxiv.org/abs/2402.17994v3).
* M is Matomaki, Shao, Tao and Teravainen,
  [arXiv:2204.03754v4](https://arxiv.org/abs/2204.03754v4).
  M2 is Matomaki, Radziwill, Shao, Tao and Teravainen,
  [arXiv:2411.05770v2](https://arxiv.org/abs/2411.05770v2).
* TT is Tao and Teravainen, [arXiv:2107.02158v4](https://arxiv.org/abs/2107.02158v4).
  MTW is [arXiv:2405.12190v3](https://arxiv.org/abs/2405.12190v3).
  TZ is Thorner and Zaman, [arXiv:2108.10878v2](https://arxiv.org/abs/2108.10878v2).

## Dependencies of the external estimates

Here are the next branches of the tree. I found no integrated Lean
proof of the named analytic or nilsequence results. The inventory
identifies the parts that can be reused. The lists for the two long
inverse theorem papers give their main reductions, without tracing
every auxiliary result in their appendices.

* LSS Theorem 1.2 uses induction on the degree. Section 12, Lemma 12.1
  and the proof of Theorem 1.2 use Theorem 6.4, Lemmas 7.2 and 7.4, Lemma B.5 and
  the equivalence calculus in Lemmas C.1 to C.6. For Theorem 6.4 the
  initial correlation is Lemma 6.2. Lemma 6.3 is the degree-rank
  reduction, using Lemmas 8.3 and 9.1, the universal group and quotient
  in Section 10 and multilinearization in Section 11. The base cases
  are listed at the start of the proof of Theorem 1.2.
* L Theorem 4 uses Lemmas 2.1, 2.2, 4.1 and 4.2, the bracket polynomial
  estimates of Section 3 and the quantitative coordinate bounds of
  Appendices A and B. Lemma 3.2 is deduced from Lemma 3.5. Section 3.1
  uses Theorem 6 (Minkowski) and Lemma 3.3 (Ruzsa).
* M Lemma 4.3 uses dyadic division in Lemma 2.16 and the partition in
  Lemma 2.20. The version needed here is T Lemma 6.6, p. 37, including
  M Lemma 2.17 applied to the square of the divisor bound. For the
  high frequency part T (6.28) to (6.31) replace the logarithmic
  saving in M (4.9). T Lemma 6.5 treats the long factor. The short
  sum estimate is M Lemma 3.5(ii), with hypothesis (3.8). M Theorem
  4.2(iii) is used separately for the torus in T (6.37).
* The proofs via TT and TZ in the original paper are bypassed. For the
  sieve the imported Bonferroni inequalities and CRT give the needed
  errors directly. For progressions the GRH estimate for each endpoint
  replaces the zero density argument. Neither the exceptional conductor
  estimates nor T Lemma 6.3 are needed with the imported GRH theorem.

The next table records where the main missing estimates branch again.
The last column distinguishes reusable ingredients from the estimates
I could not find. The independent external statements in this table
are cited as used by the indicated papers.

| Node | Further dependencies | Lean coverage found |
| --- | --- | --- |
| LSS Section 12, proof of Theorem 1.2 | For s = 2, Leng, arXiv:2212.09635, Theorem 8, citing Sanders. For s >= 3, LSS Theorem 6.4 and Lemma 12.1, then symmetrization in (12.1) onward | No quantitative inverse result found |
| LSS Lemmas 8.3 and 9.1 | Lemmas 2.12, 2.13, 7.5, 8.2, Corollary 5.5 and Appendices A and B. Section 9 and Appendix A use Sanders, On the Bogolyubov-Ruzsa lemma, cited in LSS as [52] | TauCeti proves a Bohr set bound with inverse square density cost. This does not give the quasipolynomial dependence in LSS |
| LSS Corollary 5.5 | Lemma 3.10 and Theorem 5.4, which uses Theorem 5.2. LSS cites an earlier numbering of L at Theorem 5.2. The equidistribution theorem in L v5 is Theorem 4 | No quantitative quotient or equidistribution theorem found |
| LSS Lemma 6.3 after Lemma 9.1 | Section 10, Lemmas 10.1, 10.2, 10.4, 10.5 and 10.10 to 10.12. Section 11, Lemma 11.3 and the correlation argument in Section 11.2 using L Lemma A.6 and LSS Lemma B.4 | No quantitative universal group and multilinearization argument found |
| L Section 4.1, proof of Theorem 4 | L Lemmas 2.1, 2.2, 4.1 and 4.2. The product and factorization steps use A.1 to A.4, A.6 to A.8, B.1 to B.4, B.11 and B.13 | Algebraic ingredients in TauCeti, no quantitative proof found |
| L Appendix B, subgroup and rationality steps | B.13 uses B.2, B.3 and B.10. B.14 uses B.13(i). B.15 uses B.2. B.1 and B.2 concern polynomial coordinate changes and the group law | BCH product and adapted bases only |
| M Lemma 3.5(ii) at theta = 5/8 | M pp. 46 to 47 invokes Lemmas 2.17 and 3.8 and a variant of Baker, Harman and Pintz, The difference between consecutive primes II, Lemma 9 with g = 1. M also cites Harman, Prime-detecting sieves, Lemma 7.3 | No corresponding large values estimate found. The elementary moment bound here does not give M Lemma 2.17 in the needed generality |
| M Lemma 3.8 | Character orthogonality and Montgomery and Vaughan I, Corollary 5.3, followed by estimates of the truncated integral | Mathlib orthogonality, TauCeti truncated Perron formula. The required integral estimates remain open |
| M Lemma 3.9(i) | Partial summation and the derivative estimate of Iwaniec and Kowalski, Theorem 8.4, used in M (3.20) | Mathlib Abel summation and TauCeti differencing. No direct version of (3.20) found |
| M Theorem 4.2(iii) | M Section 7 uses Proposition 7.1 and the argument of Matomaki and Shao, Discorrelation between primes in short intervals and polynomial phases, Proposition 2.2 and proof of Theorem 1.3, Section 4 | No quantitative approximation by a logarithmic twist found |

## Lean inventory

All imports use Lean v4.38.0-rc2 and Mathlib 3b556f815b. Pins below
are from after-young/lake-manifest.json. Its compatibility patches
move the packages marked old from Lean v4.33.1 and Mathlib 0df444a360.
The following are the reusable parts of the tree. I found no proof of
T 1.1 or any complete numbered T lemma in Sections 3 through 7 there.

| Project and revision | File and declarations | Coverage |
| --- | --- | --- |
| after-Young | Review/Lemma1/Cube.lean, vtx_zero, vtx_single, cube_lift, Transfer.lean, gZ, Tera.lean, normI, siegelModel | Exact integer normalization and finite group bridge |
| after-Young | Review/Lemma1/Siegel.lean, zeta_ne_zero_near_one, Slots.lean, cramer_le, FD/Final.lean, transferHyp_of_tera | Pole case, elementary bounds, existing consumer |
| GRH cd18123470 | src/Main.lean, LFunction_ne_zero_of_half_lt_re | Excludes the T Section 1 exceptional case at a sufficiently small absolute constant, together with the zeta lemma |
| Mathlib 3b556f815b | NumberTheory/ArithmeticFunction/VonMangoldt.lean, ArithmeticFunction.vonMangoldt_le_log, vonMangoldt_mul_zeta, moebius_mul_log_eq_vonMangoldt | T (6.5) and convolution identities. No interval Gowers API found |
| TauCeti 234714a1a4 | NumberTheory/Divisors.lean, Nat.card_divisors_mul_le, NumberTheory/ArithmeticFunction/DivisorBounds.lean, ArithmeticFunction.sum_Ioc_card_divisors_pow_div_le_one_add_log_pow | Used for the second and fourth moments at T (6.27) |
| TauCeti 234714a1a4 | Combinatorics/Additive/GowersNorm/DiscreteCube.lean, conjPow and shift, BoxNorm.lean, boxInner_const_eq_integral_norm_sq, boxNorm_pow_eq_re_boxInner | Measure box norms. No integer mixed sum inequality at this pin |
| [TauCeti upstream](https://github.com/TauCetiProject/TauCeti) 77364cc14b, same Lean and Mathlib | Same directory, CauchySchwarz.lean, norm_boxInner_le, Directional.lean, norm_dirBoxInner_le and dirBoxNorm_add_le, Cubes.lean, Finset.mem_cubes | Requires a measure and change of variables, or a finite cyclic lift. The directional shifts are differences of independent samples. The pin predates these files |
| TauCeti 234714a1a4 | Combinatorics/Additive/Fourier/Bogolyubov.lean, Finset.exists_bohr_subset_add_sub | Qualitative ingredient for LSS Appendix A, with the weaker density dependence described above |
| Mathlib 3b556f815b | NumberTheory/DirichletCharacter/Orthogonality.lean, DirichletCharacter.sum_char_inv_mul_char_eq, NumberTheory/AbelSummation.lean, sum_mul_eq_sub_sub_integral_mul | M Lemmas 3.8 and 3.9(i) |
| TauCeti 234714a1a4 | NumberTheory/ArithmeticDirichletSeries/Perron/Formula.lean, TauCeti.norm_truncatedPerron_LSeries_sub_sum_le | Truncation with a sum of absolute errors, away from support at the cutoff, for M Lemma 3.8 |
| TauCeti 234714a1a4 | NumberTheory/ExponentialSum/IteratedVanDerCorput.lean, TauCeti.norm_intervalExpSum_div_le_fwdDiffList, KusminLandau.lean, TauCeti.norm_intervalExpSum_le_cot_of_monotoneOn_fwdDiff | Iterated finite differences and the first difference test for M (3.20) |
| Mathlib 3b556f815b | Combinatorics/Additive/RuzsaCovering.lean, Finset.ruzsa_covering_add | Finite additive covering lemma for L Lemma 3.3 |
| TauCeti 234714a1a4 | NumberTheory/GeometryOfNumbers/MinkowskiSecond.lean, ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume and ZLattice.two_pow_div_factorial_mul_covolume_le_prod_successiveMin_mul_measureReal | The two inequalities in L Theorem 6 |
| TauCeti 234714a1a4 | Algebra/Lie/BCHGroup.lean, TauCeti.BCHGroup.exp and TauCeti.bch_assoc, Algebra/Lie/Basis/StructureConst.lean, Module.Basis.lieStructureConst | Algebraic BCH product and structure constants. No lattice or Malcev metric interface in these files |
| goldbach-proofs 79306879f3 | Conjectures/QuadraticPrimes/LeventGrhRootProgressions.lean, Goldbach.uniform_smoothed_dirichlet_estimate and GoldbachProgression.progressionBound_of_smoothedTwistedBound | Unmodified import built at the port pin. See [source and licence](primes-inputs.md) |
| TauCeti 234714a1a4 | Algebra/Lie/Filtration/AdaptedBasis.lean, LieFiltration.IsAdapted.isNesting, Algebra/Lie/Basis/Nesting.lean, Module.Basis.IsNesting.isNilpotent | Pieces of T Definition 3.1, no quantitative nilmanifold theory found |
| TauCeti 234714a1a4 | NumberTheory/LFunctions/Zeros/ZeroFreeRegion/LandauPage.lean, exists_min_lt_one_sub_div_log_of_real_zeros, PairUniqueness.lean, exists_isExceptionalPair_subsingleton | Related uniqueness, bypassed by GRH |
| TauCeti 234714a1a4 | NumberTheory/Mertens/Basic.lean, exists_abs_prod_primesLE_one_sub_inv_inv_sub_exp_mul_log_le, NumberTheory/LFunctions/Zeros/Counting/Linnik.lean, exists_pos_sum_mul_le_linnik_relative_of_cumulative_le | Mertens bound for T 6.1. The latter assumes a counting bound and does not prove TZ (2.1) |
| BombieriVinogradov 7a1748306e (old) | Proof/VaughanIdentity/Main.lean, VaughanIdentity.vaughanIdentity, after-Young WithBV/Siegel.lean, Young.Analytic.siegelZeroFree | Vaughan decomposition and Siegel. Neither the Heath-Brown decomposition nor nilsequence Type II inverse theorem |
| after-Young | FM/Bonf.lean, Young.FM.Bonf.sieve_main, FM/Count1.lean, convex_count, FM/Model4.lean, model_explicit | Reusable finite sieve. The application is specific to eighteen forms, with a different region |
| PrimeNumberTheoremAnd 0f15a38c61, leancert 621a43d7cf, Robin1984 bfa72aec0c (old) | Searched Lean declarations and files | No additional proof of a missing node identified |

I checked [Prove2Me](https://prove2.me/) and the local Theorems,
Solutions, Definitions and references. The local statements concern
locally convex spaces. The public search API requested authentication,
so I used only public pages and indexed results. I found no matching
proof. [teorth/pfr](https://github.com/teorth/pfr), PFR/Main.lean,
concerns small doubling. It does not give the integer inverse theorem
LSS 1.2. Searches for Lean proofs of nilsequence estimates, Heath-Brown,
Type II and zero density did not identify a replacement.

## Checked reductions

The following declarations give the route through the local files.
Names without a namespace here are in `Teravainen`. All source in
this directory and in the two sibling projects uses the port pin.

| Node | Local proof and imports |
| --- | --- |
| T Section 1, exceptional term | NoZero.lean, `no_zero`, `siegel_eq`, `norm_diff_eq`. Take the absolute level (log 2)/4 so a zero would have real part at least 3/4. For the principal primitive character use modulus one and handle the pole separately. |
| T Section 1, interval norm | Cubes.lean, `mem_cubes`, `gZ_real`, `norm_eq`, Count.lean, `cubes_lower`, `seg_lower`, Bounds.lean, `norm_iff`. The denominator is the count of integer cubes before taking roots. |
| T p. 52, mixed sums | Faces.lean, `mix_reflect`, `energy_nonneg`, `mix_le` and `energy_sum`. Splitting a direction gives two face sums. The real inequality 2ab <= a^2+b^2 replaces a mixed term by two reflections. Iteration gives the common diagonal bound. |
| T Lemma 6.2 (6.7), q = 1 | [TeraSieve](../tera-sieve/README.md), `Sieve.local_estimate`, `Sieve.untwisted`, `mixedModels`. The last proves `MixedModels` with no assumptions. The interval count is exact and the main term is independent of the choices at the vertices. |
| T Lemma 6.4 (6.14) | Bounds.lean, `cancel` and `model_comparison`, Large.lean, `compare_models`. The product of signs sums to zero. The remaining error after the root is bounded by a constant times w^(-2^(-k-2)). |
| T Theorem 1.1, pp. 51 to 52 | Labels.lean, `partition`, `labels_card`. There are at most B^(k+1) (2k+3)^(2^k) feasible labels. Blocks.lean, `norm_blocks`, loses a constant depending only on k. Lengths.lean, `choose_blocks`, uses d = min(e/2,1/32), B = floor(H/X^(5/8+2d)), L = H/B. Equal real lengths avoid any leftover interval. |
| T Theorem 1.1, quantifiers | Large.lean, `short_range`, `large_range`, Uniformity.lean, `bounded_range`, `uniform_at`, `theorem11`. Bounded X uses a primorial majorant and the von Mangoldt logarithm bound. The original order of the existential constants is preserved. |
| After-Young, fixed order | Forms.lean, `weak17` applies the port's `sigma_final`, with the correction zero by `siegel_eq`. Transfer.lean, `transfer17` uses `Young.FD.transfer_at` with gap 1/2. Teravainen.lean, `width17` and all four headline theorems, use the port's proved Khale theorem. |
| T Definitions 3.1 to 3.7, 3.11 | Malcev.lean, Metric.lean, Factor.lean. Global exponential coordinates, second-kind coordinates, a lattice, filtration, polynomial sequences and the quotient metric of LSS Definition 3.4. `Malcev.Sequence.translate` and `Malcev.Sequence.constant` justify the translation and step zero conventions. |
| T (7.12) to (7.13) | `Malcev.Observable.displacement`, `Malcev.Split.approx`, bridge/TeravainenBridge/Geometry.lean, `Malcev.frozen`. They prove the freezing estimate from `RationalTranslate`. `Smooth.displacement` sums the increments from T Definition 3.7 using Mathlib `dist_le_range_sum_dist`. |
| M Lemma 2.16, T (6.27) | Identity.lean, `Identity.mangoldt` and `Identity.mobius`. Both identities hold for n < (Z+1)^L. Dyadic.lean, `dyadic_mangoldt` splits factors into the singleton at 1 and (2^a,2^(a+1)]. Packets.lean, `identity`, `count_and_mass` take L = 10 and Z = floor((3X)^(1/10)), bounding the count and total coefficient mass by (log X)^41 for large X. |
| M Lemma 2.20(i) and (ii) at theta = 5/8 | Partition.lean, `Identity.two` and `Identity.three`. Greedy subsets give the dyadic support and the partition before T (6.28). |
| M Lemma 4.3(i) to (iii), T (6.27) | In bridge/TeravainenBridge, Factors.lean and Packets.lean remove factors supported at 1 and separate zero products. Products.lean and Ranges.lean prove the support bounds. Variation.lean and Grouping.lean give `Blocks.variation_bound` and `Blocks.component`. Classification.lean proves `classify` and `heathBrown`. |
| Moment bounds used in T Lemma 6.6, p. 37 | Divisors.lean, `small_divisor` and `short_divisors`. Majorant.lean, `Blocks.power_bound` and `Blocks.prefix`. Moments.lean, `moments`, `classification` and `expansion_at` prove `HeathBrown e` for every positive e. This replaces the application of M Lemma 2.17. |
| T Lemma 6.6, arithmetic selection | TeraPrimes.Types proves the truncated model is Type I. TeraPrimes.Components, `decompose`, `select_component` give (6.22) to (6.24) and (7.6). |
| T Proposition 6.8 and Lemma 6.1 | TeraPrimes.Major, `major` and TeraPrimes.Model, `trunc_bound` for the maximal cutoff. For N integers the bounds are N/w on progressions and N/w^2 for truncation. The former suffices on all subprogressions, including nonunit residue classes. |
| T Lemma 3.9 and (7.17) to (7.24) | TeraPrimes.Intervals, `cyclicNorm_eq`, Scales, `rounding`, Inverse, `inverse`, `detect_of_large_norm`, `cutoff_of_quiet`. These prove the normalization, rescaling and translation from the inverse theorem. |
| T Lemma 6.7 and (7.9) to (7.11) | TeraPrimes.Twist, `exclude_high`, Variation, `partial_summation`, `twist_variation`. The short progression case follows from the second moment, the long case uses the high frequency input. |
| T Proposition 7.1 | TeraPrimes.Dyadic, `dyadic_split`, Estimates, `abelian_reduction`, Descent, `vertical_factor` and `step`. The chosen Type II component either gives a lower step or reduces to a twist. Partial summation and `major` eliminate the small twists. Partition and Freeze turn (7.13) into a correlation on a subprogression. |
| T Proposition 7.2 | TeraPrimes.Plain, `base`, Descent, `uniform`, `from_major_at`, `from_major` and TeraPrimes.lean, `maximalCutoff`. Induction on step chooses a smaller positive exponent for each preceding correlation. The last correlation is constant, so the estimate on progressions suffices. |

The [sieve report](../tera-sieve/README.md) and
[prime estimates](primes-inputs.md) give the supporting estimates, the
sources of external imports and the parameter conventions.

## Coefficient moments

A short divisor argument suffices here because an interval of N integers
contains only positive n <= N^2 once X is large. This follows from
n <= 3X and N >= X^(5/8+e). Write tau for the divisor count. Take the
largest divisor a of n with a <= N. If a = n use d = a. Otherwise write
n = apb for a prime p dividing n/a. Since ap > N, we have b <= N.
The inequality tau(n) <= 2 tau(a) tau(b) gives a divisor d <= N with
tau(n) <= 2 tau(d)^2. Sum over all such d. The number of multiples
of d in the interval is at most 2N/d by `TeraPrimes.slice_count`.
TauCeti's harmonic divisor bound now gives, for Z >= max(1,N),

    sum_{n in I} tau(n)^r <= N 2^(r+1) (1 + log Z)^(2^(2r)).

For Z = 3 * 2^20 * X, there are at most twenty factors in any product.
The square or fourth power of each subproduct is bounded on its support
by ((1 + log Z) tau(n))^80. The prefix estimates use the harmonic bound
directly, with the sum cut off at Z by support. The interval estimate
uses the displayed inequality. The exponent of log X obtained in
`costs` is very large but absolute, which is all that `HeathBrown`
requires. This argument does not prove the general Shiu estimate.

## Remaining estimates

The rows are the fields of `TeravainenBridge.Estimates k e`, in order.
Unqualified prime estimates below use the concrete space
`Teravainen.Malcev.data`. These are specializations or consequences
of the cited results. The unit bounds, restrictions on windows and
choice of complexity parameters are in the Lean definitions. Passing
from the published Lie group conventions to the global exponential
coordinates in Malcev.lean is part of the missing proofs.

| Lean name | Source and version | Statement needed |
| --- | --- | --- |
| [TeraPrimes.LSS](../tera-primes/TeraPrimes/Inverse.lean) | Leng, Sah and Sawhney, arXiv:2402.17994v3, Theorem 1.2 and Section 1 | Inverse theorem of degree k minus one for the cyclic norm after zero extension |
| [TeraPrimes.VerticalReduction](../tera-primes/TeraPrimes/Nil.lean) | Teravainen, arXiv:2610.03707v2, Lemma 3.10 and (7.2) to (7.3) | A lower step correlation or a bounded vertical nilcharacter of nonzero frequency |
| [Teravainen.Malcev.RationalTranslate](bridge/TeravainenBridge/Geometry.lean) | Teravainen, arXiv:2610.03707v2, proof of Proposition 7.1, (7.13), pp. 48 to 49, Leng, arXiv:2312.10772v5, Lemmas B.3, B.4, B.6, B.9, B.12, B.13(iii), B.15 | Express the frozen rational translate on a lower step subgroup with controlled complexity |
| [TeraPrimes.HighFrequency](../tera-primes/TeraPrimes/Twist.lean) | Teravainen, arXiv:2610.03707v2, proof of Lemma 6.6, (6.25) to (6.31), Lemma 6.5, Matomaki et al., arXiv:2204.03754v4, Lemma 3.5(ii) | Cancellation of a balanced product with a sufficiently large logarithmic twist |
| [TeraPrimes.TypeIInverse](../tera-primes/TeraPrimes/Estimates.lean) | Teravainen, arXiv:2610.03707v2, Proposition 4.3, (4.16) to (4.19) | Length alternative or lower step factorization for a Type I sum |
| [TeraPrimes.TypeI2Inverse](../tera-primes/TeraPrimes/Estimates.lean) | Teravainen, arXiv:2610.03707v2, Proposition 4.5, (4.31) to (4.34) | Corresponding alternative with two factors of bounded variation |
| [TeraPrimes.Nonabelian](../tera-primes/TeraPrimes/Estimates.lean) | Teravainen, arXiv:2610.03707v2, Proposition 5.2, (5.12) and (5.13) | Nonabelian Type II inverse estimate after dyadic division |
| [TeraPrimes.Abelian](../tera-primes/TeraPrimes/Estimates.lean) | Matomaki et al., arXiv:2204.03754v4, Theorem 4.2(iii), Teravainen, arXiv:2610.03707v2, (6.37) and p. 46 | For a step one correlation, a length alternative or bounded variation against a logarithmic twist |

I found no proof of any complete row in the libraries searched.
`TeraPrimes.InputsAt` is intermediate. Its `FrozenTests` field follows
from `RationalTranslate`. Its `HeathBrown` field is proved outright for
e > 0. With the first field reserved for the inverse theorem, the last
seven rows and the proved progression estimate give `TeraPrimes.step`.
This proves `StepEstimate`, the part of T Proposition 7.1 needed here.
`TeraPrimes.uniform` and `TeraPrimes.cutoff_of_quiet` then use step
descent and the first row to prove the maximal cutoff estimate.
The record makes no assertion that the inputs are independent.

## Relation to the published statements

The following conventions apply throughout the eight rows. They specify
the statements still to be proved. In particular there is no Lean proof
yet that the papers' conclusions give the same quantitative bounds after
changing coordinates.

* `Efficient` asks for a fixed integer C >= 2 and lower bounds on X
  and t. It uses R = exp(t), B = exp(t^C), log X <= R and
  B <= exp((log X)^(1/10)). These are input and output bounds,
  respectively. At input size R, dimension is at most log R.
  In applying the papers one may take D = max(2,ceil(log R)).
  A loss R^(D^O(1)) and fixed powers of log X fit in B by increasing C.
  The choices may depend on the fixed parameters of each row.
  `Efficient.use` takes t = (log X)^(b/C) given 0 < b < 1/10.
  The bound on X is uniform in the admissible t. For the first three
  rows the underlying predicate does not depend on X.
* `Window` requires N consecutive integers in [X,3X] with
  X^(5/8+e) <= N <= X^(1-e), as in T (6.20). The left endpoint y
  in I = (y,y+N] is comparable with X, as in T (7.7). For the last
  four rows use y as the base point of the paper estimate. Factors
  of at most three change only the constants. The first three rows
  have no window restriction. Correlations on progressions in T
  Section 2 use a sum of magnitude at least N/R on some nonempty
  interval intersected with a residue class. The denominator is N,
  even on a much shorter progression.
* In place of an abstract Lie manifold, `Malcev.Space` specifies a
  group with global exponential coordinates, a smooth product, and
  an ordered product chart giving the lattice. The mixed derivative
  of the commutator specifies structure constants. The filtration
  has degree at most k-1 and the group has exact step s < k.
  `Polynomial` uses iterated differences. `Observable` uses the
  path and quotient distances of LSS Definition 3.4 and includes
  a unit bound. `Frequency` expresses a nonzero real linear
  functional on the one-dimensional last group, integral on its
  lattice. Its phase has the indicated Lipschitz bound for the
  ambient quotient distance. Compare T Definitions 3.1 to 3.7.
  `test_iff` and `vertical_iff` justify the auxiliary closures under
  shifts and smaller bounds for this choice of `NilData`.

Here is what changes in each row.

1. **LSS** uses only LSS Theorem 1.2 at degree k-1 and delta = 1/R.
   The cyclic group after zero extension has order (2k+2)(N+1),
   exceeding 2kN as in LSS Section 1. The input is a function on
   the integers bounded on [1,N]. Only its restriction is used.
   Conjugation can be absorbed into the observable. The conclusion
   is a correlation of size at least N/B with K times a unit test,
   for 0 < K <= B. This retains the cost of normalizing by the
   maximum of one and the sup norm, as in T Lemma 3.9.
2. **VerticalReduction** applies T Lemma 3.10 to the weight restricted
   to the same progression and divided by R. This gives rho = 1/R^2.
   The conclusion asks for the resulting sequence and correlation
   on that progression. It omits the quotient map and the formula
   for the zero Fourier coefficient in (3.6). The two alternatives
   keep the step drop or a nonzero vertical character.
3. **RationalTranslate** isolates the change of group in T (7.13).
   For any rational subgroup of lower step, polynomial h taking
   values there, x of distance at most U from the identity and y
   with y^r in the lattice for some 1 <= r <= U, it asks for a
   representation of F(x h(n) y) at lower step. Here U <= R.
   It does not assume a bound on the size of y. One can reduce y
   modulo the lattice on the right before conjugating, as in T
   pp. 48 to 49 and L Appendix B. No particular induced basis is
   requested. The displacement error and the arithmetic partition
   used with this statement are proved separately.
4. **HighFrequency** asks for the estimate in the proof of T Lemma
   6.6, (6.25) to (6.31), for every product satisfying `Balanced`.
   The lemma as stated gives it for the selected Type II terms.
   The proof uses the partition before (6.28), retained explicitly
   in `Balanced`. There are at most twenty factors in (L_i,U_i]
   with 1 <= L_i < U_i <= 2 L_i, at most one log and
   L_i <= (3X)^(1/10) for each Moebius factor. Factors at 1 have
   been removed. For Y the product of the L_i, X/2^20 <= Y <= 3X.
   Truncated dyadic blocks are allowed, as the long variable uses
   the arbitrary subinterval in T Lemma 6.5. The tested subinterval
   has length N1 >= N/R^4 and modulus at most R^4. The bound is
   N1/R^4 for B X/N <= |T| <= X^(k+1). Take A >= max(4,k+1)
   in (6.25). A fixed power of R in place of the paper's parameter
   meets (6.21), with C enlarged for the frequency threshold.
5. **TypeIInverse** uses T Proposition 4.3 for support up to
   U X^(5/8), 1 <= U <= R. As in T Definition 4.1, the coefficient
   satisfies the prefix second moment bound and the other factor
   has bounded variation on residue classes. Agreement is needed
   only on I. The progression supplies (4.16) at delta = 1/R.
   The frequency bound R suffices in place of M/delta with M = R.
   The length alternative becomes N <= B X^(5/8).
6. **TypeI2Inverse** uses the same conventions for T Proposition
   4.5. Both factors of bounded variation use the same modulus.
   The support bound is U X^(7/16), so the exponent in (4.33)
   is 1/3 + (2/3)(7/16) = 5/8.
7. **Nonabelian** is T Proposition 5.2 with degree k-1 and s >= 2.
   The first variable lies in (A,2A] and in
   [X^(3/8)/U, U X^(5/8)]. A nonzero correlation forces
   max(A,X/A) <= 2R X^(5/8), giving the same length alternative.
   In rows 5 to 7 the output `Factored` allows another realization
   of the same sequence. `Split` retains polynomial factors,
   rationality, the smaller step, the period modulo the lattice
   and the smoothness on I. It omits the additional conclusion
   about the complexity of a specified induced basis. Row 3
   supplies the lower step representation when it is needed.
8. **Abelian** uses the step one case on T p. 46. The observable
   is a constant of modulus at most one times a polynomial phase.
   A nonzero correlation permits division by this constant. Apply
   M Theorem 4.2(iii) with delta = 1/(2R) to allow the strict
   logarithmic restriction. The fourth moment implies M's second
   moment by Cauchy-Schwarz. The bound for |T| is weakened to
   X^(k+1). Restore the constant in the variation estimate of
   T (6.37). `VariationOn` records the initial values and successive
   differences of F(n) n^(-iT) in classes modulo q <= B, with sum
   of absolute values at most B. The same length alternative as
   in rows 5 to 7 suffices.

## Reproduction

Build the [sibling port](../after-young/README.md#building-and-checking)
with its pinned dependencies. The following commands use that build for the three
projects. `prepare.sh` in tera-primes fetches the unmodified source
identified in [primes-inputs.md](primes-inputs.md) if absent.
The scripts check local files with warnings treated as errors.

```bash
cd teravainen
python3 use-port.py ../after-young
lake env bash check.sh
lake env bash ../tera-primes/check.sh
(cd bridge && lake env bash check.sh)
```

[BridgeAudit.lean](bridge/BridgeAudit.lean) displays the eight fields,
the theorem types and the axiom dependencies. The audit checks what
Lean used in each proof. It cannot discharge the arguments to those
theorems.

## Verification

The independent statement review found that the eight inputs
were consequences or special cases of the cited results. Rows 5, 6 and
7 are special cases with enlarged output bounds. Rows 1 to 4 and 8
are consequences. In particular, row 4 uses the proof for individual
products in T Lemma 6.6. Its existence statement alone is insufficient.
The level constant in the imported proposition is existential. The
witness in `NoZero.lean` rules out every exceptional pair using GRH.

The imported predicates and conclusions come from the sibling port.
Its original declarations retain their original hypotheses. The
reduction uses the namespaces `Teravainen` and `TeravainenBridge`.
The SHA256 of the external progression proof matched the digest in
`prepare.sh`.

All ten audit files passed. The 332 `#print axioms` commands cover 329
distinct declarations. The only axioms reported were `propext`,
`Classical.choice` and `Quot.sound`. The eight estimates remain
explicit mathematical hypotheses.
