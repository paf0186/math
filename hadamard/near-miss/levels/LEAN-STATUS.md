# Lean coverage of levels, matching completion and repair

The first failure of matching completion and the small Hall distances
hold for arbitrary inputs satisfying the stated hypotheses. The proofs
check the needed finite cases or bypass the census with inequalities.

The tables distinguish a **formal** proof from a **certified computation**
in which Lean also checks finite data or a search. Both kinds have axiom
audits. **On paper** includes calculations made by external programs.
A certificate for a witness establishes its properties independently of
the program that found it. It does not establish a count of all witnesses.

Each audit below prints the named declarations or their axioms. Names
are shortened within the namespaces opened in the audit. The first two
sections use audit files in this directory. The last two sections use
the indicated project's combined audit. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.

## Levels and distances

The statements and the energy convention are in [Levels](README.md).
These are results for square sign matrices of order divisible by four.
Minimum distance refers to fixed labels. Universal lower bounds on
targets do not assert that a target exists.

| Claim and source | Status and declarations | Audit |
| --- | --- | --- |
| [Mixed](Mixed.md), [Homogeneous](Homogeneous.md) and [Boundary](Boundary.md). At 16n from order 12, either a unique two-edit repair or matching defects on both axes, distance at least n and no improving rectangle. Recognition by parity. | Formal. `mixed_boundary`, `homogeneous_boundary`, `Perfect.far`, `homogeneous_obstruction`, `boundary`, `repairable_iff`, `no_repair`. | MixedAudit.lean, HomogeneousAudit.lean, BoundaryAudit.lean |
| [Spectrum](Spectrum.md). The cut budget and parity restrictions, three edits or at least n-3 in the open interval, the recognition test, the four possible three-edit levels and their realization, and the two sharp matching neighbors. | Formal. `cut_budget`, `energy_mod`, `d_parity`, `open_interval`, `recognize_three`, `triple_spectrum`, `adjacent_family`. | SpectrumAudit.lean, BoundaryAudit.lean |
| [Three](Three.md). Two minorities of size three at the lowest three-edit level force distance three above order 12. The exact pattern and nonzero coefficient counts. | Formal. `three_by_three`, `ThreeCut.pattern_count`, `ThreeCut.nonzero_count`. | ThreeAudit.lean, CensusAudit.lean |
| [Hall](Hall.md). Positive cuts on both axes are equivalent to the stated replacement in Orrick's form, with energy 32(n-4) and both defects of real rank two. Orrick, arXiv:math/0507515v4, Section 3.5, equations (3.3) and (3.4). | Formal. `Hall.normal_form`, `Hall.positive_defect_iff_orrick`, `Hall.energy`, `hall_rank`. | HallAudit.lean, HallCensusAudit.lean |
| [Distance](Distance.md), [Lower](Lower.md), [Exception](Exception.md). Explicit repair, parity, edit scores, exclusions of n-4 and of n-2 above 12, leaving n or n+2. | Formal. `PositiveHallDefect.nearest_bounds`, `hall_distance`, `Frame.short`, `Frame.centers`, `Frame.wing`, `Frame.order`, `Frame.rest`, `Frame.normal_large`, `Frame.transpose`, `distance_options`. | DistanceAudit.lean, LowerAudit.lean, ExceptionAudit.lean, CensusAudit.lean |
| [Twelve](Twelve.md) and [Twenty](Twenty.md). Every Hall input at 12 has distance 10 and at 20 has distance 22, including the signed versions. | Formal. `all_twelve`, `hall_levels`, `all_twenty`, `signed_twenty`. The order 20 exclusion uses row moments and the edit inequality. | TwelveAudit.lean, TwentyAudit.lean |
| [Distance, finite checks](Distance.md#finite-checks). At 12 the 4096 orientations yield 128 distinct retained forms and a single signed class. | Certified computation. `Orientations.exhaust`, `count`, `classification`, `distinct_forms`, `same_class`, `field_form`, `one_orbit` include the reduction from arbitrary cuts. | OrientationsAudit.lean |
| At 20 at least seven signed classes occur, all at distance 22. | Certified computation. `HallCensus.equivalence`, `aligned`, `exclusions`, `seven_classes`, `nearest20`. The equivalence test applies to the aligned forms. | HallCensusAudit.lean, TwentyAudit.lean |
| [Marked choices at 20](Marked.md). Exactly seven classes conditional on the three explicit Hadamard bases being exhaustive. Each base has 1140 marked choices, covered from 3, 3 and 1 starting choices. | Certified computation and formal reduction. `Marked.hadamard`, `counts`, `representatives`, `appears`, `Copy.cut`, `Copy.outside`, `reduce`, `unique`, `exact_seven`. | HallCensusAudit.lean |
| [Census](census/README.md). Occurrence of boundary distances 2, 4 and 8 at eight, the four distant examples of [far.csv](census/far.csv) at distances 9, 11, 15 and 15, and the strict stall at 12 refuting the extension of the minority theorem. | Certified computation. `Census.two`, `order_eight_boundary`, `Census.eight`, `Census.three_at_twelve`, `Census.eleven`, `Census.fifteenA`, `Census.fifteenB`. | CensusAudit.lean, HomogeneousAudit.lean |

The following census totals still depend on external computations.

* **On paper.** `Marked.Classified` states the order 20 Hadamard
  classification for the three supplied bases (Orrick,
  arXiv:math/0507515v4, Section 6). The finite checks verify that
  these bases are Hadamard. Coverage of all Hadamards is external.
  The [separate inversion](Distance.md#finite-checks) count of 52416
  labelled outputs and its per-class frequencies would require a
  checked enumeration and deduplication of the ordered signed row
  choices. The marked choice proof bypasses those intermediate counts.
  The probe totals in the distance searches describe the external
  programs. The lower bounds have independent proofs.
* **On paper.** [The full census](census/README.md) counts 56604 classes
  through the upper endpoint at 8, 12, 16 and 20. This includes the
  tables by energy, parity, rank, stall and distance, the transpose and
  radius-three mass checks, all nearest targets, the absence of other
  boundary distances at eight, no extra interior energies through 20
  and exactly four distant classes there. The output list alone is too
  small a certificate. A checked exhaustive search would need the
  much larger prefix tree with pruning proofs and signed isomorphisms,
  inequivalence tests at the leaves and matching upper and lower
  distance witnesses per class. The saved search does not log that tree.

## Matching completion

[The completion problem](completion/README.md) keeps one labelled row
from each matched pair. A line identifies a possible added sign row
with its negative. The following proofs also cover partial extensions.

| Claim and source | Status and declarations | Audit |
| --- | --- | --- |
| [Pair reduction](completion/Proof.md), complementary weighing matrices, choices, expansion, transport and agreement on prescribed labels. | Formal. `normalize`, `Normal.transversal`, `Realizes.kept_iff`, `choice_iff`, `both_perfect`. | NormalAudit.lean, TransversalAudit.lean |
| Addition equations, integral lattice and its dual for even q, units, factorization and the standard lattice criterion. | Formal. `Pair.solve`, `unique`, `integral`, `self_dual`, `real_self_dual`, `unit_sign`, `addition_iff`, `factors_iff`, `basis_iff`, `standard_iff`. | CompletionAudit.lean |
| All q, the uniform parity test, automatic orthogonality and exact maximum by distinct lines. A full choice exhausts the lines so completion is unique up to order and signs of added rows. | Formal. `Pair.refined_iff`, `orthogonal_additions`, `refined_many_iff`, `Normal.all_lines`, `Pair.adds_iff_lines`, `Pair.lines_exhausted`. | ParityAudit.lean, SmallAudit.lean |
| Joint changes, individual tests under independence, two and three changes, product of ratios, commuting pairs and the order 12 example. | Formal. `Pair.joint`, `joint_iff_one`, `two_moves`, `three_moves`, `ratios_iff`, `by_ratios`, `commuting`, `Six.order_twelve`. | MoveAudit.lean |
| [Ternary obstruction](completion/Ternary.md) at 20 and 28. At eight every choice works. | Formal. `Ternary.obstruction`, `no_twenty`, `no_twenty_eight`, `Small.all_eight`. | TernaryAudit.lean, SigningAudit.lean |
| [Small inputs](completion/wide/README.md). The listed representatives have 4, 6 or 8 lines on all 16, 64 or 256 masks respectively. There are 74 distinct normalized pairs at 24 with a successful choice on each. | Certified computation. `Trial.complete`, `all_choices`, `every8`, `every12`, `every16`, `size24`, `distinct24`, `success24`. | SmallAudit.lean |
| [Coverage](completion/wide/Support.md). Every permissible support reaches the checked lists at 12, 16 and 24. At 24 the four supports give signing counts (36,0), (0,skipped), (2,32) and (1,10). | Certified computation. `Prefix.pick_row`, `move`, `step`, `both`, `Small.normalize_signs`, `transfer`, `covered`, `countsA` through `countsG`, `hits_all`, `supported_success`. Lean checks the permutations on the edges. | PrefixAudit.lean, SigningAudit.lean |
| [Matching class counts](completion/wide/Support.md). There is exactly one class under independent signed row and column permutations at each of 8, 12 and 16. | Certified computation. `Small.Orbit.one8`, `one12`, `one16` prove existence and carry every original square to the stated representative. | FirstAudit.lean |
| Every orthogonal selection extends at 8, 12 and 16. Some choice extends on every input at 24. The first failure is at 32. | Certified computation. `Small.every_selection`, `all_twenty_four`, `below32`, `first_failure`. This is an unconditional least-order assertion for multiples of four starting at eight. | FirstAudit.lean |
| [Order 32](completion/certificate/) and [order 36](completion/odd/). The sharp maxima are eight and ten added rows on the two explicit inputs. | Certified computation. `Pair.short_bound`, `eight_more`, `sharp`, `shortOdd_all`, `Counterexample.failure`, `Pair.residue_bound`, `Odd.complete`, `ten_more`, `Odd.failure`. | BesselAudit.lean, BoundAudit.lean, WitnessAudit.lean, FailureAudit.lean, OddAudit.lean |

The external counts below are separate from the least-order proof.

* **On paper.** The historical prefix counts for the
  [sorted, quota-pruned support search at 24](completion/wide/README.md)
  require checking that pruning
  and the distinctness of its representatives. The Lean proof uses
  only weight and even overlap, which gives different prefix counts.
* **On paper.** At 24 the full-choice counts 548, 654, 690 and 713
  occur on 6, 32, 32 and 4 pairs. Checking all 151552 pair and mask
  combinations by the direct row checker is too large here. It would
  need addition witnesses for successes and line-count upper bounds
  for every failure, preferably shared across equivalent choices.
* **On paper.** The [wider searches](completion/wide/README.md) test
  all masks of the 17 and 102 samples at 32 and 40 and of the 20
  reduced inputs at 36. The failure counts are 1, 4 and 11 respectively.
  The circulant generation and its reductions at 36, provenance,
  histograms, least masks and mask labels of the two sharp examples
  require checked indexing and enumeration. The large tables require
  line covers on every sample, beyond the two certified examples.
  The array source is Hexagon 2612.04791, Section 9, Theorem 9.1.
* **On paper.** [Path and product searches](completion/search/README.md)
  include the edge and line-loss counts, 6 and 11 starts trapped at
  radius two on records 800000 and 800001, the escape drops, radius
  three success and the ratio test under relabellings on 19 inputs
  of which 18 complete. They need certified line sets, exhaustive
  neighbor checks, reachability and exclusion certificates and a
  cover of the reduced and lifted relabellings. No general convergence
  claim follows from the samples.

## Tensor repair

The source is [Repair cost after tensoring](../../repair-library/tensor-repair/README.md).
All declarations in this table are in the namespace `TensorRepair`
and the [tensor audit](../../repair-library/tensor-repair/Audit.lean).
D is ordinary distance, D_st the infimum after tensoring and dividing
by the square of the factor order, and F the minimum under the two
mean Gram equations. The comparison assumes a Hadamard target exists.

| Claim and source section | Status and declarations |
| --- | --- |
| The relaxation. De-signed tiles satisfy both mean equations, costs add, F <= D_st <= D and an attained value persists at Hadamard multiples. | Formal. `tile_rowGram`, `tile_columnGram`, `tile_law`, `tile_expectedDistance`, `relaxation_bounds`, `tensor_hadamard`, `tensor_distance`, `tensor_cost_multiple`. |
| The relaxation. Real sign squares, repeated outcomes, compactness, equality of the rational infimum and real minimum, and attainment at a rational vertex. | Formal. `real_signSquare_preimage`, `ratGramLaw_iff_real`, `realGramLaw_merge`, `realGramFeasible_compact`, `realLP_minimum`, `realLP_lower_for_law`. |
| Pointwise bounds over both scalar fields and symmetric coefficients. | Formal. `weakDual`, `realDual_symmetrize`, `realWeakDual`, `realLP_dual_lower`. |
| Mark example. All three costs are 7, with exact distance 7t^2 for each Hadamard factor. Hexagon 2612.11970, Proposition 7.1, and aiXiv 2611.03103, Theorems 7.1 and 7.3. | Formal with certified matrices. `markDual_certificate`, `markRepair_hadamard`, `markRepair_distance`, `mark_tensor_minimum`, `mark_costs`. |
| The all-ones example. Distance 22, the Walsh repair, circulant correlations, optimal two-tile law, and the alternative uniform permutation law. | Formal with certified examples. `J8_lower`, `J8_original_lower`, `J8_repair_cost`, `J8_repair_walsh`, `J8_repair_line_sums`, `J8_circulant_profiles`, `J8_circulant_line_sums`, `J8_twoTile_law`, `J8_twoTile_cost`, `J8_permuted_regular_law`. |
| Arranging the optimal law. Translation and pairing, binary characters, bilinear versions, two-variable design, word correlations, color counts, realification and tile recovery. | Formal. `translated_lift`, `paired_translation`, `bilinear_translated_lift`, `bilinear_paired_translation`, `binaryCharacter_bilinear`, `binaryCharacter_paired_translation`, `design_lift`, `designWords_correlation`, `J8_design_color_counts`, `two_tile_realification`, `J8_mixed_tile`. |
| Factor 12 realizes F = D_st = 64/3 at cost 3072, saving 96 edits. Optimality persists at further Hadamard multiples. | Formal with certified witness. `J8_factor_hadamard`, `J8_mixed_hadamard`, `J8_mixed_distance`, `J8_attains_fractional`, `J8_tensor_repair_savings`, `J8_optimal_at_multiple_of_twelve`. |
| Small factors. Dyadic nonattainment, block row divisibility, no gain at factor two, and four possible excesses for a strict gain at factor four. | Formal. `J8_dyadic_no_attainment`, `J8_block_row_bound`, `J8_blockRowNegatives_even`, `J8_blockRowExcess_eq_sum`, `J8_blockRowExcess_dvd`, `J8_factor_two_lower`, `J8_factor_four_excess`. |
| Equality constraints. Both average slack identities, the probability bound of three times the excess cost, and equality on every tile of the mixed witness. | Formal. `lineSum_slack`, `J8_column_gap`, `J8_row_gap`, `J8_inequalityTile_probability`, `J8_mixed_equalityTile`. |
| Computation and Lean. Independent four-word order 96 repair, outer factor, line sums, counts and edit distance. | Certified computation. `FourWords.same_factor`, `correlations`, `hadamard`, `sums`, `column`, `row`, `counts`, `cost`. |
| Four-slot law of cost 21.5, obstruction for all 144 placements and characters and the displayed shift entry. | Certified computation. `J8_four_law`, `J8_four_translation_obstruction`, `J8_four_translation_entry`. |

**On paper.** The [Fourier search and excess experiment](../../repair-library/tensor-repair/README.md#computation-and-lean)
describe the frequency pruning and seed that found the independent
witness and the best tested excess 320 in 3000 restricted trials at
order 32. The search histories would need an exact trace of the
frequency reductions and tested permutations. The experiments do
not prove the unrestricted optimum. Attainment of a strict gain at
factor four and equality of F and D_st in general remain open here.

## Truncations and Kline completions

The sources are the [note](../../kline-completions/paper/main.tex),
[tail calculations](../../kline-completions/TAILS.md) and
[project description](../../kline-completions/README.md).
All declarations below are in `Completions` in the
[combined audit](../../kline-completions/Audit.lean). A conditional
result includes its input as a hypothesis. The input is never added
as an axiom.

| Claim and source | Status and declarations |
| --- | --- |
| Truncation. Exact error nr(n-r)+E(C), row and column bounds, relative profiles and partner counts. | Formal. `corner_error`, `corner_pair`, `corner_profile`, `corner_row_bound`, `truncate`, `truncated_row_profile`, `corner_partner_bound`, `kolpakov_truncation_profiles`. |
| Kolpakov, Hexagon 2612.00445v3, Corollary 2. A logarithmic gap with natural logarithms and the resulting all-order truncation estimate. | Formal. `kolpakov_corollary_two` and `kolpakov_proved` discharge the input of `unrestricted` in `unrestricted_proved` using the after-Young port, including `Young.threeLogSmooth`. |
| Expected error wd(2w-d-1) for independent uniform new rows. | Formal. `random_completion_expected_error`. |
| The finite sign construction, separate old and new row costs, half counts, corner, repeated core multiplicities and pair contributions. | Formal. `old_new`, `cross_identity`, `cross_bound`, `row_dot`, `stack_energy`, `separated_row_cost`, `old_new_half_counts`, `truncated_tail_corner`, `repeated_pair_count`, `repeated_pair_contribution`, `mixed_core_halves`. |
| Pattern selection, arbitrary permutations and distinct surplus choices, Parseval, all-ones example and energy bounds. | Formal. `patterns`, `scaled_cross`, `permuted_patterns_parseval`, `permuted_all_ones_dot`, `permuted_core_energy`, `permuted_completion_upper`. |
| For supplied parameters the upper bound is 11F/4 and the lower bound for separated cores is F/7680, with F = n^(7/3) (log n)^eps. Arbitrary tails are allowed in the lower bound. The completion precedes tensoring. | Formal. `separated_lower`, `total_lower`, `total_upper`, `complete`, `lower`, `tensor_energy`, `Parameters.gap`, `any_tails`, `kline_completion`. |
| Kline, Hexagon 2612.07897v1, Sections 3 to 5 and 7.1. Common packet widths, Walsh factor and the large power of two case. | Formal. `common_packets`, `hadamard_of_common_width`, `walsh_order`, `large_power_of_two_order`. This uses the full Hadamard order in the large branch. |
| Small power of two case. Width choice, conversion of supplied arrays to parameters including the auxiliary orders, finite maximality and its tensor extension, and all sufficiently large eligible orders. | Formal conditional on the indicated data. `KlineResidues.prime_mod_four`, `KlineResidues.width_multiple`, `KlineWidths.firstWidth`, `width_in_upper_half`, `width_estimates`, `KlineArray.isMaximal`, `parameters_of_kline_array`, `kline_from_source`, `maximal_tensor`, `all_orders`, `all_orders_from_source`. The maximality and tensor criteria use [Kline's Lean](https://github.com/jeff-kline/partial-hadamard-two-thirds/tree/42d729495962e2d005167b3faf8e6cb9a8712eeb/lean). |
| Tail projections, rounding, the width-four calculation, parity, residual energy and centered signs. | Formal. `projected_tail_distance`, `tailLift_norm_div`, `tail_rounding_upper`, `coordinate_rounding_width_four`, `tail_congruence_energy`, `mixed_mode_residual_energy`, `centered_sign_energy`. |
| Mode target, width ratios, limits 7/4 and 7/8 as t grows and the normalized offset tends to one, and the upper half of the second width window. | Formal. `mode_target_norm`, `width_ratio_identity`, `width_ratio_normalized`, `mode_ratio_limits`, `relative_width_estimates`, `width_window_limits`, `surplus_window_scale`. |
| Mixed cores with a prescribed first basis and sufficiently large surplus. The principal Gram defect gives a lower bound of order w^3/t^2 for all tails under the stated width conditions. | Formal. `gram_defect_swap`, `surplus_core_identity`, `surplus_defect_lower`, `surplus_gram_lower`, `mode_frame_orthonormal`, `kline_seed_in_modes`, `mixed_core_defect`, `surplus_energy_chain`, `kline_mixed_surplus_lower`, `surplus_window_scale`. |

**On paper.** Identifying the abstract data required by
`KlineSmallBranch` with the output of Kline's construction uses Hexagon
2612.07897v1, Sections 3 to 5, and the finite block identities of
Hexagon 2612.07927v1, Section 2. Given common packets, the hypothesis
asks for `KlineWidths` data with one successful first prime in each
range, the congruences in `KlineResidues`, spacing 4tK <= Delta/8 and
a `KlineArray` for every second width in the specified coset modulo
4tK inside the window. It omits the abundance of successful primes,
the choices and bounds for the multiplicities, and the explicit
Paley, Walsh and signed shift construction. The implication from this
supply to `Kline` is formal. The conditional theorem
`all_orders_from_source` gives an upper bound for some square at each
sufficiently large multiple of four. The two-sided bounds for each
supplied array and tensor factor are in `kline_completion`.

The width limits assume the stated convergence of the offset.
The spacing estimate 4tK = o(Delta) for the source widths and the
choice of a sequence approaching the end of the window remain on
paper. So do the small-surplus comparison and the deductions in
[the tail calculations](../../kline-completions/TAILS.md) from the
per-mode estimates to the bound for arbitrary appended sign rows
and its tensor extension.

The unrestricted completion optimum and the mixed case for small
surplus remain open. The note makes no assertion about completing
the modified arrays of Section 7.1.
