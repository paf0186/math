# Lean coverage of the identification results

This inventory follows each entry's README. The audits print the Lean
declarations or their axioms so that a reader can compare the actual
hypotheses with the text. A statement marked conditional has a Lean
proof with the named mathematical input as an explicit hypothesis.
The independent statement checks of the earlier versions predate
these extensions.

Each directory is its own Lake project. Audit names in the tables are
relative to that directory. The shared binary character construction
is in [Identification/Walsh.lean](Identification/Walsh.lean).
The masks project uses Mathlib's real Hadamard predicate.
The remaining identification projects use the rational sign and
Hadamard predicates from the deposited after-Young port. For sign
matrices the rational and real Gram equations agree. Probability
bounds and limits use real numbers.

## Fixed observation masks

The [paper appendix](masks/paper/main.tex) matches the numbered
statements to declarations in namespace `Masks`. The existing proofs
cover the original fixed-mask theorem in [the entry](masks/README.md).

| Claim | Status and declarations | Audit |
|---|---|---|
| Safety is determination by visible entries | Formal, `signed_gram_iff`, `safe_iff_visible` | Audit.lean |
| Volume weights and light row and column bases | Formal, `sum_volumeWeight_containing`, `exists_light_volume_basis`, `sparseRows`, `fixed_bases` | BasisAudit.lean, CountAudit.lean |
| Reconstruction, signed difference counts, complementary masks and lower bound | Formal, `reconstruct`, `difference_count`, `complementary_safe`, `fixed_square`, `U_lower` | CountAudit.lean, Audit.lean |
| Block trades and the obstruction to safety | Formal, `block_trade_of_hadamard`, `block_trade`, `packed_not_minSafe` | EmbedAudit.lean |
| Distinct column samples, degree bands and disjoint packings | Formal, `exists_commonRows`, `bandChoices`, `Degree.packing_of_band_bound`, `bandSummation` | PackAudit.lean, DegreeAudit.lean, BandAudit.lean |
| Affected rows and columns, support count and finite colouring | Formal, `distance_card_ge_order`, `visible_confinement`, `smallSupports_le_pow`, `exists_finite_visible_mask` | DistanceAudit.lean |
| Nearly full minimum distance and unique recovery with errors and erasures | Formal, `exists_visible_distance`, `unique_of_visible_distance` | DistanceAudit.lean |
| Universal lower bound and matching order of the upper bound at powers of two | Formal, `U_le_Umin`, `upper_of_packing`, `dyadic_packing_threshold`, `fixed_masks` | Audit.lean |

The [orders note](masks/orders.md) uses the original common-row
estimate, the tensor construction with one general Hadamard factor
and the minimum trade classification. The audited construction
assumes a Hadamard factor with a specified positive column. The
normalization, the packing estimate with the new scale and the
density calculation for orders congruent to four modulo eight
are on paper. The [visible distance proof](masks/distance.md)
uses the audited support count and the affected-row estimate of
Farrell, Hexagon 2612.11583, Section 3. The visible distance is the
number of changed cells outside the mask. The finite theorem
exports the area and separation guarantees. The paper also locates
the witness in the chosen square. The decoding assertion is
uniqueness whenever twice the error count plus the erasure count is
less than the lower bound on that distance.

## Listing near a sign square

The declarations below are in `ListRepair`. The
[construction](list-repair/README.md) uses one record for each
possible target. The algorithm enumerates the full finite record
space without knowing a target.

| Claim | Status and declarations | Audit |
|---|---|---|
| Cubic decomposition, remainder and rounding for small row and column loads | Formal, `cubicIdentity`, `remainingTerm_le`, `cubicRounding`, `localCoverage` | Audit.lean |
| Edited-cell sampling and simultaneous approximation | Formal, `estimateSum`, `exists_sample_twoSided`, `exists_cubic_record` | Audit.lean |
| Exact Hoeffding bound, union bound and real Euclidean energy estimate | Formal, `single_mgf`, `tuple_mgf`, `uniform_tail`, `cubic_tail`, `cubic_union`, `real_energy` | TailAudit.lean |
| Complete list for small products of loads with no erasure step | Formal, `cubicList_iff`, `cubicList_card`, `cubic_record_growth` | TailAudit.lean |
| Gram energy, witness signal and mass, size-biased row draws | Formal, `gramEnergy`, `scoreEnergy_rows`, `witnessSignal`, `witnessMass`, `row_witness_probability` | Audit.lean |
| Uniform inner draws, passing witnesses meeting both the load floor and true score threshold, false passes, quantiles and total load | Formal, `inner_record_tail`, `exists_passing_row_draws`, `quantileLoad_sum`, `exists_row_record` | Audit.lean |
| Both axes, predicted mask size and linear erasure budget | Formal, `predicted_size`, `finalMask_size`, `exists_preserving_record`, `acceptedRecord_budget` | Audit.lean |
| Logarithmic outer lengths, constant inner length, record count and erasure calls | Formal, `cubicLength_bound`, `rowLength_bound`, `innerLength_bound`, `sampleRecord_card`, `repairRecord_card_bound` | Audit.lean |
| Filtering and deduplication including zero edits and order one, empty list and nearest distance | Formal for any correct solver, `erasedProblem_completes_iff`, `mem_repairList_iff`, `repairList_empty_iff`, `repairList_nearest` | Audit.lean |
| Choice of solver, integer search bound for real radius and total solver step limits | Conditional on `PrescribedErasureListing`, `repairList_exists`, `repairList_real_radius`, `repairList_erasure_work` | Audit.lean |
| List size for a correct solver | Conditional on `PrescribedErasureListBound`, `repairList_card_bound` | Audit.lean |
| Exact list at real radius with an exhaustive finite solver | Formal, `exhaustive_correct`, `exhaustive_list` | SearchAudit.lean |
| Nested holes, dimension, pivots and partial row extensions | Formal, `erasedProblem_nested`, `Nested.differenceSpace_dim_le`, `Nested.exists_pivotCoordinates`, `Nested.rowTrials_card_le`, `Nested.differenceSpace_dim_drop`, `Nested.band_extension_card_le`, `Nested.band_refinement_card_le` | NestedAudit.lean |
| Nested completion count and exact list with quasipolynomial size | Formal, `Nested.sum_bandBudget_le`, `nested_completion_card_le`, `repairList_nested_card_bound`, `exhaustive_repairList_growth` | NestedAudit.lean |
| Raw solver output including repetitions and visits to sample, verification and comparison loops | Formal, `output_length_le`, `solver_length`, `sample_tasks_card`, `proposals_le`, `search_work_le` | SearchAudit.lean |
| One exponent for output and counted search work for n >= 2 at fixed C | Conditional only on `PrescribedErasureListing`, `Quasipolynomial.records`, `search_growth`, `listing_quasipolynomial` | SearchAudit.lean |
| Common denominators, integer comparisons and operand sizes for every record | Formal, `FractionBound.compare`, `gram_operand`, `prediction_operand`, `draw_operand`, `quantile_operand`, `load_operand`, `load_product`, `load_sum`, `mask_product`, `size_operand` | ArithmeticAudit.lean |
| Uniform bound for all supplied integer cutoffs up to Dn | Conditional only on `PrescribedErasureListing`, `listing_at_cutoff` | ArithmeticAudit.lean |
| Rectangular trades for every binary subspace | Formal, `annihilates_iff`, `subspace_diff`, `subspace_hadamard`, `subspace_distance`, `subspace_injective` | WalshAudit.lean |
| Fresh observations, probability of a tie or win and error on the exact repair list | Formal, `Fresh.pair_tie_or_beat_le`, `Fresh.fresh_failure_le`, `Fresh.fresh_failure_le_inv_sq`, `Fresh.exhaustive_fresh_failure_le_inv_sq` | FreshUpperAudit.lean |
| Walsh alternatives with noise, second moment and vanishing average success bound | Formal, `Fresh.sample_second_moment`, `Fresh.walsh_average_success_le`, `Fresh.walsh_success_bound_tendsto_zero` | FreshLowerAudit.lean |
| Walsh graph trade intersections and threshold for missing a trade without flips | Formal, `graphTrade_inter_card`, `graphMap_low_rank_card`, `clean_mean`, `clean_second_moment`, `clean_miss_tendsto_zero`, `clean_miss_tendsto_one` | CleanAudit.lean |
| Walsh centre and distinct graph trades at distance n | Formal, `graphTrade_hadamard`, `graphTrade_distance`, `graphTrade_injective`, `walsh_list_lower` | WalshAudit.lean |

The probability argument proves existence directly by a finite
exponential potential and a second moment estimate. A separate proof
gives the precise Hoeffding exponent in the exposition for a single entry and the
resulting simultaneous error bound. The inner search quantifies
over finite samples with repeated labels. The witness estimates
use quadratic forms directly.

The [nested completion proof](list-repair/nested.md) gives the
list and time bounds without a general erasure solver. Lean proves
the size bound with exponent 16 B^2 for nested holes, and exact
membership with a finite exhaustive solver. The direct search
and its bit cost, including failed trials, are on paper.
The conditional results above use the general machine and count
modelled on Hexagon 2612.04791, Section 5, Proposition 5.6 and
Theorem 5.5, respectively. Their definitions in `ListRepair/ErasureListing.lean`
specify the input and output encoding, step limit and count.
The algorithm takes the integer cutoff as input, so it need not
compute the floor of a multiple of an arbitrary real number.
Lean bounds the loop counts and operands in the rational tests.
The machine step limit covers the erasure calls. Converting the
remaining operations, including enumeration and duplicate removal,
to bit complexity is on paper. A machine proof would require
implementing those loops and their data structures.

The [fresh sample bounds](list-repair/fresh.md) concern a fixed
target in the list. The noisy lower bound is for estimation, the
clean lower bound for uniqueness among consistent candidates.
The noisy bound in Lean gives the existence of a family of
$2^{ab}$ Walsh neighbours for which it holds for every choice of
disjoint decision events. The paper proof uses the displayed graph
trades as witnesses. Conditioning on an independent random seed
gives the randomized version on paper. The clean upper limit excludes only
the graph trades in the displayed family.

## Recovery from products of rows

The [decoder](row-products/README.md) uses the observations, channel
and sparsity parameters, and an arbitrary fixed order of the row
labels. The declarations are in `RowProducts`
except for the shared Walsh identities in `Identification`.

| Claim | Status and declarations | Audit |
|---|---|---|
| Expansion, repeated rows, coefficient energy and threshold error | Formal, `coeff_repeated`, `triple_expansion`, `coeff_square_sum`, `threshold_bounds`, `sign_margin` | Audit.lean |
| Independent ternary channel, moments and omitted-column estimates | Formal, `cellLaw_atom`, `cellValue_mean`, `cellValue_second_moment`, `independent_cells`, `four_product_moments`, `estimate_expectation`, `estimate_error` | Audit.lean |
| Candidate count, greedy packing and the lower bound on the number of groups | Formal, `candidate_card`, `greedy_pack_properties`, `greedy_row_groups`, `selected_groups` | Audit.lean |
| Conditional score moments, independence and block votes with ties | Formal, `score_moments`, `independent_scores`, `selected_score_bounds`, `bad_block_probability`, `bad_majority_probability`, `blockVote_of_lower_median`, `fixed_column_failure` | Audit.lean |
| Conditioning, union bound and simultaneous labelled recovery | Formal, `column_indep_other`, `lift_column_bound`, `full_block_count`, `estimate_union`, `recovery_failure_bound`, `recovery_success_bound` | Audit.lean |
| Reuse of four-row sums and finite operation counts | Formal, `numerator_table`, `estimate_table`, `scan_correct`, `selection_scan`, `decoder_work_le` | WorkAudit.lean |
| Integer thresholds and block lengths for rational parameters, same vote and success bound | Formal, `Fractions.keep_iff`, `Fractions.width_eq`, `integer_decode_eq`, `integer_recovery_bound` | WorkAudit.lean |
| Intermediate integer magnitudes | Formal, `terms_bound`, `numerator_bound`, `comparison_bound`, `score_sum_bound`, `block_sum_bound` | WorkAudit.lean |
| Walsh, tensor and repeated triple examples | Formal, `walsh_triple`, `walsh_coeff`, `walsh_support`, `walsh_tensor_support`, `support_with_repeats` | ExamplesAudit.lean |
| Reflection, disjoint switches and support after successive rounds | Formal, `reflect_closed_column`, `mixed_support_bound`, `Round.orthogonal`, `Round.hadamard`, `switched_support` | Audit.lean, ExamplesAudit.lean |

The success theorem gives failure at most `3/n^2` when
`n p^4 rho^8 >= 65536 s^2 log n`. It applies to the finite product
measure of the actual observations. A zero block sum counts against
the correct sign in the error estimate. Building groups and voting
use a fixed order of the labels. The counted schedule assumes
indexed table reads and charges one decision per threshold test.
The final translation of these operation and operand bounds to bit
complexity remains on paper. The audit does not simulate a binary
machine or charge for allocation, lookup or the ordering of labels.

The proposed decoder using disjoint closed triples in
[row products](row-products/README.md) is an open question.

## Completion after loss of whole lines

The [entry](whole-lines/README.md) samples the missing sets uniformly
at fixed sizes, independently on the two axes. The declarations below
are in `WholeLines`. The normalized counts in `Draw.uniform` and
`both` give the probabilities for this experiment. The pivot search
uses the namespace `WholeLines.Oracle`. The independent deletion
calculation uses `WholeLines.Bernoulli`.

| Claim | Status and declarations | Audit |
|---|---|---|
| The rectangle determines both row spaces and forces the corner | Formal, `border_gram_from_rectangle`, `equal_border_spaces`, `corner_forced` | Audit.lean |
| Exhaustive full-rank completion search, pivot signs, basis changes and normalization | Formal, `gram_iff_hadamard`, `basis_iff`, `pivots_exist`, `recover_basis`, `search_iff`, `change_iff`, `positive_pivot`, `normalized_iff` | OracleAudit.lean |
| Full rank for rc less than n and simultaneous signed alignment | Formal, `border_independent`, `align_border`, `align_corner`, `unique_of_borders` | CompletionAudit.lean |
| Star resolution, frame square, centred row and star masses | Formal, `star_resolution`, `full_pair_frame`, `centered_pair_gram_square`, `centered_row_mass`, `centered_star_mass_le` | Audit.lean, GramAudit.lean |
| Fixed-size inclusion, Frobenius mean and removal of arbitrary columns | Formal, `subset_mean_inclusion`, `sampled_frobenius_mean`, `frame_energy`, `frame_injective`, `schur_of_mass` | GramAudit.lean, FrameAudit.lean |
| Subcritical uniqueness | Formal, `ambiguity_bound`, `subcritical_uniqueness` | FrameAudit.lean |
| Double mass, row remainder, signed cycle classes and off-diagonal mean | Formal, `sampled_double_mass_mean_le`, `sampled_remainder_sq_le`, `sampled_offdiag_cycle_decomp`, `sampled_offdiag_mean_le` | GramAudit.lean |
| Exceptional counts, overlaps and squared coupling | Formal, `triple_extension_count`, `sampled_exceptional_count_mean_le`, `sampled_exceptional_overlap_mean_le`, `sampled_coupling_mean_le` | GramAudit.lean |
| Spectral and kernel estimates with D_R <= d^2 and the additional kernel condition 0 <= e <= 1/2, finite failure bounds | Formal, `sampled_spectral_isolation`, `sampled_isolated_eigenvalue_lower_bound`, `sampled_kernel_residual`, `sampled_gram_failure_le`, `sampled_exceptional_intersection_failure_le` | GramAudit.lean |
| Squared sign relation, erased coordinates, large partner and small pair bounds | Formal, `square_error_zero`, `kernel_bound`, `large_residual`, `small_residual`, `residual_estimate` | ResidualAudit.lean |
| Uniform finite error estimates for the sampled Gram statistics | Formal, `defect_mean_rate`, `exception_mean_rate`, `control_rate`, `event_rate` | RateAudit.lean |
| Overlap probability, existence of a minority column and probability of losing it | Formal, `uniform_not_separated_le`, `exists_minority_column`, `both_not_witnesses_le` | EventsAudit.lean |
| Largest pair, tail estimate and exclusion of extra sign lines | Formal, `isolated_coefficients`, `only_original_sign_lines_of_small_residuals` | LargestAudit.lean |
| All sign lines including lost closed sets, disjointness and uniform error bound | Formal, `isolated_coefficients_or_closed`, `sign_line_classification`, `lost_closed_disjoint_of_separated`, `sign_line_classification_rate` | SignLinesAudit.lean |
| Canonical reflections and unique selection up to signed permutations | Formal, `graphBasis_orth`, `graphBasisRestr_mul_border`, `graphBasisRestr_relabel_iff`, `graphBasis_classification` | GraphBasisAudit.lean |
| Sign test for the canonical representatives | Formal, `graphBasis_signs_iff_no_graphEdge` | GraphBasisCornerAudit.lean |
| Compatibility of two half-lines and simultaneous sign test on the selected blocks | Formal, `corner_sign_iff_not_graphEdge`, `simultaneous_signs_iff_no_graphEdge` | GraphCornerAudit.lean |
| All completion classes, uniform failure bound and convergence to zero | Formal, `graphRepresentative_completion`, `graph_completion_classes`, `graph_completion_list`, `finite_graph_completion_law`, `graph_completion_law` | GraphListAudit.lean |
| Walsh determinant criterion, edge probabilities for independent plane parameters and their limit | Formal, `walsh_graphEdge_iff_det_ne_zero`, `walshMarkEvent_iff_graphEdge`, `walsh_mark_probability`, `walsh_mark_probability_tendsto` | WalshMarksAudit.lean |
| Walsh plane encodings, unique remainder, weighted count and unwanted hits | Formal, `plane_encoding_card`, `closedSets_union_iff`, `removalRemainder_unique`, `removal_encoding_card`, `removal_weighted_count`, `removal_bad_le` | WalshRemovalAudit.lean |
| Ordered incidence mass, falling factorial factors, remainder limits and vanishing overlap | Formal, `walsh_ordered_incidence_limit`, `walsh_insertion_factor_limit`, `walsh_remainder_avoidance_limit`, `walsh_remainder_error_limit`, `walsh_graph_overlap_limit` | WalshGraphLawAudit.lean |
| Minority parity obstruction with explicit tolerances | Formal, `pair_residual_bounds`, `largest_pair_balances`, `minority_residual_obstruction` | Audit.lean |
| A deleted closed quadruple gives an inequivalent switch | Formal, `switch_dot_bound`, `mismatch_bound`, `closed_ambiguous` | CompletionAudit.lean |
| Triple packing, count, avoidance at the falling-factorial mean | Formal, `closed_packing`, `packing_count`, `Draw.exact_avoidance`, `Draw.err_le`, `Draw.err_tendsto` | AvoidAudit.lean |
| Independent deletion, count recurrence and comparison with Poisson on every event | Formal, `hit_mass`, `joint_indep`, `joint_error`, `poisson_distance`, `spill_le`, `closed_poisson`, `closed_poisson_rate`, `poisson_rate_tendsto` | PoissonAudit.lean |
| Independent axes and comparison of uniqueness and avoidance | Formal, `both_independent`, `discrepancy_le`, `unique_add_discrepancy`, `finite_law` | LawAudit.lean |
| General uniform law, equivalence of events and limit without closed sets | Formal, `only_original_of_control`, `extra_line_rate`, `finite_completion_law`, `span_limit`, `completion_law`, `no_closed_completion_limit` | CriticalAudit.lean |
| Walsh count, absence of extra lines and explicit limit | Formal, `walsh_closed_count`, `walsh_prediction_limit`, `lines_of_triples`, `walsh_span`, `walsh_completion_limit` | AvoidAudit.lean, LawAudit.lean, FrameAudit.lean |

The avoidance proof samples labels with replacement and controls
collisions before passing to a uniform subset. It uses the uniqueness
of the fourth partner to bound simultaneous hits on intersecting
sets of positions. This proves the zero-count estimate directly.
The independent deletion proof instead compares the count directly
with Mathlib's Poisson measure. The error bound is uniform over
events and goes to zero for p at most K/x^3 with n = x^4.
Neither result needs the binomial sandwich in the exposition.

The intermediate `critical_law` in LawAudit.lean assumes `SpanLimit`
on each axis. Theorem `span_limit` in CriticalAudit.lean proves that
input, and `completion_law` has no geometric assumptions beyond the
Hadamard equations. For fixed K, write n = x^4 with x at least 12
and K+1. If r and c are at most Kx, `finite_completion_law` bounds
the discrepancy probability by `2 * spanConstant K / sqrt x`.
The error in the exponential approximation has the additional term
`2 * Draw.rateConst K / x`. Neither bound depends on the choice of H.

The [complete list](whole-lines/graph.md) uses the same residual
and rank estimates with closed quadruples allowed. Theorem
`sign_line_classification_rate` bounds the probability that the
description of all coefficient lines or disjointness fails on one
axis by `spanConstant K / sqrt x` under the same size hypotheses.
The corner audit tests adjacency by the row inner products on the
common submatrix. It takes the descriptions of the basis rows and
the occurrence of each selected quadruple as hypotheses.
The basis classification assumes rc less than n, disjoint lost
closed sets and the description of all sign lines on that border.
The class theorem uses these hypotheses on both axes, with the
original `Agrees` and `Equivalent` predicates. For every pair of
reference lines it gives a completion for each independent choice
and a unique choice for each completion up to equivalence. The
probability that this
fails is at most `2 * spanConstant K / sqrt x`.

The Walsh graph law gives the limiting mass of each ordered
incidence matrix with both vertex counts specified. Lean counts
only disjoint families and proves that the omitted overlap event
has probability tending to zero. Passing from these masses to
the distribution of the number of independent sets by truncation
is on paper. Listing the classes from the visible rectangle alone
in polynomial time remains open.

## Computational checks

The tables of small examples, seeded simulations, integer checks and
finite completion searches in the READMEs report script output.
They remain empirical checks. Certifying these outputs would
require the catalogue inputs, random draws and enumeration order
as well as verification of the programs. In particular, the specific
Hall examples and their completion counts are unaudited. The
full-rank criterion behind that search is in OracleAudit.lean.
