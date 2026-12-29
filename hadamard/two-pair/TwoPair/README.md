# Lean proof guide

The common interface is [`Hyp h f`](Sequences.lean). It asks for four sign words on a finite abelian group, zero total autocorrelation off the identity and equal reversal masks within the two specified pairs. A reflection has the form $x\mapsto h-x$. The matrix output [`HasHadamard`](Construction.lean) uses Mathlib's integer `Matrix.IsHadamard`.

## Reproduce

In the directory containing `lakefile.toml` use the pinned Lean and Mathlib v4.35.0.

```sh
lake exe cache get $(sed -nE 's/^(public )?import (Mathlib\..*)/\2/p' TwoPair/*.lean | sort -u)
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose TwoPair
python3 TwoPair/check_tables.py
```

[Audit.lean](../Audit.lean) prints the main hypotheses, checks the theorem signatures and asks Lean which axioms they use. The proof uses no proof holes or native decision procedure. The independent table conversion accepts the original Schumer source ZIP as an optional argument. See [data provenance](data/README.md).

## Which result to inspect

All names are under `TwoPair`. Import the root [TwoPair.lean](../TwoPair.lean) to load the public results.

| Question | Endpoint |
|---|---|
| Do the two pairs suffice at orders $20m,28m$? | [`two_pair`, `cyclic`, `two_pair_iff`](../TwoPair.lean), [`example_strict`](Example.lean) |
| Is there a separation in one multiplier class? | [`multiplier_matched`](Sums.lean), [`Nineteen.no_common`, `Nineteen.exists_paired`, `Nineteen.no_triple`](Separation.lean) |
| Can the same two tables accept residual $-4$? | [`two_pair_border`, `bordered_gs`](TableBorder.lean), [both parities](BorderExample.lean) |
| Can one border just the defective axis after a product? | [`Border.axis_order`](Fold.lean), [`bordered_product`](ProductBorder.lean) |
| Which products are terminal? | [`compose_total`, `compose_complementary`, `product_order`](Product.lean), [`no_inherited_pair`](Reuse.lean), [`recenter_iff`, `Recovery.recovered`](Recovery.lean) |
| Can a common cut be recognized after independently reversing words? | [`reversible_iff`, `reversible_order`](Reversal.lean) |
| Is a rotated input strict at every shared centre? | [`Sparse.extend_four`, `Sparse.extend_axis`, `Sparse.extend_no_common`](StrictRotation.lean) |
| Do examples resist independent translations? | [`Separated.no_triple`, `agrees.axis`](Profiles.lean), [`Sparse.seed_robust`](TwentyFive.lean), [`Sparse.Robust.mul`](SparseProfiles.lean), [`Sparse.extend_separated`](RotationProfiles.lean), [`Sparse.resistant_with_power`](Resistant.lean) |
| Is there an unconditional family of actual matrices? | [`infinite_family`, `separated_arrays`](../TwoPair.lean) |
| What gives reusable inputs? | [`Sparse.Split.paired`](Sparse.lean), [`Sparse.Flat.mul`](Turyn.lean), [`Sparse.Supply.iterate`](Recursion.lean), [`Sparse.extend_paired`](Rotation.lean) |
| Can the recursion absorb arbitrary odd fourth powers? | [`Directions.flat_prime`](Eigen.lean), [`Sparse.Supply.fourth`, `Sparse.paired_fourth`, `Sparse.fourth_two_powers`](FourthPowers.lean) |
| Which other starting points are available? | [`Base.BS.paired`, `strict_power_input`](BaseInput.lean), [`Five.iff_balanced`, `Five.of_symmetric`](Five.lean) |
| Can the mod-8 search generate all paired labels? | [`Bin.mod8_iff`](ModEight.lean), [`Bin.reconstruct`, `Bin.build_mod8`](Labels.lean), [`Bin.Bezout.iff`](Param.lean), [`Bin.cubic_inverse`](Units.lean) |
| How many cyclic words survive modulo eight? | [`Bin.Spectrum.candidates_count`](Census.lean), [`labels_count`, `missed_count`](Counting.lean), [doubling orbits](Doubling.lean), [Fourier inversion](Fourier.lean) |
| What is exact about the filters? | [`Bin.Family.exact_iff`, `mod16_iff`](Lift.lean), [`direction`, `diag_unique`, `repeated_repair`](Repair.lean), [`silent`, `interpolate`, `read_bil`](Interpolation.lean) |

## Mathematical scope

The product in [Yang.lean](Yang.lean) uses the Lagrange identity in [Munemasa and Putri](https://arxiv.org/abs/1705.05062v4). The sparse recurrence in [Turyn.lean](Turyn.lean) uses two paired sums on one side and individual perfect functions on the other. The multiplier proof uses a square and a nonsquare subfield direction, related to Chen's construction reviewed by [Momihara and Xiang, §2](https://arxiv.org/abs/1905.08470v1). [Projection.lean](Projection.lean) and [LineSum.lean](LineSum.lean) derive the required autocorrelations without importing an existence theorem.

A stronger conclusion holds for the explicitly generated inputs in [Resistant.lean](Resistant.lean). At lengths $25\cdot 9^j a^4$ and $(2^{k+1}+1)25\cdot 9^j a^4$ with $a$ odd, **no three of their words** can share a reversal mask, even allowing an independent translation for each word. The key implication [`agrees.fibre`](Profiles.lean) uses products of signs over group fibres. No search through larger groups is involved.

The recursively generated groups are direct products and can be noncyclic. The solutions distinguish a shared centre from independent translations. Results about a particular substitution, multiplier, centre or restricted family use only the stated quantifiers. The formalization makes no claim about priority or previously open matrix orders.
