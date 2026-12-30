# Untwisted Cramer sums on integer cubes

The mixed Cramer sum has a common main term because the local factors
agree up to the smallest cutoff. Above it, pairwise independence of
the vertex forms bounds the change in the product. The proof uses
the exact number of integer cubes, so the main term cancels directly
in the signed expansion in the surrounding proof.

This is the untwisted case of Teravainen, arXiv:2610.03707v2,
Lemma 6.2, equation (6.7). Import `TeraSieve` to use the following
declaration.

```lean
#check (Teravainen.mixedModels : Teravainen.MixedModels)
```

## Estimates

The finer statements in `Teravainen.Sieve` retain the exponential
error of arXiv:2610.03707v2, Lemma 6.2, equations (6.7) and (6.9).
Write M for the number of cubes with every vertex in the integer
interval (x,x+N]. Put L = (log X)^(1/10), m = 2^k. The proofs apply
for x >= 0, N >= X^(1/2+e) with e > 0, and X >= `start k (size k)`.
The threshold is independent of e.

* `local_estimate` allows an arbitrary real cutoff t(v) in [1,z] at
  each vertex, with z <= exp L. The sum differs from M times the
  product of the normalized local factors by at most
  M * sieveCost(k) * exp(-L^8).
* `untwisted` takes w <= t(v) <= z and w >= 1. Let B = `common k w`,
  the product up to w with all vertices active. Replacing the local
  product by B costs at most M * eulerCost(k) * B / w.
  `common_nonneg` and `common_bound` give 0 <= B <= exp(2 * 5^m).
* `equal_cutoffs` gives just the exponential error when t(v) = w
  everywhere. In `mixedModels` the witness is M * B because the
  interface uses sums. The bound follows from exp(-L^8) <= 1/w.

## Proof

`Region.lean` translates one residue class into another modulo d.
Add the least nonnegative representatives of the coordinate differences.
No vertex decreases and each increases by at most (k+1)d. For fixed
steps the largest vertex determines the base point. At most
(k+1)d * (2N)^k cubes can therefore cross the upper endpoint.
Averaging over classes and summing over an arbitrary set of classes
gives discrepancy at most d^(k+2) * (k+1) * (2N)^k.

`Brun.lean` combines the forbidden residues by `ZMod.prodEquivPi` and
applies the after-Young port's `Young.FM.Bonf.sieve_main`.
`Local.lean` constructs dual vectors from a step where a pair of
vertices differs. This works even at p = 2. The port's
`Young.FM.Family.ep_bound` then gives |beta_p - 1| <= 5^m / p^2.
`Models.lean` uses `Review.Lemma1.cramer_eq` to identify the weighted
sum. `Euler.lean` sums the inverse square bound above w.

`Depth.lean` uses K = floor(2 * L^8). At the stated threshold, the
factorial in the Bonferroni remainder pays for the normalization, which
is at most exp(mL). The accumulated residue error before the geometric
factor is bounded by N * exp(-L^8), since log X = L^10.
`Estimate.lean` uses `Teravainen.cubes_lower` to bound N^(k+1) in
terms of M.

## Build and audit

The proof was checked with Lean v4.38.0-rc2 and Mathlib
`3b556f815b813d7d43e156c4ffc2c07abb413ce0`. It imports
`Teravainen.Cubes` and `Teravainen.Count` from the sibling package
and `WithBV.FM.Model6` and `WithBV.Review.Lemma1.Slots` from the
port. No extra analytic hypothesis is needed.

Run the [reduction checks](../teravainen/plan.md#reproduction)
after building the port. The first script compiles each sieve module
with warnings as errors and runs [TeraSieveAudit.lean](TeraSieveAudit.lean).
All 57 checks report only `propext`, `Classical.choice` and `Quot.sound`.
