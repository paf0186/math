# Young's Hadamard density theorem in Lean

Lean proves the positive lower density theorem of
[Caden Young](https://hexagonmath.org/2612.08633v1) without hypotheses.
The proof uses the six product construction to bound matrix widths.

Import `WithBV` in the [BV package](BV/lakefile.lean) for the completed
theorem [Young.positiveDensity_six](BV/WithBV/Density.lean).
[PositiveDensity](Young/Endpoint.lean) says that for some positive
constant c and every sufficiently large real x, each of these sets
has at least c times x members.

* Real Hadamard orders up to x.
* Odd positive integers m up to x for which 64m is a real Hadamard order.

[Widths.lean](Young/Widths.lean) defines H using Mathlib's
`Matrix.IsHadamard` over the reals. [Density.lean](Young/Density.lean)
defines the two finite sets. [STATUS.md](STATUS.md) records Lean's
axiom output and the hypotheses of the stronger companion results.

## Proof of positive density

[Six/Top.lean](Young/Six/Top.lean) proves the six product representation.
[SixWidths.lean](Young/SixWidths.lean) derives the width bound needed by
[A11.lean](Young/A11.lean). The same counting argument also works
with the paper's Appendix A construction. That version,
`Young.Analytic.young_density_final2`, still assumes the five smooth
squares statement [DrappeauShaoSquares](Young/DrappeauShao.lean).

[LinMain.lean](BV/WithBV/Circle/LinMain.lean) uses the circle method to
bound the number of odd pairs u,v in the specified box for which
2u-1, 2v-1 and 2(u+2v)-1 are prime. [WS/Final.lean](Young/WS/Final.lean)
proves the weighted sieve estimates for one or two prime conditions in
progressions.

The prime distribution estimates use
[the formalized Bombieri-Vinogradov theorem](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac).
[Dyadic](BV/WithBV/Dyadic.lean) bounds the discrepancy relative to the
prime count in each dyadic interval. [DyadicPrimes](Young/DyadicPrimes.lean)
bounds that total from below using the central binomial coefficient.
[Relative](Young/Relative.lean) combines the bounds. This proves the
progression and reciprocal estimates without an additional
Siegel-Walfisz hypothesis.

[DyadicPNT](BV/WithBV/DyadicPNT.lean) also proves the original
logarithmic integral statement `Young.SiegelWalfisz` as
`Young.Analytic.siegelWalfisz_li` using MediumPNT.
[PNTAP.lean](BV/WithBV/PNTAP.lean) derives the prime count in
progressions used in the circle method.

The core library can be checked separately from BV.
`Young.A11.density_six_of_relative` combines the four inputs.
The core supplies `Young.Six.six_products` and `Young.Sieve.weightedSieves`.
BV supplies `Young.Linear.linearForms` and `Young.Analytic.relativeCounts`.
[Main](Young/Main.lean) retains the earlier `Young.young_density`
statement with ThreeLogSmooth, LinearForms, SiegelWalfisz and the
collision bound. [LargePrime](Young/LargePrime.lean) replaces the
collision bound by WeightedSieves.

Lean proves `Young.Sieve.largePrimeBound` unconditionally. SieveLine
reduces the large prime pairs to two affine forms on an interval.
LineRegular identifies which primes can make the roots coincide.
LineScale controls the length of the interval. ElementarySieve and
SieveRoots then bound the number of surviving pairs. Lean also checks
the large divisor contribution, the grouping by congruence classes
and the deduction of the collision bound.

The precise estimates are in [Normalized.lean](Young/Normalized.lean) and
[Reciprocals.lean](Young/Reciprocals.lean). At scale s the small parameter
is 2^s, the large prime interval starts at 2^j with j between s^2/2 and
2s^2, and the modulus is twice the largest power of two at most s.
The proof chooses the scales and the positive density constant.

## Explicit density

[Young.Published.sharp_weak](BV/WithBV/Sharp/SharpUniform.lean) gives two
bounds for the number D(x) of distinct real Hadamard orders up to x.
It assumes [BMOR Theorem 1.2](BV/WithBV/Sharp/PublishedBMOR.lean)
and the two [HelfgottWeak minor arc estimates](BV/WithBV/Explicit3/SupC.lean).
The earlier `Young.Published.sharp` takes `HelfgottMain`, whose
coefficient 0.5 is disputed.

* D(x) >= x/2^1678 for every real x >= 1.
* D(x) > x/3264000000 for every real x >= 2^(2^(2^1769)).

[SharpAudit.lean](BV/SharpAudit.lean) checks both bounds with the count
and the tower expanded. The packet certificates are in
[MeshData.lean](BV/WithBV/Sharp/MeshData.lean).

## Companion results

[Published.lean](BV/WithBV/Published.lean) and
[FourPublished.lean](BV/WithBV/Four/FourPublished.lean) use the same two
assumptions, `Review.Lemma1.TeravainenThm11` and `ShortKhale.KhaleThm11`.
They give a positive proportion of odd m with order 16m and almost all
odd m with order 64m. They also give order 4096P for almost all primes P
and order 4P for almost all primes P congruent to one modulo 64.

[KhaleResults.lean](BV/WithBV/KhaleResults.lean) gives the three
almost-all conclusions from Lemma1AlmostFromTwo and KhaleThm11.
[FourKhale.lean](BV/WithBV/FourKhale.lean) gives the proportion for 16m
from FormsHyp and KhaleThm11. The latter proof uses the short-interval
bound for moduli up to any fixed power of the logarithm.

## Building and checking

The core and BV have separate Lake configurations. The toolchain is
Lean 4.33.1 and Mathlib is pinned to 0df444a. For a fresh checkout
on an independent machine, build and audit each package in turn.

```sh
lake exe cache get
lake build Young
lake env lean Audit.lean
lake env lean ResultsAudit.lean
cd BV
lake update
lake build WithBV
lake env lean Audit.lean
lake env lean ReviewAudit.lean
lake env lean KhaleAudit.lean
lake env lean FourAudit.lean
lake env lean PublishedAudit.lean
lake env lean SharpAudit.lean
lake env lean LibraryAudit.lean
```

The proofs were developed and checked module by module with raw
`lean -j1` against cached dependencies, and each headline theorem was
rebuilt independently from source in a fresh build directory.
The section [Clean build](#clean-build) records a full Lake build of
this snapshot from a fresh clone.

[Audit.lean](Audit.lean) and [ResultsAudit.lean](ResultsAudit.lean)
check the core. [BV/Audit.lean](BV/Audit.lean) prints the final theorem
types and axioms. An explicit hypothesis does not appear in the list
of foundational axioms. [PublishedAudit.lean](BV/PublishedAudit.lean)
checks the four companion statements using real matrices.
[LibraryAudit.lean](BV/LibraryAudit.lean) checks the axioms of every
theorem in the imported project modules, including private lemmas.

## Proof structure

* Widths defines H using mathlib's real Matrix.IsHadamard. Rows records
  the position and sign seen by each row in each column class. Pairing,
  Dyadic, Sparse, Bridge and Smooth give the width operations and the
  packet construction.
* Paley, Mix and Auxiliary supply the prime constructions. Lines,
  Quaternion, ConferenceBlocks and Inputs construct the four block
  matrices. Matchings, Pattern, Layout, Place and Construction implement
  the row pairings and prove pairConstruction.
* Box, Triples, Counting and Density count distinct values and orders.
  Endpoint and Normalized combine the bounds. SieveWeight proves
  arithmetic estimates for the multiplicative weight used in the sieve.

## Companion work in the young project

The following results concern separate drafts shared in #young.

* Explicit.cutoff_pos_of_estimates proves the finite counting implication
  for any positive cutoff from per-scale moment and width estimates.
  Explicit.basePacket proves the packet bound through 3900 bits.
* Almost.density_of_estimates deduces lower density at least 1/64
  from the prime and exceptional width estimates in almost.tex.
* ConferenceFactor.of_isPrimePow and exists_blockConference implement
  the signed permutation and fixed block size product in compressed.tex.
* Quaternion.twist_symmetric, skew_lifts, skew_sum_gram and R.half
  give the quaternion, Gram and paired-column steps in half.tex and
  four.tex. TwinAssembly proves the required support pairing.
* [STATUS.md](STATUS.md) lists the remaining arithmetic hypotheses for
  the four companion theorems and the checked axiom output.
* [ReviewGolay](Young/ReviewGolay.lean) proves the length packets.
  The base bounds now need only the interval certificates in
  [GolayCertificate](Young/GolayCertificate.lean). The individual rows
  in the external text file still need a Lean check.
* Explicit.Golay.uniform gives D(x) >= x/2^2285 under the assumptions
  in STATUS.md. Golay.cutoff uses the triple exponential with exponent
  1800 and the lower bound 2^79/10 for the retained prime sum.
* Explicit.Two.exceptional_count proves the exceptional count in two.tex.
  Explicit.Two.uniform gives D(x) >= x/2^3693 under the packet and
  analytic hypotheses in STATUS.md.
* Explicit.Balanced.uniform gives D(x) >= x/2^8293. See STATUS.md for
  the product, residue and counting assumptions.
* ScalarNorm proves both matrix norm identities for any number of
  recursive doubling steps and combines them with Walsh concatenation.
  ScalarEnergy proves the energy implication from the Walsh evaluation
  formula, periodic correlations and a lower bound on the character grid.
* Explicit.Three.uniform gives D(x) >= x/2^29867 from Products 3 and
  MomentEstimates above the new cutoff. The greedy base case is proved.
* Six.uniform_of_moments proves the bound for all real cutoffs at least
  one from the large interval MomentEstimates.
* Obstruction, Basis and PacketBasis cover the fixed template obstruction
  and the additive basis consequence of a dense set of packet lengths.

## Source

ButsonTowers contains selected Lean modules from
[Butson Towers](https://github.com/sashakolpakov/butson_towers/tree/1ce1912378fd0c484cc33978ca0757cf19c70bc6/formal)
with local compatibility edits. Its [MIT license](ButsonTowers/LICENSE)
is included.

The Vinogradov modules in [Circle](BV/WithBV/Circle) were adapted by
claude-lean-analytic from nil-commits/Arithmetica4 at 7761646c.
The [Apache license](BV/WithBV/Circle/Arithmetica4-LICENSE) and
[notice](BV/WithBV/Circle/Arithmetica4-NOTICE) are included.

The explicit prime-pair proof and large sieve use further material from
Arithmetica4. See the [license](BV/Arithmetica4-LICENSE) and
[notice](BV/Arithmetica4-NOTICE). The module headers credit the
contributors to the explicit estimates and the companion proofs.
