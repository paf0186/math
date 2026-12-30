import PrimesFinal
import FourFinal2
import WithBV.Published
import WithBV.KhaleResults
import WithBV.Four.FourPublished
import WithBV.Sharp.ReviewCutoff
import WithBV.Density
import WithBV.Final

/-! Type checks for the shared conclusions of 2612.09452, Appendix A.
Use natural endpoints for finite sets and real endpoints for D(x). -/

open Filter Finset ButsonTowers.ShortIntervalLengths
open Young Young.Results Young.Tuples Young.PrimesReview
open Review.Combined Review.Almost Review.Lemma1 ShortKhale
open scoped Classical

namespace Restore

variable {k n : Nat}

private def Almost64 : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    (((Icc 1 x).filter fun m => And (Odd m) (Not (H (64 * m)))).card : Real) <= e * x) atTop

example : TeravainenThm11 -> KhaleThm11 -> Almost64 := six_doublings_two
example : Lemma1AlmostFromTwo -> Short -> Almost64 := six_doublings_of_short
example : Lemma1AlmostFromTwo -> KhaleThm11 -> Almost64 := Headlines.Khale.six_doublings
example : ThreeLogSmooth k n -> AlmostTuples -> Almost64 := Headlines.six_doublings
example : ThreeLogSmooth k n -> AlmostTuples -> AlmostCounts := Tuples.almostCounts
example : AlmostCounts -> forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    (1 / 64 - e) * x <= (orders x).card) atTop := Almost.density_of_estimates

private def Primes4096 : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    ((((Icc 1 x).filter Nat.Prime).filter fun p => Not (H (4096 * p))).card : Real)
      <= e * (x / Real.log x)) atTop

private def Primes4 : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    let ps := ((Icc 1 x).filter Nat.Prime).filter fun p => Dvd.dvd 64 (p - 1)
    ((ps.filter fun p => Not (H (4 * p))).card : Real) <= e * ps.card) atTop

example : TeravainenThm11 -> KhaleThm11 -> Primes4096 := prime_targets_two
example : TeravainenThm11 -> KhaleThm11 -> Primes4 := primes_one_mod_64_two
example : Lemma1AlmostFromTwo -> Short -> Primes4096 := prime_targets_of_short
example : Lemma1AlmostFromTwo -> Short -> Primes4 := primes_one_mod_64_of_short
example : Lemma1AlmostFromTwo -> KhaleThm11 -> Primes4096 := Headlines.Khale.prime_targets
example : Lemma1AlmostFromTwo -> KhaleThm11 -> Primes4 := Headlines.Khale.primes_one_mod_64
example : ThreeLogSmooth k n -> AlmostWidth -> Primes4096 := prime_targets_closed
example : ThreeLogSmooth k n -> AlmostWidth -> Primes4 := primes_one_mod_64_closed
example : AlmostWidth -> Primes4096 := prime_targets_final
example : AlmostWidth -> Primes4 := primes_one_mod_64_final

private def Positive16 : Prop :=
  Exists fun d : Real => And (0 < d) (Filter.Eventually (fun x : Nat =>
    d * x <= ((Icc 1 x).filter fun m => And (Odd m) (H (16 * m))).card) atTop)

example : ThreeLogSmooth k n -> FourTuples -> Positive16 := Headlines.four_doublings
example : FourConstruction := fourConstruction

/-- Compression in 2612.09452, Section 5, gives the stated matrix width. -/
theorem fourMatrix (n d : Nat) (h : FourTuple n d) : R (4 * n) (4 * d) := by
  cases fourConstruction n d h with
  | intro A ha =>
    cases ha with
    | intro e he =>
      simpa only [show 2 * (2 * d) = 4 * d by ring] using R.half A e he

open Young.Review
example : ThreeLogSmooth k n -> Young.Review.Replace -> ClassMass -> SecondMoment ->
    Positive16 := four_doublings_class
example : ThreeLogSmooth k n -> Young.Review.Replace -> ClassMass -> FourLarge ->
    HolderSum -> Positive16 := four_doublings_parts
example : Young.Review.Replace -> ClassMass -> FourLarge -> Positive16 := four_doublings_52_final
example : FM.FormsHyp -> ShortFour -> Positive16 := four_doublings_final_two
example : FM.FormsHyp -> KhaleThm11 -> Positive16 := four_doublings_of_khale
example : TeravainenThm11 -> KhaleThm11 -> Positive16 := four_doublings_two_theorems

open ReviewCutoff Young.Explicit3

private def uniformAt (k : Nat) : Prop := forall x : Real, 1 <= x -> x / 2^k <= D x
private def cutoffAt (k : Nat) : Prop :=
  forall x : Real, (2 : Real)^((2 : Real)^((2 : Real)^k)) <= x -> x / 3264000000 < D x

example : BMORTheorem12 -> HelfgottMain -> And (uniformAt 1678) (cutoffAt 1769) :=
  Published.sharp
example : BMORTheorem12 -> HelfgottWeak -> And (uniformAt 1678) (cutoffAt 1769) :=
  Published.sharp_weak
example : BMORTheorem12 -> HelfgottMain -> uniformAt 29393 := uniform_of_published
example : BMORTheorem12 -> HelfgottMain -> cutoffAt 29996 := cutoff_of_published
example : Explicit.Products 6 := Six.six_products
example : ReviewMoments.MomentHyp := ReviewMoments.momentHyp

example : PositiveDensity := positiveDensity_six
example : ThreeLogSmooth 200 (2^3900) := Young.threeLogSmooth
example : 1 <= k -> AppendixA.FiveLogSmooth k n -> LinearForms -> SiegelWalfisz ->
    UniformBound CollisionBound -> PositiveDensity := A11.young_density
example : AppendixA.DrappeauShaoSquares -> LinearForms -> PositiveDensity :=
  Young.Analytic.young_density_DS

end Restore
