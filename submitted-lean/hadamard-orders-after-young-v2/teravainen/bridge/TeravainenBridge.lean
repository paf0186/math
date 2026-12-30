import Teravainen
import TeraPrimes
import TeravainenBridge.Geometry
import TeravainenBridge.Moments

/-! Teravainen, arXiv:2610.03707v2, Theorem 1.1 and the after-Young
applications, with the remaining analytic inputs made explicit. -/

open Filter Finset TeraPrimes Teravainen Young.Results
open scoped Classical
namespace TeravainenBridge

/-- The remaining estimates, each at one order and one length exponent.
See plan.md for the individual statements, versions and citations. -/
structure Estimates (k : Nat) (e : Real) : Prop where
  inverse : LSS Malcev.data k
  vertical : VerticalReduction Malcev.data k
  conjugation : Malcev.RationalTranslate k
  frequency : HighFrequency k e
  first : TypeIInverse Malcev.data k e
  second : TypeI2Inverse Malcev.data k e
  nonabelian : Nonabelian Malcev.data k e
  abelian : Abelian Malcev.data k e

theorem inputs {k : Nat} {e : Real} (he : 0 < e) (h : Estimates k e) : InputsAt Malcev.data k e :=
  InputsAt.mk h.inverse h.vertical (Malcev.frozen h.conjugation)
    (Identity.expansion_at he) h.frequency h.first h.second h.nonabelian h.abelian

theorem theorem11 (h : forall k, 2 <= k -> forall e, 0 < e -> e < 3/16 -> Estimates k e) :
    Review.Lemma1.TeravainenThm11 :=
  Teravainen.theorem11 (maximalCutoff Malcev.data (fun k hk e he he' => inputs he (h k hk e he he')))

/-- The two published inputs at the last stage are LSS Theorem 1.2 and
T Proposition 7.1. Step zero uses the proved progression estimate. -/
theorem cutoff_from_step (hi : LSS Malcev.data 17)
    (hs : StepEstimate Malcev.data 17 (1/64)) : CutoffAt 17 (1/32) := by
  refine cutoff_of_quiet (S := Malcev.data) (by norm_num) (by norm_num) (by norm_num) hi ?_
  rw [show (1/32 : Real)/2 = 1/64 by norm_num]
  exact TeraPrimes.uniform (by norm_num) hs major _ (by norm_num)

theorem cutoff17 (h : Estimates 17 (1/64)) : CutoffAt 17 (1/32) :=
  cutoff_from_step h.inverse (TeraPrimes.step (by norm_num) (inputs (by norm_num) h) major)

theorem four_doublings (h : Estimates 17 (1/64)) :
    exists d : Real, 0 < d /\
      Filter.Eventually (fun x : Nat => d * x <= (oddOrders16 x).card) atTop :=
  Teravainen.four_doublings (cutoff17 h)

theorem six_doublings (h : Estimates 17 (1/64)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      ((Young.oddMissing64 x).card : Real) <= eps * x) atTop :=
  Teravainen.six_doublings (cutoff17 h)

theorem prime_targets (h : Estimates 17 (1/64)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((Young.Results.primes x).filter fun p => Not (Young.H (4096*p))).card : Real) <=
        eps * (x / Real.log x)) atTop :=
  Teravainen.prime_targets (cutoff17 h)

theorem primes_one_mod_64 (h : Estimates 17 (1/64)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((progression x).filter fun p => Not (Young.H (4*p))).card : Real) <=
        eps * (progression x).card) atTop :=
  Teravainen.primes_one_mod_64 (cutoff17 h)

end TeravainenBridge
