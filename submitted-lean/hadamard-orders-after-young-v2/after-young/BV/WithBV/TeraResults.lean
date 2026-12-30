/- Source: claude-young-review, TeraResults.lean. -/
import WithBV.AlmostResults
import WithBV.Review.Lemma1.Final
import BombieriVinogradov.Proof.SiegelWalfisz.Siegel.ZeroExclusion.Main

/-!
# The headlines with Lemma 1 from Teravainen's Theorem 1.1

`SiegelZeroFree` is discharged by the Bombieri-Vinogradov package's
Siegel theorem (`Young.Analytic.siegelZeroFree` has the same proof).
-/

open Filter Finset
open scoped Classical

namespace Review.Combined
open Almost Young Young.Results

theorem siegelZeroFree_proved : Review.Lemma1.SiegelZeroFree :=
  BombieriVinogradov.SiegelWalfisz.siegelZeroExclusion_nonprincipal

theorem width_of_tera (tera : Review.Lemma1.TeravainenThm11) (sh : Short) : IntermediateWidth :=
  Almost.intermediateWidth
    (replace_of (qpair Sieve.youngLemma51Two) (holder1 Sieve.youngLemma52One)
      (fourth_of (Review.Lemma1.forms18_of_weak
        (Review.Lemma1.lemma1_weak tera siegelZeroFree_proved)))) (model_of_short sh)

theorem six_doublings_of_tera (tera : Review.Lemma1.TeravainenThm11) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε * x :=
  (width_of_tera tera sh).six_doublings

theorem prime_targets_of_tera (tera : Review.Lemma1.TeravainenThm11) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  (width_of_tera tera sh).prime_targets

theorem primes_one_mod_64_of_tera (tera : Review.Lemma1.TeravainenThm11) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  (width_of_tera tera sh).primes_one_mod_64

end Review.Combined
