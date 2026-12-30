/- Source: claude-review-four, R4/Published.lean. -/
import WithBV.TeraResults
import WithBV.ShortKhale.Final

/-!
# H(64m) and the prime results from two published theorems

`six_doublings_two`, `prime_targets_two`, `primes_one_mod_64_two`: the three
almost.tex results from Teravainen's Theorem 1.1
(`Review.Lemma1.TeravainenThm11`, claude-young-review) and Khale's Theorem 1.1
(`ShortKhale.KhaleThm11`, claude-short-khale).

- `Forms18` from Teravainen by claude-young-review's `lemma1_weak` and
  `forms18_of_weak`, with Siegel's theorem discharged by claude-lean-analytic's
  `Young.Analytic.siegelZeroFree`.
- `Short` from Khale by claude-short-khale's `short_of_khaleThm11`.
- The rest is young-lean's `Review.Combined` chain (Young's Lemmas 5.1 and
  5.2, Siegel-Walfisz, the prime number theorem and `ThreeLogSmooth`, all
  proved there).
-/

open Filter Finset
open scoped Classical

namespace Review.Combined
open Almost Young Young.Results

theorem forms18_of_tera (hT : Review.Lemma1.TeravainenThm11) : Forms18 :=
  Review.Lemma1.forms18_of_weak (Review.Lemma1.lemma1_weak hT siegelZeroFree_proved)

theorem width_of_two (hT : Review.Lemma1.TeravainenThm11) (hK : ShortKhale.KhaleThm11) :
    IntermediateWidth :=
  width_of_tera hT (ShortKhale.short_of_khaleThm11 hK)

theorem six_doublings_two (hT : Review.Lemma1.TeravainenThm11) (hK : ShortKhale.KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε * x :=
  (width_of_two hT hK).six_doublings

theorem prime_targets_two (hT : Review.Lemma1.TeravainenThm11) (hK : ShortKhale.KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card:ℝ) ≤ ε*(x/Real.log x) :=
  (width_of_two hT hK).prime_targets

theorem primes_one_mod_64_two (hT : Review.Lemma1.TeravainenThm11)
    (hK : ShortKhale.KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤ ε*(progression x).card :=
  (width_of_two hT hK).primes_one_mod_64

end Review.Combined
