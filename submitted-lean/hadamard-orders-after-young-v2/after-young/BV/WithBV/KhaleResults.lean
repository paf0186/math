import WithBV.AlmostResults
import WithBV.ShortKhale.Final

open Filter Finset
open scoped Classical

namespace Young.Headlines.Khale
open Young.Results _root_.Review.Almost _root_.Review.Combined ShortKhale

theorem intermediate (l1 : Lemma1AlmostFromTwo) (hK : KhaleThm11) : IntermediateWidth :=
  width_of_short l1 (short_of_khaleThm11 hK)

theorem six_doublings (l1 : Lemma1AlmostFromTwo) (hK : KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, ((oddMissing64 x).card : ℝ) ≤ ε * x :=
  (intermediate l1 hK).six_doublings

theorem prime_targets (l1 : Lemma1AlmostFromTwo) (hK : KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((primes x).filter fun p => ¬H (4096*p)).card : ℝ) ≤ ε * (x / Real.log x) :=
  (intermediate l1 hK).prime_targets

theorem primes_one_mod_64 (l1 : Lemma1AlmostFromTwo) (hK : KhaleThm11) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((progression x).filter fun p => ¬H (4*p)).card : ℝ) ≤ ε * (progression x).card :=
  (intermediate l1 hK).primes_one_mod_64

end Young.Headlines.Khale
