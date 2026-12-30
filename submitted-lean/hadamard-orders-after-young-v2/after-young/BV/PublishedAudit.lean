import WithBV.Published
import WithBV.Four.FourPublished

#print axioms Review.Lemma1.lemma1_weak
#print axioms Review.Combined.siegelZeroFree_proved
#print axioms Review.Combined.width_of_tera
#print axioms Review.Combined.width_of_two
#print axioms Review.Combined.six_doublings_two
#print axioms Review.Combined.prime_targets_two
#print axioms Review.Combined.primes_one_mod_64_two
#print axioms Young.FD.transferHyp_of_tera
#print axioms Young.FM.formsHyp_of_transfer
#print axioms Young.Review.four_doublings_two_theorems
#check Young.Review.four_doublings_two_theorems
#check Review.Combined.six_doublings_two
#check Review.Combined.prime_targets_two
#check Review.Combined.primes_one_mod_64_two
#print Review.Lemma1.TeravainenThm11
#print ShortKhale.KhaleThm11

section Statements
open Filter Finset
open scoped Classical

example (hT : Review.Lemma1.TeravainenThm11) (hK : ShortKhale.KhaleThm11) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℕ in atTop,
      δ * x ≤ ((Icc 1 x).filter fun m =>
        Odd m ∧ ∃ A : Matrix (Fin (16*m)) (Fin (16*m)) ℝ, A.IsHadamard).card :=
  Young.Review.four_doublings_two_theorems hT hK

variable (hT : Review.Lemma1.TeravainenThm11) (hK : ShortKhale.KhaleThm11)
include hT hK

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    (((Icc 1 x).filter fun m =>
      Odd m ∧ ¬ ∃ A : Matrix (Fin (64*m)) (Fin (64*m)) ℝ, A.IsHadamard).card : ℝ) ≤ ε*x :=
  Review.Combined.six_doublings_two hT hK

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ((((Icc 1 x).filter Nat.Prime).filter fun p =>
      ¬ ∃ A : Matrix (Fin (4096*p)) (Fin (4096*p)) ℝ, A.IsHadamard).card : ℝ) ≤
        ε * (x / Real.log x) :=
  Review.Combined.prime_targets_two hT hK

example : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    let P := ((Icc 1 x).filter Nat.Prime).filter fun p => 64 ∣ p-1
    ((P.filter fun p =>
      ¬ ∃ A : Matrix (Fin (4*p)) (Fin (4*p)) ℝ, A.IsHadamard).card : ℝ) ≤ ε * P.card :=
  Review.Combined.primes_one_mod_64_two hT hK

end Statements
