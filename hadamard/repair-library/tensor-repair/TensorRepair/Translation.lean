import TensorRepair.Witness
import Mathlib.Data.ZMod.Basic

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- A sign character that is multiplicative in each additive argument. -/
structure BilinearSignCharacter [AddCommGroup P] (χ : P → P → ℚ) : Prop where
  sign : ∀ p q, χ p q = 1 ∨ χ p q = -1
  add_left : ∀ p s q, χ (p + s) q = χ p q * χ s q
  add_right : ∀ s p q, χ s (p + q) = χ s p * χ s q

theorem bilinear_translated_lift [AddCommGroup P] (A : P → Matrix I I ℚ)
    {χ : P → P → ℚ} (hχ : BilinearSignCharacter χ)
    (hP : 0 < Fintype.card P) (hI : 0 < Fintype.card I)
    (hA : ∀ z, ButsonTowers.IsSignMatrix (A z))
    (hrow : ∑ z, A z * (A z)ᵀ = order (P × I) • (1 : Matrix I I ℚ))
    (hmixed : ∀ s, s ≠ 0 → ∑ z, χ s z • (A z * (A (z + s))ᵀ) = 0) :
    ButsonTowers.IsHadamard (assemble χ (fun p q => A (p + q))) := by
  apply translated_lift χ A hP hI hχ.sign hA χ _ hrow hmixed
  intro p s q
  rw [hχ.add_left, hχ.add_right, ← mul_assoc, ← pow_two, sign_sq (hχ.sign p q),
    ← mul_assoc, ← pow_two, sign_sq (hχ.sign s p), one_mul]

theorem bilinear_paired_translation [AddCommGroup P] (A : P → Matrix I I ℚ)
    {χ : P → P → ℚ} (hχ : BilinearSignCharacter χ) (s : P) (hs : χ s s = -1)
    (hprod : ∀ z, A (z + s) * (A (z + s + s))ᵀ = A z * (A (z + s))ᵀ) :
    ∑ z, χ s z • (A z * (A (z + s))ᵀ) = 0 := by
  apply paired_translation A χ s _ hprod
  intro z
  rw [hχ.add_right, hs, mul_neg_one]

def binaryDot {D : Type*} [Fintype D] (p q : D → ZMod 2) : ZMod 2 := ∑ i, p i * q i

private def binaryPhase (x : ZMod 2) : ℚ := if x = 0 then 1 else -1

private theorem binaryPhase_add (x y : ZMod 2) :
    binaryPhase (x + y) = binaryPhase x * binaryPhase y := by
  exact (by decide +kernel : ∀ x y : ZMod 2,
    binaryPhase (x + y) = binaryPhase x * binaryPhase y) x y

/-- The binary dot product character, with arithmetic in the exponent modulo two. -/
def binaryCharacter {D : Type*} [Fintype D] (p q : D → ZMod 2) : ℚ :=
  binaryPhase (binaryDot p q)

theorem binaryCharacter_bilinear {D : Type*} [Fintype D] :
    BilinearSignCharacter (binaryCharacter (D := D)) := by
  constructor
  · intro p q
    unfold binaryCharacter binaryPhase
    split <;> simp
  · intro p s q
    simp [binaryCharacter, binaryDot, add_mul, Finset.sum_add_distrib, binaryPhase_add]
  · intro s p q
    simp [binaryCharacter, binaryDot, mul_add, Finset.sum_add_distrib, binaryPhase_add]

theorem binaryCharacter_paired_translation {D : Type*} [Fintype D] [DecidableEq D]
    (A : (D → ZMod 2) → Matrix I I ℚ) (s : D → ZMod 2) (hs : binaryDot s s = 1)
    (hprod : ∀ z, A (z + s) * (A z)ᵀ = A z * (A (z + s))ᵀ) :
    ∑ z, binaryCharacter s z • (A z * (A (z + s))ᵀ) = 0 := by
  apply bilinear_paired_translation A binaryCharacter_bilinear s
  · simp [binaryCharacter, hs, binaryPhase]
  · intro z
    have h : z + s + s = z := by
      funext i
      exact (by decide +kernel : ∀ a b : ZMod 2, a + b + b = a) (z i) (s i)
    rw [h]
    exact hprod z

private theorem distance_sign_nat {I : Type*} [Fintype I] {X Y : Matrix I I ℚ}
    (hX : ButsonTowers.IsSignMatrix X) (hY : ButsonTowers.IsSignMatrix Y) :
    ∃ d : ℕ, distance X Y = d := by
  classical
  refine ⟨∑ i, ∑ j, if X i j ≠ Y i j then 1 else 0, ?_⟩
  rw [distance_eq hX hY]
  push_cast
  rfl

theorem J8_dyadic_no_attainment {k : ℕ}
    {B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℚ}
    {H : Matrix (Fin (2 ^ k) × Fin 8) (Fin (2 ^ k) × Fin 8) ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsSignMatrix H) :
    distance (tensor B J8) H / order (Fin (2 ^ k)) ^ 2 ≠ 64 / 3 := by
  intro he
  obtain ⟨d, hd⟩ := distance_sign_nat (X := tensor B J8) (Y := H)
    (fun i j => sign_mul (hB i.1 j.1) (Or.inl rfl)) hH
  rw [hd] at he
  simp only [order, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at he
  have hq : 3 * (d : ℚ) = 64 * ((2 : ℚ) ^ k) ^ 2 := by
    have hp : ((2 : ℚ) ^ k) ^ 2 ≠ 0 := by positivity
    have h := (div_eq_iff hp).mp he
    linarith
  have hn : 3 * d = 64 * ((2 : ℕ) ^ k) ^ 2 := by exact_mod_cast hq
  have hz := congrArg (fun n : ℕ => (n : ZMod 3)) hn
  push_cast at hz
  have hunit : (64 : ZMod 3) ≠ 0 := by decide
  have htwo : (2 : ZMod 3) ≠ 0 := by decide
  have hnonzero : (64 : ZMod 3) * ((2 : ZMod 3) ^ k) ^ 2 ≠ 0 :=
    mul_ne_zero hunit (pow_ne_zero _ (pow_ne_zero _ htwo))
  have hz3 : (3 : ZMod 3) = 0 := by decide
  rw [hz3, zero_mul] at hz
  exact hnonzero hz.symm

end TensorRepair
