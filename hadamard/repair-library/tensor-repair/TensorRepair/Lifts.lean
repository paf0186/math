import TensorRepair.Relaxation

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

def assemble (B : Matrix P P ℚ) (Y : P → P → Matrix I I ℚ) :
    Matrix (P × I) (P × I) ℚ := fun i j => B i.1 j.1 * Y i.1 j.1 i.2 j.2

theorem assemble_rowGram (B : Matrix P P ℚ) (Y : P → P → Matrix I I ℚ)
    (p r : P) (i j : I) :
    (assemble B Y * (assemble B Y)ᵀ) (p, i) (r, j) =
      (∑ q, (B p q * B r q) • (Y p q * (Y r q)ᵀ)) i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, assemble,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem assemble_hadamard (B : Matrix P P ℚ) (Y : P → P → Matrix I I ℚ)
    (hP : 0 < Fintype.card P) (hI : 0 < Fintype.card I)
    (hB : ButsonTowers.IsSignMatrix B) (hY : ∀ p q, ButsonTowers.IsSignMatrix (Y p q))
    (h : ∀ p r, (∑ q, (B p q * B r q) • (Y p q * (Y r q)ᵀ)) =
      if p = r then order (P × I) • (1 : Matrix I I ℚ) else 0) :
    ButsonTowers.IsHadamard (assemble B Y) := by
  refine ⟨by simpa [Fintype.card_prod] using Nat.mul_pos hP hI, ?_, ?_⟩
  · intro i j
    exact sign_mul (hB i.1 j.1) (hY i.1 j.1 i.2 j.2)
  · ext ⟨p, i⟩ ⟨r, j⟩
    rw [assemble_rowGram, h]
    by_cases hp : p = r <;>
      simp [hp, Matrix.smul_apply, Matrix.one_apply, order, Fintype.card_prod]

theorem tensor_hadamard {B : Matrix P P ℚ} {Y : Matrix I I ℚ}
    (hB : ButsonTowers.IsHadamard B) (hY : ButsonTowers.IsHadamard Y) :
    ButsonTowers.IsHadamard (tensor B Y) := by
  change ButsonTowers.IsHadamard (assemble B (fun _ _ => Y))
  apply assemble_hadamard _ _ hB.1 hY.1 hB.2.1 (fun _ _ => hY.2.1)
  intro p r
  have hb := congrArg (fun M : Matrix P P ℚ => M p r) hB.2.2
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply] at hb
  rw [← Finset.sum_smul, hb, hY.2.2]
  by_cases h : p = r <;> simp [h, smul_smul, order, Fintype.card_prod]

theorem tile_assemble {B : Matrix P P ℚ} (hB : ButsonTowers.IsSignMatrix B)
    (Y : P → P → Matrix I I ℚ) (p q : P) :
    tile B (assemble B Y) p q = Y p q := by
  ext i j
  change B p q * (B p q * Y p q i j) = Y p q i j
  rw [← mul_assoc, ← pow_two, sign_sq (hB p q), one_mul]

theorem tensor_distance {B : Matrix P P ℚ} (hB : ButsonTowers.IsSignMatrix B)
    (X Y : Matrix I I ℚ) :
    distance (tensor B X) (tensor B Y) = order P ^ 2 * distance X Y := by
  rw [tile_distance]
  change (∑ p, ∑ q, distance X (tile B (assemble B (fun _ _ => Y)) p q)) = _
  simp only [tile_assemble hB, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, order]
  ring

/-- Checking all the translated products suffices in an additive group of exponent two. -/
theorem translated_lift [AddCommGroup P] (B : Matrix P P ℚ) (A : P → Matrix I I ℚ)
    (hP : 0 < Fintype.card P) (hI : 0 < Fintype.card I)
    (hB : ButsonTowers.IsSignMatrix B) (hA : ∀ z, ButsonTowers.IsSignMatrix (A z))
    (character : P → P → ℚ)
    (hchar : ∀ p s q, B p q * B (p+s) q = character s p * character s (p+q))
    (hrow : ∑ z, A z * (A z)ᵀ = order (P × I) • (1 : Matrix I I ℚ))
    (hmixed : ∀ s, s ≠ 0 → ∑ z, character s z • (A z * (A (z+s))ᵀ) = 0) :
    ButsonTowers.IsHadamard (assemble B (fun p q => A (p+q))) := by
  apply assemble_hadamard _ _ hP hI hB (fun _ _ => hA _)
  intro p r
  by_cases h : p = r
  · subst r
    simp only [← pow_two, sign_sq (hB _ _), one_smul, if_pos rfl]
    rw [← hrow]
    exact Equiv.sum_comp (Equiv.addLeft p) (fun z => A z * (A z)ᵀ)
  · rw [if_neg h]
    let s := r - p
    have hrs : r = p + s := by dsimp [s]; abel
    have hs : s ≠ 0 := by intro hz; rw [hz, add_zero] at hrs; exact h hrs.symm
    rw [hrs]
    simp only [hchar, mul_smul, ← Finset.smul_sum]
    have hshift : (∑ q, character s (p + q) • (A (p + q) * (A (p + s + q))ᵀ)) = 0 := by
      have hh := Equiv.sum_comp (Equiv.addLeft p)
        (fun z => character s z • (A z * (A (z+s))ᵀ))
      change (∑ q, character s (p + q) • (A (p + q) * (A (p + q + s))ᵀ)) =
        ∑ z, character s z • (A z * (A (z+s))ᵀ) at hh
      simpa only [add_right_comm p s] using hh.trans (hmixed s hs)
    rw [hshift, smul_zero]

theorem paired_translation [AddCommGroup P] (A : P → Matrix I I ℚ)
    (character : P → P → ℚ) (s : P)
    (hsgn : ∀ z, character s (z+s) = -character s z)
    (hprod : ∀ z, A (z+s) * (A (z+s+s))ᵀ = A z * (A (z+s))ᵀ) :
    ∑ z, character s z • (A z * (A (z+s))ᵀ) = 0 := by
  let f (z : P) := character s z • (A z * (A (z+s))ᵀ)
  have hshift := Equiv.sum_comp (Equiv.addRight s) f
  change (∑ z, f (z+s)) = ∑ z, f z at hshift
  have hflip (z : P) : f (z+s) = -f z := by
    simp only [f, hsgn, hprod, neg_smul]
  simp only [hflip, Finset.sum_neg_distrib] at hshift
  have hzero : (2 : ℚ) • (∑ z, f z) = 0 := by
    rw [two_smul]
    exact (congrArg (fun M : Matrix I I ℚ => (∑ z, f z) + M) hshift.symm).trans
      (add_neg_cancel _)
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

end TensorRepair
