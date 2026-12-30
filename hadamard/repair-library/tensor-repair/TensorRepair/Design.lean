import TensorRepair.Lifts

open Matrix
open scoped BigOperators

namespace TensorRepair

variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

theorem tensor_transpose (B : Matrix P P ℚ) (A : Matrix I I ℚ) :
    (tensor B A)ᵀ = tensor Bᵀ Aᵀ := rfl

theorem tensor_mul (B C : Matrix P P ℚ) (A D : Matrix I I ℚ) :
    tensor B A * tensor C D = tensor (B * C) (A * D) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, tensor, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- A two-variable orthogonal design lifts a compatible two-tile law. -/
theorem design_lift {B S T : Matrix P P ℚ} {A C : Matrix I I ℚ} {a c : ℚ}
    (hP : 0 < Fintype.card P) (hI : 0 < Fintype.card I)
    (hB : ButsonTowers.IsSignMatrix B)
    (hA : ButsonTowers.IsSignMatrix A) (hC : ButsonTowers.IsSignMatrix C)
    (hsupport : ∀ p q, (S p q = B p q ∧ T p q = 0) ∨ (S p q = 0 ∧ T p q = B p q))
    (hS : S * Sᵀ = a • (1 : Matrix P P ℚ)) (hT : T * Tᵀ = c • (1 : Matrix P P ℚ))
    (hc : T * Sᵀ = -(S * Tᵀ)) (hc' : C * Aᵀ = A * Cᵀ)
    (hGram : a • (A * Aᵀ) + c • (C * Cᵀ) = order (P × I) • (1 : Matrix I I ℚ)) :
    ButsonTowers.IsHadamard (tensor S A + tensor T C) := by
  refine ⟨by simpa [Fintype.card_prod] using Nat.mul_pos hP hI, ?_, ?_⟩
  · intro ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.add_apply, tensor]
    rcases hsupport p q with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simpa [hs, ht] using sign_mul (hB p q) (hA i j)
    · simpa [hs, ht] using sign_mul (hB p q) (hC i j)
  · simp only [Matrix.transpose_add, tensor_transpose, add_mul, mul_add, tensor_mul, hS, hT, hc, hc']
    ext ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.add_apply, tensor, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hp : p = q
    · have h := congrArg (fun M : Matrix I I ℚ => M i j) hGram
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at h
      simp only [hp, if_true, mul_one, neg_mul, true_and]
      linarith
    · simp [hp]

end TensorRepair
