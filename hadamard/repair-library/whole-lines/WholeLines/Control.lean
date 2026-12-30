import WholeLines.Residual
import WholeLines.Subcritical

/-! A single finite tail estimate for the Gram and residual conditions. -/
open Finset Matrix
noncomputable section
namespace WholeLines
open Classical Draw

section Probability
variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem uniform_two_terms (r : ℕ) (P : Finset I → Prop) (f g : Finset I → ℚ)
    (a b : ℝ) (h : ∀ R, ind (P R) ≤ a * f R + b * g R) :
    uniform r P ≤ a * (subsetMean r f : ℝ) + b * (subsetMean r g : ℝ) := by
  have he : uniform r P = (∑ R ∈ univ.powersetCard r, ind (P R)) / (Fintype.card I).choose r := by
    simp [uniform,ind,sum_boole]
  rw [he]
  simp only [subsetMean, Rat.cast_div,Rat.cast_sum,Rat.cast_natCast, ← mul_div_assoc,
    ← add_div, mul_sum,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun R _ => h R)) (by positivity)

omit [DecidableEq I] in
theorem subset_mean_sum_constant {r : ℕ} (hr : r ≤ Fintype.card I)
    (f g : Finset I → ℚ) (a : ℚ) :
    subsetMean r (fun R => f R + g R + a) = subsetMean r f + subsetMean r g + a := by
  have h : ((Fintype.card I).choose r : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  simp only [subsetMean,sum_add_distrib,sum_const,card_powersetCard,card_univ,nsmul_eq_mul,add_div]
  rw [mul_div_cancel_left₀ _ h]
end Probability

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ} {R C : Finset I}

def Controlled (H : Matrix I I ℚ) (r c : ℕ) (R : Finset I) : Prop :=
  1280000000 * defect H r c R * (r+1 : ℚ) * ((sampledExceptional H R).card+1 : ℚ) ≤ 1

theorem control_bounds {r c : ℕ} (hk : Controlled H r c R) :
    defect H r c R ≤ 1/64 ∧ 0 ≤ 128 * defect H r c R ∧
    128 * defect H r c R * (r+1 : ℚ) * ((sampledExceptional H R).card+1 : ℚ) ≤ 1/10000000 := by
  unfold Controlled at hk
  have hp := defect_nonneg H r c R
  have hl : 1280000000 * defect H r c R ≤ 1 :=
    le_trans (le_mul_of_one_le_right (by positivity)
      (show 1 ≤ (r:ℚ)+1 by simp)) ((le_mul_of_one_le_right (by positivity)
        (show 1 ≤ ((sampledExceptional H R).card:ℚ)+1 by simp)).trans hk)
  exact ⟨by linarith,by positivity,by linarith⟩

theorem control_probability (H : Matrix I I ℚ) (r c : ℕ) {y : ℝ} (hy : 0 < y) :
    uniform r (fun R => ¬Controlled H r c R) ≤
    y⁻¹ * (subsetMean r (fun R => ((sampledExceptional H R).card : ℚ)) : ℝ) +
    (1280000000 * (r+1 : ℝ) * (y+1)) * (subsetMean r (defect H r c) : ℝ) := by
  apply uniform_two_terms
  intro R
  have hd : (0:ℝ) ≤ defect H r c R := by exact_mod_cast defect_nonneg H r c R
  rw [Rat.cast_natCast]
  unfold ind
  split_ifs with hn
  · positivity
  · by_cases hl : y ≤ ((sampledExceptional H R).card:ℝ)
    · exact le_add_of_le_of_nonneg ((one_le_inv_mul₀ hy).mpr hl) (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    unfold Controlled at hn
    have e : (1:ℝ) < 1280000000 * (defect H r c R : ℝ) * (r+1 : ℝ) *
        ((sampledExceptional H R).card+1 : ℝ) := by exact_mod_cast lt_of_not_ge hn
    refine e.le.trans ?_
    rw [show 1280000000 * (r+1 : ℝ) * (y+1) * (defect H r c R : ℝ) =
      1280000000 * (defect H r c R : ℝ) * (r+1 : ℝ) * (y+1) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end WholeLines
