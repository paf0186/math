import ListRepair.FreshUpper
import ListRepair.NestedListing

/-! The fresh observation guarantee for the complete list at a fixed repair
radius. -/

open Finset Matrix

namespace ListRepair.Fresh

private theorem logarithmicLength_le {n : ℕ} (hn : 2 ≤ n) :
    (logarithmicLength n : ℝ) ≤ 2 * Real.log (2 * n) / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ (Nat.log2 (2 * n)) ≤ 2 * n := by
    exact_mod_cast Nat.log2_self_le (show 2 * n ≠ 0 by omega)
  have hbit := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hbit
  have hlogn : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by linarith)
  apply (le_div_iff₀ hlog).mpr
  rw [logarithmicLength, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  linarith

private theorem card_le_exp_of_logarithmicLength {n A : ℕ} (hn : 2 ≤ n)
    {L : Finset (Matrix (Fin n) (Fin n) ℚ)} (hcard : L.card ≤ 2 ^ (A * logarithmicLength n ^ 2)) :
    (L.card : ℝ) ≤ Real.exp ((4 * A / Real.log 2) * Real.log (2 * n) ^ 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcast : (L.card : ℝ) ≤ (2 : ℝ) ^ (A * logarithmicLength n ^ 2) := by
    exact_mod_cast hcard
  calc
    _ ≤ (2 : ℝ) ^ (A * logarithmicLength n ^ 2) := hcast
    _ = Real.exp ((A : ℝ) * (logarithmicLength n : ℝ) ^ 2 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_natCast_mul,
        Real.log_exp]
      push_cast
      rfl
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ (A : ℝ) * (2 * Real.log (2 * n) / Real.log 2) ^ 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (logarithmicLength_le hn) 2) (by positivity))
            hlog.le
        _ = _ := by
          field_simp [hlog.ne']
          ring

theorem exhaustive_fresh_failure_le_inv_sq (C : ℝ) (hC : 1 ≤ C) :
    ∃ K > 0, ∀ {n : ℕ} (hn : 2 ≤ n) {X H : Matrix (Fin n) (Fin n) ℚ}
      (hX : ButsonTowers.IsSignMatrix X) (hH : ButsonTowers.IsHadamard H)
      (hclose : (editCount X H : ℝ) ≤ C * n) {p ρ : ℝ}
      (hp : 0 ≤ p) (hp' : p ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1),
      K * Real.log n ^ 2 ≤ (n : ℝ) * p * ρ ^ 2 →
      let L := repairList exhaustive (by omega : 0 < n) (↑⌈C⌉₊ : ℚ) ⌊C * n⌋₊ X
      eventMass (sampleMass p ρ H) (failure L H) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  obtain ⟨A, hA⟩ := exhaustive_repairList_growth C hC
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := 4 * A / Real.log 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨16 * D + 32 / Real.log 2, by positivity, ?_⟩
  intro n hn X H hX hH hclose p ρ hp hp' hρ hρ' hsample L
  obtain ⟨hcard, hL⟩ := hA hn hX
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlog_mul : Real.log (2 * n) ≤ 2 * Real.log n := by
    rw [Real.log_mul (by norm_num) (by linarith : (n : ℝ) ≠ 0)]
    linarith
  apply fresh_failure_le_inv_sq hp hp' hρ hρ' ((hL H).mpr ⟨hH, hclose⟩)
    (fun Y hY => ((hL Y).mp hY).1) (card_le_exp_of_logarithmicLength hn hcard)
  change (4 * D + 8 / Real.log 2) * Real.log (2 * n) ^ 2 ≤ _
  calc
    _ ≤ (4 * D + 8 / Real.log 2) * (2 * Real.log n) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_mul 2) (by positivity)
    _ = (16 * D + 32 / Real.log 2) * Real.log n ^ 2 := by ring
    _ ≤ _ := hsample

end ListRepair.Fresh
