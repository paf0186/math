import ListRepair.CleanMoments
import Mathlib.Analysis.SpecificLimits.Normed

/-! The threshold for a fresh sample to miss a graph trade of the Walsh centre. -/

open Filter
open scoped Topology

namespace ListRepair

private theorem clean_logN_eq (a b : ℕ) :
    cleanLogN a b = (a : ℝ) * (b : ℝ) * Real.log 2 := by
  rw [cleanLogN, Real.log_pow, Nat.cast_mul]

private theorem low_rank_exponent_le (k : ℕ) (hk : 8 ≤ k) (lam : ℝ)
    (hlam : lam ≤ cleanLogN (k / 2) (k - k / 2)) :
    ((k * (k / 8) : ℕ) : ℝ) * Real.log 2 + lam / 4 -
      cleanLogN (k / 2) (k - k / 2) ≤ -(Real.log 2 / 64) * (k : ℝ) := by
  let a := k / 2
  let b := k - a
  let T := k / 8
  have ha : 3 * (k : ℝ) ≤ 8 * (a : ℝ) := by
    exact_mod_cast (show 3 * k ≤ 8 * a by dsimp [a]; omega)
  have hb : (k : ℝ) ≤ 2 * (b : ℝ) := by
    exact_mod_cast (show k ≤ 2 * b by dsimp [a, b]; omega)
  have hT : 8 * (T : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 8 * T ≤ k by dsimp [T]; omega)
  have hab : 3 * (k : ℝ) ^ 2 / 16 ≤ (a : ℝ) * b := calc
    _ = (3 * (k : ℝ) / 8) * ((k : ℝ) / 2) := by ring
    _ ≤ _ := mul_le_mul (by linarith only [ha]) (by linarith only [hb])
      (by positivity) (by positivity)
  have hkT : (k : ℝ) * T ≤ (k : ℝ) ^ 2 / 8 := calc
    _ ≤ (k : ℝ) * ((k : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left (by linarith only [hT]) (by positivity)
    _ = _ := by ring
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    simpa only [mul_one, pow_two] using mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg k)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  change lam ≤ cleanLogN a b at hlam
  change ((k * T : ℕ) : ℝ) * Real.log 2 + lam / 4 - cleanLogN a b ≤ _
  rw [clean_logN_eq] at hlam ⊢
  rw [Nat.cast_mul]
  calc
    _ ≤ ((k : ℝ) * T - 3 * ((a : ℝ) * b) / 4) * Real.log 2 :=
      by nlinarith only [hlam]
    _ ≤ (-(k : ℝ) / 64) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hab, hkT, hk_sq]) hlog
    _ = _ := by ring

private theorem high_rank_exponent_le (k : ℕ) (hk : 8 ≤ k) (lam : ℝ)
    (hlam : lam ≤ cleanLogN (k / 2) (k - k / 2)) :
    lam / (4 : ℝ) ^ (k / 8) ≤
      (256 * Real.log 2) * (((k / 8 : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (k / 8)) := by
  let T := k / 8
  have hkT : (k : ℝ) ≤ 16 * (T : ℝ) := by
    exact_mod_cast (show k ≤ 16 * T by dsimp [T]; omega)
  have ha : ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.div_le_self k 2)
  have hb : ((k - k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le k (k / 2))
  have hprod : ((k / 2 : ℕ) : ℝ) * ((k - k / 2 : ℕ) : ℝ) ≤ (16 * (T : ℝ)) ^ 2 := by
    rw [pow_two]
    exact mul_le_mul (ha.trans hkT) (hb.trans hkT) (by positivity) (by positivity)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [clean_logN_eq] at hlam
  change lam / (4 : ℝ) ^ T ≤ _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact hlam.trans (by
    calc
      _ ≤ (16 * (T : ℝ)) ^ 2 * Real.log 2 := mul_le_mul_of_nonneg_right hprod hlog
      _ = _ := by ring)

/-- Above the threshold, the probability of an entirely missed trade tends to zero. -/
theorem clean_miss_tendsto_zero (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k < 1)
    (hgap : Tendsto (fun k => cleanLambda (k / 2) (k - k / 2) (p k) -
      cleanLogN (k / 2) (k - k / 2)) atTop atTop) :
    Tendsto (fun k => cleanMissProb (k / 2) (k - k / 2) (p k)) atTop (𝓝 0) := by
  let gap := fun k => cleanLambda (k / 2) (k - k / 2) (p k) - cleanLogN (k / 2) (k - k / 2)
  have hdecay := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)
  refine squeeze_zero (fun k => cleanMissProb_nonneg (hp k).1 (hp k).2)
    (g := fun k => Real.exp (-gap k)) (fun k => ?_) hdecay
  simpa [gap] using (clean_miss_le (a := k / 2) (b := k - k / 2) (hp k).1 (hp k).2)

/-- Below the threshold, the probability of an entirely missed trade tends to one. -/
theorem clean_miss_tendsto_one (p : ℕ → ℝ) (hp : ∀ k, 0 ≤ p k ∧ p k < 1)
    (hgap : Tendsto (fun k => cleanLogN (k / 2) (k - k / 2) -
      cleanLambda (k / 2) (k - k / 2) (p k)) atTop atTop) :
    Tendsto (fun k => cleanMissProb (k / 2) (k - k / 2) (p k)) atTop (𝓝 1) := by
  let lam := fun k => cleanLambda (k / 2) (k - k / 2) (p k)
  let logN := fun k : ℕ => cleanLogN (k / 2) (k - k / 2)
  let miss := fun k => cleanMissProb (k / 2) (k - k / 2) (p k)
  let high := fun k => lam k / (4 : ℝ) ^ (k / 8)
  have he : ∀ᶠ k in atTop, 8 ≤ k ∧ lam k ≤ logN k := by
    filter_upwards [eventually_ge_atTop (8 : ℕ), hgap.eventually (eventually_ge_atTop (0 : ℝ))]
      with k hk h
    exact ⟨hk, sub_nonneg.mp h⟩
  have hd : Tendsto (fun k => Real.exp (lam k - logN k)) atTop (𝓝 0) := by
    simpa [lam, logN, Function.comp_def] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgap)
  have hl : Tendsto (fun k : ℕ => Real.exp (-(Real.log 2 / 64) * (k : ℝ))) atTop (𝓝 0) := by
    have hn : -(Real.log 2 / 64) < 0 := neg_neg_of_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    exact Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg hn)
  have hh : Tendsto high atTop (𝓝 0) := by
    have he' := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 4)).comp
      (Nat.tendsto_div_const_atTop (n := 8) (by decide))
    have hdecay : Tendsto (fun k : ℕ => (256 * Real.log 2) *
        (((k / 8 : ℕ) : ℝ) ^ 2 / (4 : ℝ) ^ (k / 8))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_const_nhds (x := 256 * Real.log 2)).mul he'
    refine squeeze_zero' (Eventually.of_forall fun k => div_nonneg
      (clean_lambda_nonneg (hp k).1 (hp k).2) (by positivity)) ?_ hdecay
    filter_upwards [he] with k hk
    exact high_rank_exponent_le k hk.1 _ hk.2
  have hh' : Tendsto (fun k => Real.exp (high k) - 1) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.exp_zero, sub_self] using
      ((Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hh).sub_const 1
  have hbound : Tendsto (fun k : ℕ => Real.exp (lam k - logN k) +
      Real.exp (-(Real.log 2 / 64) * (k : ℝ)) + (Real.exp (high k) - 1)) atTop (𝓝 0) := by
    simpa only [add_zero] using (hd.add hl).add hh'
  have hc : Tendsto (fun k => 1 - miss k) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k =>
      sub_nonneg.mpr (cleanMissProb_le_one (hp k).1 (hp k).2)) ?_ hbound
    filter_upwards [he] with k hk
    have h := clean_miss_compl_le (a := k / 2) (b := k - k / 2) (hp k).1 (hp k).2 (k / 8)
    have hsum : k / 2 + (k - k / 2) = k := by omega
    rw [hsum] at h
    change 1 - miss k ≤ Real.exp (lam k - logN k) +
      Real.exp (((k * (k / 8) : ℕ) : ℝ) * Real.log 2 + lam k / 4 - logN k) +
      (Real.exp (high k) - 1) at h
    have hlow : Real.exp (((k * (k / 8) : ℕ) : ℝ) * Real.log 2 + lam k / 4 - logN k) ≤
        Real.exp (-(Real.log 2 / 64) * (k : ℝ)) :=
      Real.exp_le_exp.mpr (low_rank_exponent_le k hk.1 (lam k) hk.2)
    exact h.trans (add_le_add (add_le_add le_rfl hlow) le_rfl)
  simpa only [miss, sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := 1)).sub hc

end ListRepair
