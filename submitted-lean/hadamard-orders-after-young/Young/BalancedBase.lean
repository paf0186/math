import Young.BalancedDefs

open ButsonTowers.ShortIntervalBound

namespace Young.Explicit.Balanced
open Greedy

set_option maxRecDepth 100000 in
theorem bseq_56 : bseq 56 = 1391 := by decide +kernel

set_option exponentiation.threshold 2000 in
theorem small {n : ℕ} (hn : 0 < n) (lim : n < 2^1391) : PacketAt 229 n :=
  (bseq_iter 56).2 n hn (bseq_56 ▸ lim)

theorem logb_le_of_le_two_pow {t : ℝ} (ht : 0 < t) {m : ℕ} (h : t ≤ 2^m) :
    Real.logb 2 t ≤ m := by
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) ht h
  simpa [Real.logb_pow] using this

/-- Factor bits for `1900 < t ≤ 2^21`: with `t < (k+2)(64 log t + 1)`
and `h = t/(k+1)`, every factor has fewer than 1391 bits. -/
theorem factor_bits {t : ℝ} {k : ℕ} (ht : 1900 < t) (ht2 : t ≤ 2^21) (hk : 1 ≤ k)
    (hlt : t < (k+2)*(64*Real.logb 2 t+1)) : t/(k+1) + 2 ≤ 1391 := by
  have tpos : 0 < t := by linarith
  have kpos : (0:ℝ) < k+1 := by positivity
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_add' _ _ _ kpos.ne', div_le_iff₀ kpos]
  have L0 : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by linarith)
  rcases le_or_gt t (2^12) with h1 | h1
  · have L := logb_le_of_le_two_pow tpos h1
    push_cast at L
    nlinarith
  rcases le_or_gt t (2^16) with h2 | h2
  · have L := logb_le_of_le_two_pow tpos h2
    push_cast at L
    have : (2:ℝ) ≤ k := by
      have : (1:ℝ) < k := by nlinarith
      have : 1 < k := by exact_mod_cast this
      exact_mod_cast this
    nlinarith
  · have L := logb_le_of_le_two_pow tpos ht2
    push_cast at L
    have : (47:ℝ) ≤ k := by
      have : (46:ℝ) < k := by nlinarith
      have : 46 < k := by exact_mod_cast this
      exact_mod_cast this
    nlinarith

theorem large_t_bound {t : ℝ} (ht : 2^21 < t) :
    1001*(64*Real.logb 2 t+1) ≤ t := by
  have tpos : 0 < t := by linarith
  set L := Real.logb 2 t with hL
  have L21 : 21 < L := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) tpos]
    simpa using ht
  have tL : t = 2^(21:ℝ) * (2:ℝ)^(L-21) := by
    rw [← Real.rpow_add (by norm_num), add_sub_cancel, hL,
      Real.rpow_logb (by norm_num) (by norm_num) tpos]
  have e : 1 + (L-21)*Real.log 2 ≤ (2:ℝ)^(L-21) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    linarith [Real.add_one_le_exp (Real.log 2 * (L-21)), mul_comm (L-21) (Real.log 2)]
  have l2 := Real.log_two_gt_d9
  have p21 : (2:ℝ)^(21:ℝ) = 2097152 := by norm_num
  rw [tL, p21]
  nlinarith

/-- Factor bits for `t > 2^21`: `h + 2 ≤ 65 log t` with `h = t/(k+1)`. -/
theorem factor_bits_large {t : ℝ} {k : ℕ} (ht : 2^21 < t)
    (hlt : t < (k+2)*(64*Real.logb 2 t+1)) : t/(k+1) + 2 ≤ 65*Real.logb 2 t := by
  have tpos : 0 < t := by linarith
  have kpos : (0:ℝ) < k+1 := by positivity
  have L21 : 21 < Real.logb 2 t := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) tpos]
    simpa using ht
  have big := large_t_bound ht
  have : (1000:ℝ) ≤ k := by
    have : (999:ℝ) < k := by nlinarith
    have : 999 < k := by exact_mod_cast this
    exact_mod_cast this
  rw [div_add' _ _ _ kpos.ne', div_le_iff₀ kpos]
  nlinarith

end Young.Explicit.Balanced
