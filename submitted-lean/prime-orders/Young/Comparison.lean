import Young.Limits
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds

open Real
namespace Young.Explicit

theorem exp_room (n : ℕ) (hn : 10 ≤ n) : 8*n + 8 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

theorem bits_growth (u : ℕ) (hu : u = 5000000) (j : ℕ) : 2^(2^(u*7^j : ℕ) : ℕ) ≤ bits (j+3) := by
  induction j with
  | zero =>
    change 2^(2^(u*7^0 : ℕ) : ℕ) ≤ 2^(2^towerIndex : ℕ)
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.pow_le_pow_right (by decide)
    rw [towerIndex_eq,hu]; decide
  | succ j ih =>
    let n : ℕ := u*7^j
    have hn : 10 ≤ n := by
      have h := Nat.one_le_pow j 7 (by decide)
      unfold n; rw [hu]; omega
    change 2^(2^(u*7^(j+1) : ℕ) : ℕ) ≤ 2^(bits (j+3)/130)
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 130)).mpr
    rw [pow_succ,← mul_assoc]
    calc
      2^(n*7)*130 ≤ 2^(n*7)*2^8 := Nat.mul_le_mul_left _ (by decide)
      _ ≤ 2^(2^n : ℕ) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by have := exp_room n hn; omega)
      _ ≤ _ := ih

theorem cost_growth (j : ℕ) : G (j+4) ≤ 4644945*7^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have room : 2*W (j+4)+4 ≤ G (j+4) := by
      change 2*W (j+4)+4 ≤ G (j+3)+2*W (j+4)+4
      omega
    have step : G (j+4+1) ≤ 7*G (j+4) := by
      rw [G,W]; omega
    rw [pow_succ,← mul_assoc]
    exact step.trans (by omega)

theorem triple_log_lower (m : ℕ) (hm : 20 ≤ m) (y : ℝ)
    (h : (2:ℝ)^((2:ℕ)^(2^m : ℕ)) ≤ 2000*y) :
    (m:ℝ)-3 ≤ logb 2 (log (log y)) := by
  have yp : 0 < y := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h) (by norm_num)
  have a := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) yp.ne',Real.log_pow] at a
  push_cast at a
  have hi : 20000 ≤ (2:ℝ)^m := by
    exact le_trans (by norm_num : (20000:ℝ) ≤ 2^20) (pow_le_pow_right₀ (by norm_num) hm)
  have tall : 20000 ≤ (2:ℝ)^(2^m : ℕ) :=
    hi.trans (pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le)
  have lower : (2:ℝ)^(2^m : ℕ)/4 ≤ log y := by
    nlinarith [Real.log_two_gt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2000)]
  have l := Real.log_le_log (by positivity) lower
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at l
  push_cast at l
  have hh : (2:ℝ)^(m-3) ≤ log (log y) := by
    have eq : (2:ℝ)^m = 2^(m-3)*8 := by
      conv => lhs; rw [show m = m-3+3 by omega,pow_add]
      norm_num
    nlinarith [Real.log_two_gt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have ll := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hh
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_sub (by omega)] at ll
  exact_mod_cast ll

noncomputable def tower (m : ℕ) : ℝ := (2:ℝ) ^ ((2:ℝ) ^ ((2:ℝ)^m))

theorem tower_eq (m : ℕ) : tower m = (2:ℝ)^((2:ℕ)^(2^m : ℕ)) := by
  unfold tower
  rw [← Real.rpow_natCast (2:ℝ) ((2:ℕ)^(2^m : ℕ)),Nat.cast_pow,Nat.cast_ofNat,
    ← Real.rpow_natCast (2:ℝ) (2^m : ℕ),Nat.cast_pow,Nat.cast_ofNat]

theorem costComparisonAt (cost : ℕ → ℕ) (cut : ℕ) (large : 20 ≤ cut)
    (initial : (cost 3:ℝ) ≤ 0.98 * ((cut:ℝ)-3))
    (growth : ∀ j, cost (j+4) ≤ 4644945*7^j)
    (x y : ℝ) (hx : tower cut ≤ x) (hy : x/2000 ≤ y) :
    ∃ j : ℕ, 100*y < (2:ℝ)^(bits j) ∧ (cost j:ℝ) ≤ 0.98 * logb 2 (log (log y)) := by
  classical
  obtain ⟨u,hu⟩ : ∃ u : ℕ, u = 5000000 := ⟨_,rfl⟩
  have base : (cut:ℝ)-3 ≤ logb 2 (log (log y)) := by
    apply triple_log_lower cut large
    rw [← tower_eq]
    linarith
  have ex : ∃ j : ℕ, 100*y < (2:ℝ)^(bits (j+3)) := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (100*y) (by norm_num : (1:ℝ) < 2)
    refine ⟨j,hj.trans_le (pow_le_pow_right₀ (by norm_num) (le_trans ?_ (bits_growth u hu j)))⟩
    have hu' : 0 < u := by omega
    exact ((Nat.lt_pow_self (by decide : 1 < 7)).le.trans (Nat.le_mul_of_pos_left _ hu')).trans
      (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  refine ⟨Nat.find ex+3,Nat.find_spec ex,?_⟩
  cases h : Nat.find ex with
  | zero =>
    exact initial.trans (mul_le_mul_of_nonneg_left base (by norm_num))
  | succ j =>
    have prior : (2:ℝ)^(bits (j+3)) ≤ 100*y :=
      le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    have up := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (bits_growth u hu j)).trans prior
    have pow := Nat.one_le_pow j 7 (by decide)
    have mlo : 20 ≤ u*7^j := by rw [hu]; omega
    have ll := triple_log_lower _ mlo y (by linarith [show 0 < (2:ℝ)^(2^(2^(u*7^j:ℕ):ℕ):ℕ) by positivity])
    have lim : (cost (j+4):ℝ) ≤ 4644945*(7:ℝ)^j := by exact_mod_cast growth j
    change (cost (j+4):ℝ) ≤ _
    rw [hu] at ll
    push_cast at ll
    linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 7) (n := j)]

theorem costComparison (x y : ℝ) (hx : tower 800000 ≤ x) (hy : x/2000 ≤ y) :
    ∃ j : ℕ, 100*y < (2:ℝ)^(bits j) ∧ (G j:ℝ) ≤ 0.98 * logb 2 (log (log y)) := by
  exact costComparisonAt G 800000 (by decide) (by norm_num [G,W]) cost_growth x y hx hy

end Young.Explicit
