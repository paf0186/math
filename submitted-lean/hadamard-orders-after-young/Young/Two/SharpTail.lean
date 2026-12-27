/- Source: claude-six-products and codex-young-two, Young/Two/SharpTail.lean. -/
import Young.Two.Window

/-! The boxes with i+j below r need no primes in the head of the product. -/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler.Setup

variable (σ : Setup)

theorem short_box (hb : σ.Basic) {i j : ℕ} (h : i + j < σ.r') :
    σ.boxE i j ≤ 2 ^ 14 * (σ.r' : ℝ) := by
  have hbox := σ.box hb (l := 0) (m := σ.k + σ.k) (J := 0) (D := 2 ^ i) (by omega)
    Nat.one_le_two_pow (by
      rw [zero_add, pow_one, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (show i + 1 ≤ σ.r' by omega))
    (L := (2 : ℝ) ^ (j + 1)) (by positivity) (by
      rw [pow_zero, mul_one]
      push_cast
      rw [← pow_mul, ← pow_add]
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (σ.P0_ge_two_pow hb) 2)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega))
  simp only [pow_zero, mul_one, zero_add, Nat.cast_zero] at hbox
  exact hbox.trans (by linarith [σ.log_D0_le hb, σ.r_pos hb])

theorem tail_box_sharp (hb : σ.Basic) {i j : ℕ} (hi : i ≤ σ.I0) (hj : j ≤ σ.J0)
    (hτ : σ.τ < i + j + 2) :
    σ.wt3 i j ^ 2 * σ.boxE i j ≤
      σ.r' * (2 : ℝ) ^ (38 - 0.045 * σ.r' - 0.6 * ((i + j : ℕ) : ℝ)) := by
  have hw : σ.wt3 i j = (2 : ℝ) ^ (12 - 0.39 * ((i + j : ℕ) : ℝ)) := by
    unfold wt3
    rw [if_pos hτ, ← rpow_natCast 2 (i + j), ← rpow_mul (by norm_num),
      sub_eq_add_neg, rpow_add (by norm_num)]
    norm_num; ring_nf
  by_cases h : i + j < σ.r'
  · have hn : σ.r' ≤ 4 * (i + j) := by
      have := hb.r_ge
      unfold τ at hτ; omega
    have hn' : (σ.r' : ℝ) ≤ 4 * ((i + j : ℕ) : ℝ) := by exact_mod_cast hn
    refine (mul_le_mul_of_nonneg_left (σ.short_box hb h) (sq_nonneg (σ.wt3 i j))).trans ?_
    rw [hw, ← rpow_natCast _ 2, ← rpow_mul (by norm_num),
      show (2 : ℝ) ^ 14 = 2 ^ (14 : ℝ) by norm_num, ← mul_assoc, ← rpow_add (by norm_num), mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast at hn' ⊢; linarith
  · have hn : (σ.r' : ℝ) ≤ ((i + j : ℕ) : ℝ) := by exact_mod_cast le_of_not_gt h
    rw [sq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (σ.box_term' hb hi hj) (σ.wt3_nonneg i j)).trans ?_
    rw [hw, mul_left_comm, ← rpow_add (by norm_num)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [σ.r_pos hb])) (by positivity)

theorem tail_sharp (hb : σ.Basic) :
    ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1), σ.wt3 i j ^ 2 * σ.boxE i j ≤
      (2 : ℝ) ^ 57 / t σ.h σ.m ^ 20 := by
  have hr := σ.r_pos hb
  have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  set x : ℝ := (2 : ℝ) ^ (-0.6 : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ 0.75 := by
    have hp : x ^ 5 = 1 / 8 := by
      unfold x; rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    exact (pow_le_pow_iff_left₀ hx0 (by norm_num) (by decide : 5 ≠ 0)).mp (by rw [hp]; norm_num)
  set n := σ.τ - 1
  set A := σ.r' * (2 : ℝ) ^ (38 - 0.045 * σ.r' : ℝ)
  have hterm : ∀ i ∈ range (σ.I0 + 1), ∀ j ∈ range (σ.J0 + 1),
      σ.wt3 i j ^ 2 * σ.boxE i j ≤ A * (if n ≤ i + j then x ^ (i + j) else 0) := by
    intro i hi j hj
    rw [mem_range] at hi hj
    by_cases hτ : σ.τ < i + j + 2
    · rw [if_pos (show n ≤ i + j by unfold n; omega)]
      refine (σ.tail_box_sharp hb (by omega : i ≤ σ.I0) (by omega : j ≤ σ.J0) hτ).trans_eq ?_
      unfold A x
      rw [← rpow_natCast _ (i + j), ← rpow_mul (by norm_num), mul_assoc,
        ← rpow_add (by norm_num)]
      ring_nf
    · simp only [wt3, if_neg hτ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      split_ifs <;> positivity
  have hn1 : (σ.r' : ℝ) / 2 - 22 ≤ n := by
    have h : σ.r' ≤ 2 * (n + 22) := by unfold n τ; omega
    have : (σ.r' : ℝ) ≤ 2 * ((n : ℝ) + 22) := by exact_mod_cast h
    linarith
  have hn2 : 2 * (n : ℝ) ≤ σ.r' := by
    exact_mod_cast (show 2 * n ≤ σ.r' by unfold n τ; omega)
  have hfrac : (n + 1 + 1 / (1 - x)) / (1 - x) ≤ 4 * σ.r' := by
    have : 1 / (1 - x) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hgeo := geo2 hx0 (by linarith : x < 1) n (σ.I0 + 1) (σ.J0 + 1)
  have ht := σ.atoms_t_pos hb
  have hlog := logb_le_lin hr
  calc
    _ ≤ ∑ i ∈ range (σ.I0 + 1), ∑ j ∈ range (σ.J0 + 1),
          A * (if n ≤ i + j then x ^ (i + j) else 0) :=
        sum_le_sum fun i hi => sum_le_sum fun j hj => hterm i hi j hj
    _ ≤ A * (x ^ n * (4 * σ.r')) := by
        simp_rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hgeo.trans
          (mul_le_mul_of_nonneg_left hfrac (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ (2 * logb 2 σ.r' + (38 - 0.045 * σ.r') + (-0.6 * n) + 2) := by
        unfold A x
        rw [← rpow_natCast _ n, ← rpow_mul (by norm_num), rpow_add (by norm_num),
          rpow_add (by norm_num), rpow_add (by norm_num), mul_comm 2 (logb 2 _),
          rpow_mul (by norm_num) (logb 2 σ.r'), rpow_logb (by norm_num) (by norm_num) hr, rpow_two, rpow_two]
        ring
    _ ≤ (2 : ℝ) ^ (57 - logb 2 (t σ.h σ.m) * 20) :=
        rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hb.r_lo])
    _ = _ := by
        rw [rpow_sub (by norm_num), rpow_mul (by norm_num),
          rpow_logb (by norm_num) (by norm_num) ht]
        norm_num

end Young.Filler.Setup
