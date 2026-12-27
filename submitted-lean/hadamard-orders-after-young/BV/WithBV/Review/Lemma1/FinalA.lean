/- Source: claude-young-review, Review/Lemma1/FinalA.lean. -/
import WithBV.Review.Lemma1.Asm4
import WithBV.Review.Lemma1.Lim

/-!
# Final estimates: parameters and the error bound
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

theorem root_sum_le (k : ℕ) (a b S : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hS : 0 ≤ S) :
    (a ^ (2 ^ k) + 2 ^ k * b ^ (2 ^ k) * S) ^ (1 / 2 ^ k : ℝ) ≤
      a + 2 * b * S ^ (1 / 2 ^ k : ℝ) := by
  set n : ℝ := 1 / 2 ^ k
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hn0 : 0 ≤ n := by positivity
  have hn1 : n ≤ 1 := by simp only [n]; rw [div_le_one (by positivity)]; exact hk
  have a0 : 0 ≤ a ^ (2 ^ k) := by positivity
  have b0 : 0 ≤ 2 ^ k * b ^ (2 ^ k) * S := by positivity
  have e1 : ((2 ^ k : ℕ) : ℝ) * n = 1 := by simp only [n]; push_cast; field_simp
  refine (Real.rpow_add_le_add_rpow a0 b0 hn0 hn1).trans (add_le_add ?_ ?_)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ha, e1, Real.rpow_one]
  · rw [Real.mul_rpow (by positivity) hS, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast b, ← Real.rpow_mul hb, e1, Real.rpow_one]
    have e2 : ((2 : ℝ) ^ k) ^ n ≤ 2 := by
      rw [show ((2 : ℝ) ^ k) = (2 : ℝ) ^ (k : ℝ) by norm_cast, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) ^ ((k : ℝ) * n) ≤ 2 ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            simp only [n]
            rw [mul_one_div, div_le_one (by positivity)]
            have : k < 2 ^ k := Nat.lt_two_pow_self
            exact_mod_cast this.le
        _ = 2 := Real.rpow_one 2
    have : 0 ≤ S ^ n := Real.rpow_nonneg hS n
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e2 hb) this

theorem Gerr_le (P N : ℕ) (Y B Bt c : ℝ) (hP : 0 < (P : ℝ)) (hB : 0 ≤ B) (hBt : 0 ≤ Bt) (hc : 0 ≤ c)
    (hY : 1 ≤ Y) :
    Gerr P N Y B Bt c ≤ (P : ℝ) ^ 7 * B ^ 17 *
        (c + 2 * Bt * ((2 * √(15 * Y) * Real.log (15 * Y)) / P) ^ (1 / 2 ^ 17 : ℝ)) +
      (2 * N + 1) ^ 6 * (B ^ 17 * Bt) := by
  unfold Gerr
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [max_self]
  have : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  exact root_sum_le 17 c Bt _ hc hBt (by positivity)

/-! ## The main constant is real, nonnegative and `O(Y^7/Delta^6)` -/

noncomputable def M0r (Δ N : ℕ) (Y : ℝ) : ℝ :=
  (∑ x ∈ boxZ 7 N, (Rg Y x).re) * (2 ^ 18 * (((2 * Δ : ℕ) : ℝ) ^ 7)⁻¹ *
    (∑ t ∈ perBox (2 * Δ), (cong Δ t).re))

theorem Rg_real (Y : ℝ) (x : Fin 7 → ℤ) : Rg Y x = ((Rg Y x).re : ℂ) := by
  have : Rg Y x = (((if x 2 ≠ 0 then (1 : ℝ) else 0) *
      ∏ j, (if jlo Y j ≤ (psiZ Mf x j : ℝ) ∧ (psiZ Mf x j : ℝ) ≤ jhi Y j then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    unfold Rg hne indI
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    · split_ifs <;> simp
    · exact prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [this, Complex.ofReal_re]

theorem cong_real (Δ : ℕ) (t : Fin 7 → ℤ) : cong Δ t = ((cong Δ t).re : ℂ) := by
  rw [cong_eq]; split_ifs <;> simp

theorem M0c_eq (Δ N : ℕ) (Y : ℝ) : M0c Δ N Y = (M0r Δ N Y : ℂ) := by
  unfold M0c M0r
  conv_lhs => rw [sum_congr rfl fun x _ => Rg_real Y x, sum_congr rfl fun t _ => cong_real Δ t]
  push_cast; ring

theorem Rg_re_bounds (Y : ℝ) (x : Fin 7 → ℤ) : 0 ≤ (Rg Y x).re ∧ (Rg Y x).re ≤ 1 := by
  have : Rg Y x = (((if x 2 ≠ 0 then (1 : ℝ) else 0) *
      ∏ j, (if jlo Y j ≤ (psiZ Mf x j : ℝ) ∧ (psiZ Mf x j : ℝ) ≤ jhi Y j then (1 : ℝ) else 0) : ℝ) : ℂ) := by
    unfold Rg hne indI
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    congr 1
    · split_ifs <;> simp
    · exact prod_congr rfl fun j _ => by split_ifs <;> simp
  rw [this, Complex.ofReal_re]
  constructor
  · apply mul_nonneg (by split_ifs <;> norm_num)
    exact prod_nonneg fun j _ => by split_ifs <;> norm_num
  · apply mul_le_one₀ (by split_ifs <;> norm_num) (prod_nonneg fun j _ => by split_ifs <;> norm_num)
    exact prod_le_one (fun j _ => by split_ifs <;> norm_num) (fun j _ => by split_ifs <;> norm_num)

theorem cong_re_nonneg (Δ : ℕ) (t : Fin 7 → ℤ) : 0 ≤ (cong Δ t).re := by
  rw [cong_eq]; split_ifs <;> simp

theorem M0r_nonneg (Δ N : ℕ) (Y : ℝ) : 0 ≤ M0r Δ N Y := by
  unfold M0r
  exact mul_nonneg (sum_nonneg fun x _ => (Rg_re_bounds Y x).1)
    (mul_nonneg (by positivity) (sum_nonneg fun t _ => cong_re_nonneg Δ t))

theorem M0r_le (Δ N : ℕ) (hΔ : 1 ≤ Δ) (Y : ℝ) :
    M0r Δ N Y ≤ (2 * N + 1) ^ 7 * 2 ^ 17 / (Δ : ℝ) ^ 6 := by
  unfold M0r
  have h1 : ∑ x ∈ boxZ 7 N, (Rg Y x).re ≤ (2 * N + 1) ^ 7 := by
    calc ∑ x ∈ boxZ 7 N, (Rg Y x).re ≤ ∑ _x ∈ boxZ 7 N, (1 : ℝ) :=
          sum_le_sum fun x _ => (Rg_re_bounds Y x).2
      _ = (2 * N + 1) ^ 7 := by rw [sum_const, card_boxZ, nsmul_eq_mul, mul_one]; push_cast; ring
  have h2 := cong_sum_le Δ hΔ
  have hD : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have e : (((2 * Δ : ℕ) : ℝ) ^ 7)⁻¹ = 1 / (128 * (Δ : ℝ) ^ 7) := by push_cast; ring
  rw [e]
  have s0 : 0 ≤ ∑ t ∈ perBox (2 * Δ), (cong Δ t).re := sum_nonneg fun t _ => cong_re_nonneg Δ t
  have r0 : 0 ≤ ∑ x ∈ boxZ 7 N, (Rg Y x).re := sum_nonneg fun x _ => (Rg_re_bounds Y x).1
  calc (∑ x ∈ boxZ 7 N, (Rg Y x).re) * (2 ^ 18 * (1 / (128 * (Δ : ℝ) ^ 7)) *
        ∑ t ∈ perBox (2 * Δ), (cong Δ t).re)
      ≤ (2 * N + 1) ^ 7 * (2 ^ 18 * (1 / (128 * (Δ : ℝ) ^ 7)) * (64 * Δ)) := by
        apply mul_le_mul h1 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * N + 1) ^ 7 * 2 ^ 17 / (Δ : ℝ) ^ 6 := by field_simp; ring

end Review.Lemma1
