import Completions.Kolpakov
import ButsonTowers.ShortIntervalOrders
import ButsonTowers.ShortIntervalLogGrowth
import Young.Three.Top

namespace Completions

open Filter Matrix
open ButsonTowers (HadamardExists)
open ButsonTowers.ShortIntervalBound
open ButsonTowers.ShortIntervalLengths

theorem real_hadamard_of_rational {n : ℕ} (h : HadamardExists n) : Young.H n := by
  obtain ⟨A, hn, hs, hA⟩ := h
  let R : Matrix (Fin n) (Fin n) ℝ := A.map (↑)
  refine ⟨R, Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_⟩
  · intro i j
    rcases hs i j with he | he <;> simp [R, he, Unitary.mem_iff]
  · ext i j
    have he := congrFun (congrFun hA i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin, smul_eq_mul] at he
    simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      star_trivial, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] at he ⊢ <;>
      exact_mod_cast he
  · apply IsRegular.of_ne_zero
    simpa using hn.ne'

theorem hadamard_mul {m n : ℕ} (hm : Young.H m) (hn : Young.H n) :
    Young.H (m * n) := by
  obtain ⟨A, hA⟩ := hm
  obtain ⟨B, hB⟩ := hn
  let e : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  exact ⟨(A.kronecker B).submatrix e e, (Matrix.isHadamard_submatrix_equiv_iff e e).2 (hA.kronecker hB)⟩

/-- The Walsh matrices are the iterated tensors of the order two matrix. -/
theorem walsh_order (k : ℕ) : Young.H (2 ^ k) :=
  real_hadamard_of_rational (ButsonTowers.ShortIntervals.walsh k)

/-- Kolpakov 2612.00445v3, Corollary 2, the binary-logarithm formulation. -/
theorem kolpakov_corollary_two :
    (∃ C : ℕ, ∀ᶠ x : ℝ in atTop, ∃ h : ℕ,
      Young.H h ∧ 0 < (h : ℝ) - x ∧ (h : ℝ) - x ≤ (2 : ℝ) ^ (C * 3 ^ logStar x)) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, ∃ h : ℕ,
      Young.H h ∧ 0 < (h : ℝ) - x ∧ (h : ℝ) - x ≤ ((Real.logb 2)^[r] x) ^ ε) := by
  obtain ⟨C, hC⟩ := hadamard_orders_in_short_intervals Young.threeLogSmooth
  have gap : ∀ᶠ x : ℝ in atTop, ∃ h : ℕ,
      Young.H h ∧ 0 < (h : ℝ) - x ∧ (h : ℝ) - x ≤ (2 : ℝ) ^ (C * 3 ^ logStar x) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    obtain ⟨h, hh, hlo, hup⟩ := hC x hx
    exact ⟨h, real_hadamard_of_rational hh, by linarith, by linarith⟩
  refine ⟨⟨C, gap⟩, ?_⟩
  intro r _ ε hε
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / ε)
  have hpone : 1 ≤ (p : ℝ) * ε := by
    have := (div_lt_iff₀ hε).1 hp
    linarith
  filter_upwards [gap, eventually_gap_pow_le_iterated_log C p r] with x hx hpow
  obtain ⟨h, hh, hlo, hup⟩ := hx
  set g : ℝ := 2 ^ (C * 3 ^ logStar x)
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num)
  have hlog : g ≤ ((Real.logb 2)^[r] x) ^ ε := by
    calc
      g = g ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ g ^ ((p : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hg hpone
      _ = (g ^ p) ^ ε := by rw [Real.rpow_mul (by positivity : 0 ≤ g), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hpow hε.le
  exact ⟨h, hh, hlo, hup.trans hlog⟩

theorem kolpakov_proved : Kolpakov := by
  intro ε hε
  have hgap := kolpakov_corollary_two.2 1 le_rfl (ε / 2) (by positivity)
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_ge_atTop (1 / Real.log 2))
  filter_upwards [hcast.eventually hgap, hlog, eventually_gt_atTop (1 : ℕ)] with n hn hl hn1
  simp only [Function.iterate_one] at hn
  obtain ⟨h, hh, hd, hbound⟩ := hn
  have hn' : n < h := by exact_mod_cast (sub_pos.mp hd)
  obtain ⟨d, he⟩ := Nat.exists_eq_add_of_le hn'.le
  have hlo : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have hb : Real.logb 2 n ≤ (Real.log n) ^ (2 : ℕ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    change 1 / Real.log 2 ≤ Real.log n at hl
    have hmul := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).1 hl
    nlinarith [mul_le_mul_of_nonneg_left hmul hlo.le]
  have hlog_bound := Real.rpow_le_rpow
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1.le)) hb (by positivity : 0 ≤ ε / 2)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlo.le] at hlog_bound
  rw [show ((2 : ℕ) : ℝ) * (ε / 2) = ε by ring] at hlog_bound
  refine ⟨d, by omega, ?_, he ▸ hh⟩
  rw [he, Nat.cast_add, add_sub_cancel_left] at hbound
  exact hbound.trans hlog_bound

end Completions
