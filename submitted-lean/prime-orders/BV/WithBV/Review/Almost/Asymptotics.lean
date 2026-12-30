/- Source: claude-young-review, Review/Almost/Asymptotics.lean. -/
import WithBV.Review.Almost.Defs

/-! Elementary size facts about the parameters of almost.tex, eventually in `X`. -/

open Filter Real

namespace Review.Almost

theorem tendsto_loglog : Tendsto (fun X : ℕ => log (log (X : ℝ))) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

theorem tendsto_logX : Tendsto (fun X : ℕ => log (X : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem ev_loglog_ge (c : ℝ) : ∀ᶠ X : ℕ in atTop, c ≤ log (log (X : ℝ)) :=
  tendsto_loglog.eventually_ge_atTop c

theorem le_Δ (X : ℕ) : log (log (X : ℝ)) ≤ Δ X := by
  unfold Δ
  have h1 := Nat.le_ceil (log (log (X : ℝ)))
  have h2 : ⌈log (log (X : ℝ))⌉₊ ≤ 2 ^ Nat.clog 2 ⌈log (log (X : ℝ))⌉₊ :=
    Nat.le_pow_clog (by norm_num) _
  calc log (log (X : ℝ)) ≤ ⌈log (log (X : ℝ))⌉₊ := h1
    _ ≤ _ := by exact_mod_cast h2

theorem Δ_pos (X : ℕ) : 0 < Δ X := by unfold Δ; positivity

theorem Y_pos (X : ℕ) : 0 < Y X := exp_pos _

theorem M_pos (X : ℕ) : 0 < M X := by
  unfold M; have := Δ_pos X; have := Y_pos X; positivity

/-- `2^k <= log log X` makes `2^k` divide `Delta`. -/
theorem pow_dvd_Δ {X k : ℕ} (hk : (2 : ℝ) ^ k ≤ log (log (X : ℝ))) : 2 ^ k ∣ Δ X := by
  have h : (2 : ℝ) ^ k ≤ (Δ X : ℝ) := hk.trans (le_Δ X)
  unfold Δ at h ⊢
  have h' : 2 ^ k ≤ 2 ^ Nat.clog 2 ⌈log (log (X : ℝ))⌉₊ := by exact_mod_cast h
  exact pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by norm_num)).mp h')

theorem even_Δ {X : ℕ} (h : 2 ≤ log (log (X : ℝ))) : Even (Δ X) := by
  have := pow_dvd_Δ (X := X) (k := 1) (by simpa using h)
  simpa [even_iff_two_dvd] using this

/-- `log 71 + 2 l^(9/10) < l` for large `l`. -/
theorem ev_Y_sq : ∀ᶠ X : ℕ in atTop, 71 * Y X ^ 2 < X := by
  filter_upwards [tendsto_logX.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℝ)),
    eventually_gt_atTop 0] with X hl hX
  set l := log (X : ℝ)
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have split : l ^ (9 / 10 : ℝ) * l ^ (1 / 10 : ℝ) = l := by
    rw [← rpow_add l0]; norm_num
  have ten : (10 : ℝ) ≤ l ^ (1 / 10 : ℝ) := by
    have := rpow_le_rpow (by positivity) hl (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← rpow_mul (by norm_num), show (10 : ℝ) * (1 / 10) = 1 by norm_num, rpow_one] at this
  have p0 : 0 ≤ l ^ (9 / 10 : ℝ) := rpow_nonneg l0.le _
  have small : 2 * l ^ (9 / 10 : ℝ) ≤ l / 5 := by nlinarith
  have big : (10 : ℝ) ≤ l := le_trans (by
    have : (10 : ℝ) ^ (1 : ℝ) ≤ (10 : ℝ) ^ (10 : ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa using this) hl
  have l71 : log 71 < 5 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    have := add_one_le_exp (5 : ℝ)
    have : (71 : ℝ) < exp 5 := by
      have h := exp_one_gt_d9
      have e5 : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
      rw [e5]; nlinarith [pow_le_pow_left₀ (by norm_num) h.le 5]
    exact this
  have key : log (71 * Y X ^ 2) < log X := by
    rw [log_mul (by norm_num) (by have := Y_pos X; positivity), log_pow, Y, log_exp]
    push_cast; linarith
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  exact (log_lt_log_iff (by have := Y_pos X; positivity) hX').mp key

end Review.Almost
