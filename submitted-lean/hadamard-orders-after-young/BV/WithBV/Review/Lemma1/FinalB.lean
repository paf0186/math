/- Source: claude-young-review, Review/Lemma1/FinalB.lean. -/
import WithBV.Review.Lemma1.FinalA

/-!
# Parameters for the o(1) form of Lemma 1

`L = log Y`, `N = floor(16 Y) + 1`, `P` a Bertrand prime in `(20N, 40N]`,
`w1 = L^C1` with `C1 = 20 * 2^19` and `w2 = L/100`.
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

noncomputable def Lg (X : ℕ) : ℝ := Real.log (Y X)

theorem Lg_eq (X : ℕ) : Lg X = Real.log X ^ (9 / 10 : ℝ) := by unfold Lg Y; rw [Real.log_exp]

theorem Y_eq (X : ℕ) : Y X = Real.exp (Lg X) := by unfold Lg; rw [Real.exp_log (Y_pos X)]

theorem tendsto_Lg : Tendsto Lg atTop atTop := by
  have : Lg = fun X : ℕ => Real.log X ^ (9 / 10 : ℝ) := funext Lg_eq
  rw [this]; exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_logX

theorem log_Lg (X : ℕ) (hX : 1 < Real.log X) : Real.log (Lg X) = 9 / 10 * Real.log (Real.log X) := by
  rw [Lg_eq, Real.log_rpow (by linarith)]

theorem ev_Δ_le : ∀ᶠ X : ℕ in atTop, (Δ X : ℝ) ≤ 4 * Real.log (Lg X) := by
  filter_upwards [ev_loglog_ge 3, tendsto_logX.eventually_gt_atTop 1] with X hl hX
  rw [log_Lg X hX]
  set ℓ := Real.log (Real.log X)
  set m := ⌈ℓ⌉₊
  have hm : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := le_trans (by linarith) (Nat.le_ceil ℓ)
    exact_mod_cast this
  have hmℓ : (m : ℝ) < ℓ + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc : 1 ≤ Nat.clog 2 m := by
    by_contra h
    have h0 : Nat.clog 2 m = 0 := by omega
    have := Nat.le_pow_clog (by norm_num : 1 < 2) m
    rw [h0] at this; simp at this; omega
  have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < m by omega)
  obtain ⟨d, hd⟩ : ∃ d, Nat.clog 2 m = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hc).symm⟩
  rw [hd, Nat.pred_succ] at h1
  have h2 : 2 ^ Nat.clog 2 m < 2 * m := by rw [hd, pow_succ]; omega
  have : (Δ X : ℝ) < 2 * m := by unfold Δ; exact_mod_cast h2
  linarith

/-- `N = floor(16 Y) + 1`. -/
noncomputable def Nn (X : ℕ) : ℕ := ⌊16 * Y X⌋₊ + 1

theorem Nn_ge (X : ℕ) : 16 * Y X ≤ Nn X := by
  unfold Nn; push_cast; linarith [Nat.lt_floor_add_one (16 * Y X)]

theorem Nn_le (X : ℕ) : (Nn X : ℝ) ≤ 16 * Y X + 1 := by
  unfold Nn; push_cast; linarith [Nat.floor_le (show 0 ≤ 16 * Y X by linarith [Y_pos X])]

theorem Nn_ne (X : ℕ) : 20 * Nn X ≠ 0 := by unfold Nn; omega

/-- A Bertrand prime in `(20N, 40N]`. -/
noncomputable def Pp (X : ℕ) : ℕ := (Nat.exists_prime_lt_and_le_two_mul _ (Nn_ne X)).choose

theorem Pp_spec (X : ℕ) : (Pp X).Prime ∧ 20 * Nn X < Pp X ∧ Pp X ≤ 2 * (20 * Nn X) :=
  (Nat.exists_prime_lt_and_le_two_mul _ (Nn_ne X)).choose_spec

instance (X : ℕ) : Fact (Pp X).Prime := ⟨(Pp_spec X).1⟩

theorem Pp_ne_two (X : ℕ) : Pp X ≠ 2 := by
  have := (Pp_spec X).2.1; unfold Nn at this; omega

theorem Pp_ge (X : ℕ) : 320 * Y X ≤ Pp X := by
  have h : (20 * Nn X : ℝ) < Pp X := by exact_mod_cast (Pp_spec X).2.1
  linarith [Nn_ge X]

theorem Pp_le (X : ℕ) (hY : 1 ≤ Y X) : (Pp X : ℝ) ≤ 680 * Y X := by
  have h : (Pp X : ℝ) ≤ 2 * (20 * Nn X) := by exact_mod_cast (Pp_spec X).2.2
  linarith [Nn_le X]

theorem twoN_le (X : ℕ) (hY : 1 ≤ Y X) : 2 * (Nn X : ℝ) + 1 ≤ 35 * Y X := by
  linarith [Nn_le X]

noncomputable def C1 : ℝ := 20 * 2 ^ 19

noncomputable def w1f (X : ℕ) : ℝ := Lg X ^ C1

noncomputable def w2f (X : ℕ) : ℝ := Lg X / 100

end Review.Lemma1
