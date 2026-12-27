/- Source: claude-young-review, Review/Lemma1/Asm3.lean. -/
import WithBV.Review.Lemma1.Asm2

/-!
# Assembly, part 3: concrete slot bounds and the bound for one `T_sigma`
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost ArithmeticFunction

/-- `e (1 + log floor w)^3`, the bound for `Lambda_w`. -/
noncomputable def Ew (w : ℝ) : ℝ := Real.exp 1 * (1 + Real.log ⌊w⌋₊) ^ 3

theorem Ew_nonneg (w : ℝ) : 0 ≤ Ew w := by
  unfold Ew
  have : 0 ≤ 1 + Real.log ⌊w⌋₊ := by have := Real.log_natCast_nonneg ⌊w⌋₊; linarith
  positivity

theorem Ew_mono {w1 w2 : ℝ} (h : ⌊w2⌋₊ ≤ ⌊w1⌋₊) (h2 : 1 ≤ ⌊w2⌋₊) : Ew w2 ≤ Ew w1 := by
  unfold Ew
  have a : Real.log ⌊w2⌋₊ ≤ Real.log ⌊w1⌋₊ :=
    Real.log_le_log (by exact_mod_cast (show 0 < ⌊w2⌋₊ by omega)) (by exact_mod_cast h)
  have b : 0 ≤ 1 + Real.log ⌊w2⌋₊ := by have := Real.log_natCast_nonneg ⌊w2⌋₊; linarith
  gcongr

/-- The target bound `log(15Y) + 2 Ew + 1`. -/
noncomputable def Btf (Y w : ℝ) : ℝ := Real.log (15 * Y) + 2 * Ew w + 1

theorem D_bound {c0 w Y : ℝ} (hY : 1 ≤ Y) (hw : 3 ≤ w)
    (hsc : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ cramer w n) (j : Fin 18) (n : ℤ) :
    ‖TDf c0 w Y j n‖ ≤ Btf Y w := by
  have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have e0 := Ew_nonneg w
  unfold TDf Btf
  by_cases hI : indI (jlo Y j) (jhi Y j) n = 0
  · rw [hI, mul_zero, norm_zero]; linarith
  · have hb := indI_pos hY j hI
    have hn := indI_mem hY j hI
    rw [norm_mul, norm_indI_eq hI, norm_one, mul_one]
    unfold diffT; rw [if_pos (by omega)]
    refine (norm_sub_le _ _).trans ?_
    have v1 : ‖((vonMangoldt n.toNat : ℝ) : ℂ)‖ ≤ Real.log (15 * Y) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      refine vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0 < n.toNat by omega)) ?_)
      have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by omega)
      rw [this]; linarith [hb.2]
    have v2 := (siegel_le hsc n.toNat (by omega)).trans
      (show 2 * cramer w n.toNat ≤ 2 * Ew w by unfold Ew; linarith [cramer_le w hw n.toNat])
    linarith

theorem Dind_bound {c0 w Y : ℝ} (hY : 1 ≤ Y) (hw : 3 ≤ w)
    (hsc : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ cramer w n) (j : Fin 18) (n : ℤ) :
    ‖diffT c0 w n * ind (X0f Y j) (H0f Y j) n‖ ≤ Btf Y w := by
  rw [ind_X0f]; exact D_bound hY hw hsc j n

theorem TA_bound {c0 w Y : ℝ} (hY : 1 ≤ Y) (hw : 3 ≤ w)
    (hsc : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ cramer w n) (j : Fin 18) (n : ℤ) :
    ‖TAf c0 w Y j n‖ ≤ Btf Y w := by
  have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have e0 := Ew_nonneg w
  unfold TAf Btf
  by_cases hI : indI (jlo Y j) (jhi Y j) n = 0
  · rw [hI, mul_zero, norm_zero]; linarith
  · have hn := indI_mem hY j hI
    rw [sub_mul]
    refine (norm_sub_le _ _).trans ?_
    have a1 := norm_wl_indI hY j n
    have a2 : ‖siegelModel c0 w n.toNat * indI (jlo Y j) (jhi Y j) n‖ ≤ 2 * Ew w := by
      rw [norm_mul, norm_indI_eq hI, norm_one, mul_one]
      exact (siegel_le hsc _ (by omega)).trans (by unfold Ew; linarith [cramer_le w hw n.toNat])
    linarith

theorem TS_bound {c0 w Y s : ℝ} (hY2 : 2 ≤ Y) (hs0 : 0 ≤ s)
    (hs : ∀ n : ℕ, 3 * Y ≤ n → ‖siegelModel c0 w n - cramer w n‖ ≤ s) (j : Fin 18) (n : ℤ) :
    ‖TSf c0 w Y j n‖ ≤ s := by
  have hY : 1 ≤ Y := by linarith
  unfold TSf
  by_cases hI : indI (jlo Y j) (jhi Y j) n = 0
  · rw [hI, mul_zero, norm_zero]; exact hs0
  · have hb := indI_pos hY j hI
    have hn := indI_mem hY j hI
    rw [norm_mul, norm_indI_eq hI, norm_one, mul_one]
    apply hs
    have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by omega)
    rw [this]; linarith [hb.1]

/-- The generalized von Neumann error of one slot. -/
noncomputable def Gerr (P N : ℕ) (Y B Bt c : ℝ) : ℝ :=
  (P : ℝ) ^ 7 * B ^ 17 * (c ^ (2 ^ 17) + 2 ^ 17 * (max Bt Bt) ^ (2 ^ 17) *
    ((2 * √(15 * Y) * Real.log (15 * Y)) / P)) ^ (1 / 2 ^ 17 : ℝ) + (2 * N + 1) ^ 6 * (B ^ 17 * Bt)

/-- The main constant of `main_term`. -/
noncomputable def M0c (Δ N : ℕ) (Y : ℝ) : ℂ :=
  (∑ x ∈ boxZ 7 N, Rg Y x) * ((2 : ℂ) ^ 18 * ((((2 * Δ : ℕ) : ℂ)) ^ 7)⁻¹ *
    (∑ t ∈ perBox (2 * Δ), cong Δ t))

/-- The main term error of `main_term`. -/
noncomputable def Merr (Δ N R : ℕ) : ℝ :=
  (2 ^ 18 * ∏ p ∈ primesIn 3 R, ((1 - 1 / (p : ℝ))⁻¹) ^ 18) *
    ((2 * N + 1) ^ 6 * (4 + 18 * (2 * (2 * (10 * (2 * Δ * ∏ p ∈ primesIn 3 R, p)) + 1))))

theorem sum18_le (f : Fin 18 → ℝ) (E : ℝ) (h : ∀ j, f j ≤ E) : ∑ j, f j ≤ 18 * E := by
  calc ∑ j, f j ≤ ∑ _j : Fin 18, E := sum_le_sum fun j _ => h j
    _ = 18 * E := by simp

end Review.Lemma1
