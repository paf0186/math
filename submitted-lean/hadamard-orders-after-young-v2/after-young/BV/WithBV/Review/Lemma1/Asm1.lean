/- Source: claude-young-review, Review/Lemma1/Asm1.lean. -/
import WithBV.Review.Lemma1.Sparse

/-!
# Assembly, part 1: slot identities and bounds
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost ArithmeticFunction

theorem Ssum_slot_congr (Δ N : ℕ) (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F G : ℤ → ℂ)
    (h : ∀ n, F n = G n) : Ssum Δ N (hyb W W' j F) = Ssum Δ N (hyb W W' j G) := by
  rw [funext h]

theorem Ssum_slot_zero (Δ N : ℕ) (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) :
    Ssum Δ N (hyb W W' j (fun _ => 0)) = 0 := by
  unfold Ssum
  refine sum_eq_zero fun x _ => ?_
  rw [prod_eq_zero (mem_univ j) (by simp [hyb]), mul_zero]

theorem Ssum_slot_neg (Δ N : ℕ) (W W' : Fin 18 → ℤ → ℂ) (j : Fin 18) (F : ℤ → ℂ) :
    Ssum Δ N (hyb W W' j (fun n => -F n)) = -Ssum Δ N (hyb W W' j F) := by
  have h := Ssum_slot_add Δ N W W' j F (fun n => -F n)
  have h0 : Ssum Δ N (hyb W W' j (fun n => F n + -F n)) = 0 := by
    rw [Ssum_slot_congr Δ N W W' j _ (fun _ => 0) (fun n => by ring), Ssum_slot_zero]
  rw [h0] at h
  linear_combination -h

theorem indI_pos {Y : ℝ} (hY : 1 ≤ Y) (j : Fin 18) {n : ℤ} (h : indI (jlo Y j) (jhi Y j) n ≠ 0) :
    3.6 * Y - 1 ≤ n ∧ (n : ℝ) ≤ 14.2 * Y - 1 := by
  have := indI_ne h
  unfold jlo jhi at this
  split_ifs at this <;> constructor <;> linarith [this.1, this.2]

theorem indI_mem {Y : ℝ} (hY : 1 ≤ Y) (j : Fin 18) {n : ℤ} (h : indI (jlo Y j) (jhi Y j) n ≠ 0) :
    1 ≤ n := by
  have := (indI_pos hY j h).1
  have : (1 : ℝ) ≤ n := by linarith
  exact_mod_cast this

/-- Non-prime slots: the box weights and the model weights agree. -/
theorem Wσ_eq_Wm_off (z R : ℕ) (hzR : z ≤ R) (Y : ℝ) (hY : 1 ≤ Y) (σ : Fin 4 × Fin 2 → Bool)
    (j : Fin 18) (hj : lamForm σ j = false) (n : ℤ) : Wσ z Y σ j n = Wm z R σ Y j n := by
  unfold Wσ Wm
  by_cases h : indI (jlo Y j) (jhi Y j) n = 0
  · rw [h, mul_zero, mul_zero]
  · have hn := indI_mem hY j h
    congr 1
    rw [hj]
    simp only [Bool.false_eq_true, if_false, wc]
    have e : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [Cz_eq_gp z R hzR n.toNat, ← e]
    simp only [onσ, hj, Bool.false_or]

/-- Prime slots: the model weight is the Cramer model. -/
theorem Wm_on (z : ℕ) (w : ℝ) (Y : ℝ) (hY : 1 ≤ Y) (σ : Fin 4 × Fin 2 → Bool) (j : Fin 18)
    (hj : lamForm σ j = true) (n : ℤ) :
    Wm z ⌊w⌋₊ σ Y j n = (cramer w n.toNat : ℂ) * indI (jlo Y j) (jhi Y j) n := by
  unfold Wm
  by_cases h : indI (jlo Y j) (jhi Y j) n = 0
  · rw [h, mul_zero, mul_zero]
  · have hn := indI_mem hY j h
    congr 2
    rw [cramer_eq]
    have e : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    rw [e]
    simp only [onσ, hj, Bool.true_or]

theorem lam_le_log (m : ℕ) : lam m ≤ Real.log m := by
  unfold lam; split_ifs
  · rfl
  · exact Real.log_natCast_nonneg m

theorem norm_wl_indI {Y : ℝ} (hY : 1 ≤ Y) (j : Fin 18) (n : ℤ) :
    ‖wl n * indI (jlo Y j) (jhi Y j) n‖ ≤ Real.log (15 * Y) := by
  by_cases h : indI (jlo Y j) (jhi Y j) n = 0
  · rw [h, mul_zero, norm_zero]; exact Real.log_nonneg (by linarith)
  · have hb := indI_pos hY j h
    have hn := indI_mem hY j h
    rw [norm_mul, indI_one (indI_ne h).1 (indI_ne h).2, norm_one, mul_one]
    unfold wl
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lam_nonneg _)]
    refine (lam_le_log _).trans (Real.log_le_log (by exact_mod_cast (show 0 < n.toNat by omega)) ?_)
    have : ((n.toNat : ℕ) : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ n by omega)
    rw [this]; linarith

end Review.Lemma1
