/- Source: claude-young-review, Review/Lemma1/FinalG.lean. -/
import WithBV.Review.Lemma1.FinalF

/-!
# The concrete parameters in the shapes of `inner_bound`
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

theorem C1_pos : (1 : ℝ) ≤ C1 := by unfold C1; norm_num

theorem Ew_le_log {L : ℝ} (L1 : 1 ≤ L) (hL : 1 ≤ Real.log L) :
    Ew (L ^ C1) ≤ Real.exp 1 * (2 * C1) ^ 3 * Real.log L ^ 3 := by
  have hw : 1 ≤ L ^ C1 := Real.one_le_rpow L1 (by linarith [C1_pos])
  have f1 : 1 ≤ ⌊L ^ C1⌋₊ := Nat.le_floor (by exact_mod_cast hw)
  have f0 : (0 : ℝ) < ⌊L ^ C1⌋₊ := by exact_mod_cast f1
  have l1 : Real.log ⌊L ^ C1⌋₊ ≤ C1 * Real.log L := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log f0 (Nat.floor_le (by linarith))
  have l0 : 0 ≤ Real.log ⌊L ^ C1⌋₊ := Real.log_natCast_nonneg _
  have : 1 + Real.log ⌊L ^ C1⌋₊ ≤ 2 * C1 * Real.log L := by nlinarith [C1_pos]
  unfold Ew
  calc Real.exp 1 * (1 + Real.log ⌊L ^ C1⌋₊) ^ 3 ≤ Real.exp 1 * (2 * C1 * Real.log L) ^ 3 := by
        gcongr
    _ = Real.exp 1 * (2 * C1) ^ 3 * Real.log L ^ 3 := by ring

theorem two_pow_a : (2 : ℝ) ^ (-(17 : ℕ) - 2 : ℝ) = 1 / 2 ^ 19 := by
  rw [show (-(17 : ℕ) - 2 : ℝ) = -((19 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div]

theorem c1_conv {L CT cT : ℝ} (hL : 1 ≤ L) :
    CT * ((L ^ C1) ^ (-((2 : ℝ) ^ (-(17 : ℕ) - 2 : ℝ))) + Real.exp (-(L ^ cT))) =
      CT * L ^ (-20 : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) := by
  rw [two_pow_a, ← Real.rpow_mul (by linarith)]
  have : C1 * -(1 / 2 ^ 19) = (-20 : ℝ) := by unfold C1; norm_num
  rw [this]; simp; ring

theorem c2_conv {L CT cT : ℝ} (hL : 1 ≤ L) :
    CT * ((L / 100) ^ (-((2 : ℝ) ^ (-(17 : ℕ) - 2 : ℝ))) + Real.exp (-(L ^ cT))) =
      CT * 100 ^ (1 / 2 ^ 19 : ℝ) * L ^ (-(1 / 2 ^ 19) : ℝ) +
        CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) := by
  rw [two_pow_a, Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 100)]
  simp; ring

noncomputable def ε1 : ℝ := 1 / (2 * C1)

theorem ε1_pos : 0 < ε1 := by unfold ε1; have := C1_pos; positivity

theorem ε1_le : ε1 ≤ 1 / 2 := by
  unfold ε1; have := C1_pos
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

theorem w1_neg {L : ℝ} (hL : 1 ≤ L) : (L ^ C1) ^ (-ε1) = L ^ (-(1 / 2) : ℝ) := by
  rw [← Real.rpow_mul (by linarith)]
  congr 1; unfold ε1; have := C1_pos; field_simp

theorem w2_neg {L : ℝ} (hL : 100 ≤ L) : L ^ (-(1 / 2) : ℝ) ≤ (L / 100) ^ (-ε1) := by
  have h1 : L ^ (-(1 / 2) : ℝ) ≤ L ^ (-ε1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [ε1_le])
  have h2 : L ^ (-ε1) ≤ (L / 100) ^ (-ε1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith [ε1_pos])
  exact h1.trans h2

theorem s_conv {L E w cS : ℝ} (hL : 1 ≤ L) (hE0 : 0 ≤ E) (hE : E ≤ L) (hcS : 0 ≤ cS)
    (hw : L ^ (-(1 / 2) : ℝ) ≤ w) :
    E * (3 * Real.exp L) ^ (-(cS * w)) ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))) := by
  have hw0 : 0 ≤ w := (Real.rpow_nonneg (by linarith) _).trans hw
  have x0 : 0 ≤ cS * w := mul_nonneg hcS hw0
  have h1 : (3 * Real.exp L) ^ (-(cS * w)) ≤ Real.exp L ^ (-(cS * w)) :=
    Real.rpow_le_rpow_of_nonpos (Real.exp_pos L) (by linarith [Real.exp_pos L]) (by linarith)
  have h2 : Real.exp L ^ (-(cS * w)) = Real.exp (L * -(cS * w)) := (Real.exp_mul L _).symm
  have h3 : L ^ (1 / 2 : ℝ) = L * L ^ (-(1 / 2) : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 + -(1 / 2) by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
    norm_num
  have h4 : Real.exp (L * -(cS * w)) ≤ Real.exp (-(cS * L ^ (1 / 2 : ℝ))) := by
    apply Real.exp_le_exp.mpr
    rw [h3]
    have : cS * (L * L ^ (-(1 / 2) : ℝ)) ≤ cS * (L * w) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by linarith)) hcS
    nlinarith
  rw [pow_one]
  calc E * (3 * Real.exp L) ^ (-(cS * w)) ≤ L * Real.exp (L * -(cS * w)) := by
        rw [← h2]; exact mul_le_mul hE h1 (Real.rpow_nonneg (by positivity) _) (by linarith)
    _ ≤ L * Real.exp (-(cS * L ^ (1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h4 (by linarith)

theorem jbounds {Y : ℝ} (hY : 0 ≤ Y) (j : Fin 18) :
    3.6 * Y - 1 ≤ jlo Y j ∧ jlo Y j ≤ 14 * Y ∧ 0.2 * Y ≤ jhi Y j - jlo Y j ∧
      jhi Y j - jlo Y j ≤ 0.6 * Y := by
  unfold jlo jhi
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem X0H0 {Y : ℝ} (hY : 4 ≤ Y) (j : Fin 18) :
    Y ≤ X0f Y j ∧ X0f Y j ≤ 14 * Y ∧ 0.2 * Y ≤ H0f Y j ∧ H0f Y j ≤ X0f Y j := by
  obtain ⟨a1, a2, a3, a4⟩ := jbounds (by linarith) j
  have c1 := Int.le_ceil (jlo Y j)
  have c2 := Int.ceil_lt_add_one (jlo Y j)
  unfold H0f X0f
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem tera_apply {c0 cT CT : ℝ}
    (hT : ∀ X H w : ℝ, 2 ≤ X ^ (5 / 8 + 1 / 8 : ℝ) → X ^ (5 / 8 + 1 / 8 : ℝ) ≤ H → H ≤ X →
      2 ≤ w → w ≤ Real.exp (Real.log X ^ (1 / 10 : ℝ)) →
      normI 17 X H (diffT c0 w) ≤ CT * (w ^ (-((2 : ℝ) ^ (-((17 : ℕ) : ℝ) - 2))) +
        Real.exp (-(Real.log X ^ cT))))
    (hcT : 0 < cT) (hCT : 0 ≤ CT) {Y : ℝ} (hY : 70 ^ 4 ≤ Y) {w : ℝ} (hw2 : 2 ≤ w)
    (hw : w ≤ Real.exp (Real.log Y ^ (1 / 10 : ℝ))) (j : Fin 18) :
    normI 17 (X0f Y j) (H0f Y j) (diffT c0 w) ≤
      CT * (w ^ (-((2 : ℝ) ^ (-((17 : ℕ) : ℝ) - 2))) + Real.exp (-(Real.log Y ^ cT))) := by
  obtain ⟨x1, x2, h1, h2⟩ := X0H0 (Y := Y) (by linarith) j
  set X0 := X0f Y j
  set H0 := H0f Y j
  have Y0 : 0 < Y := by linarith
  have X00 : 0 < X0 := by linarith
  have e : (5 / 8 + 1 / 8 : ℝ) = 3 / 4 := by norm_num
  have lY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have lYX : Real.log Y ≤ Real.log X0 := Real.log_le_log Y0 x1
  have t := hT X0 H0 w ?_ ?_ h2 hw2 ?_
  · refine t.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hCT)
    apply Real.exp_le_exp.mpr
    have := Real.rpow_le_rpow lY lYX hcT.le
    linarith
  · rw [e]
    have s4 : √4 = (2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.sqrt_eq_rpow, s4]
      _ ≤ X0 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
      _ ≤ X0 ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · rw [e]
    have q1 : X0 ^ (3 / 4 : ℝ) ≤ (14 * Y) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow X00.le x2 (by norm_num)
    have q2 : (14 * Y) ^ (3 / 4 : ℝ) ≤ 14 * Y ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) Y0.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg Y0.le _)
      calc (14 : ℝ) ^ (3 / 4 : ℝ) ≤ 14 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 14 := Real.rpow_one 14
    have q3 : (70 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      calc (70 : ℝ) = ((70 : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
    have q4 : Y = Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add Y0]; norm_num
    have q5 : 0 ≤ Y ^ (3 / 4 : ℝ) := Real.rpow_nonneg Y0.le _
    nlinarith
  · refine hw.trans (Real.exp_le_exp.mpr ?_)
    exact Real.rpow_le_rpow lY lYX (by norm_num)

end Review.Lemma1
