/- Source: claude-young-review, Review/Lemma1/FinalE.lean. -/
import WithBV.Review.Lemma1.FinalD

/-!
# Combining the error terms

Each error term of `sigma_bound`, times `Delta^6 / Y^7`, is at most
`A L^(-2^-20) + B L^61 exp(-b0 L^c0)`.
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

/-- The bracket of `gerr_piece`. -/
noncomputable def gfun (L c : ℝ) : ℝ :=
  680 ^ 7 * c + 680 ^ 7 * 4 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L ^ (1 : ℝ)))) +
    70 * 35 ^ 6 * (L ^ 1 * Real.exp (-(1 * L ^ (1 : ℝ))))

theorem to61 {L b c b0 c0 : ℝ} (hL : 1 ≤ L) (m : ℕ) (hm : 23 + m ≤ 61) (hb0 : 0 ≤ b0) (hb : b0 ≤ b)
    (hc : c0 ≤ c) :
    L ^ (23 + m) * Real.exp (-(b * L ^ c)) ≤ L ^ 61 * Real.exp (-(b0 * L ^ c0)) :=
  mul_le_mul (pow_mono_L hL hm) (exp_cmp hL hb0 hb hc) (Real.exp_pos _).le
    (pow_nonneg (by linarith) _)

theorem Lneg {L : ℝ} (hL : 1 ≤ L) : L ^ (-1 : ℝ) ≤ L ^ (-(1 / 2 ^ 20) : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-- The `B^17 g(c)` part with linear `B` and `c` of the step A shape. -/
theorem g_lin {L Δ B c K CT cT b0 c0 : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L)
    (hB0 : 0 ≤ B) (hB : B ≤ K * L) (hK : 0 ≤ K) (hCT : 0 ≤ CT) (hc0 : 0 ≤ c)
    (hc : c ≤ CT * L ^ (-20 : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))))
    (hb0 : 0 ≤ b0) (hb1 : b0 ≤ 1 / 2 ^ 18) (hc1 : c0 ≤ cT) (hc2 : c0 ≤ 1) :
    Δ ^ 6 * (B ^ 17 * gfun L c) ≤ 680 ^ 7 * (4 ^ 6 * 2 ^ 180 * K ^ 17 * CT) * L ^ (-(1 / 2 ^ 20) : ℝ) +
      4 ^ 6 * K ^ 17 * (680 ^ 7 * CT + 680 ^ 7 * 4 + 70 * 35 ^ 6) *
        (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by
  have hb1' : b0 ≤ 1 := hb1.trans (by norm_num)
  have Lp : ∀ r : ℝ, 0 ≤ L ^ r := fun r => Real.rpow_nonneg (by linarith) r
  have ce0 : 0 ≤ CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) := by positivity
  have p1 := poly_lin hL hΔ0 hΔ hB0 hB (mul_nonneg hCT (Lp _)) le_rfl hK hCT
  have e1 := exp_term 0 hL hΔ0 hΔ hB0 hB ce0 le_rfl hK
  have e2 := exp_term 2 hL hΔ0 hΔ hB0 hB (by positivity) (one_mul _).symm.le hK
    (b := 1 / 2 ^ 18) (c := 1)
  have e3 := exp_term 1 hL hΔ0 hΔ hB0 hB (by positivity) (one_mul _).symm.le hK
    (b := 1) (c := 1)
  have z1 := to61 hL 0 (by norm_num) hb0 hb1' hc1
  have z2 := to61 hL 2 (by norm_num) hb0 hb1 hc2
  have z3 := to61 hL 1 (by norm_num) hb0 hb1' hc2
  have l1 := Lneg hL
  have k0 : 0 ≤ Δ ^ 6 * B ^ 17 := by positivity
  have hcc : Δ ^ 6 * B ^ 17 * c ≤ Δ ^ 6 * B ^ 17 * (CT * L ^ (-20 : ℝ)) +
      Δ ^ 6 * B ^ 17 * (CT * (L ^ 0 * Real.exp (-(1 * L ^ cT)))) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hc k0
  have a0 : 0 ≤ 4 ^ 6 * 2 ^ 180 * K ^ 17 * CT := by positivity
  have a1 : 0 ≤ 4 ^ 6 * K ^ 17 * CT := by positivity
  have a2 : 0 ≤ 4 ^ 6 * K ^ 17 * (1 : ℝ) := by positivity
  have q1 := mul_le_mul_of_nonneg_left l1 a0
  have q2 := mul_le_mul_of_nonneg_left z1 a1
  have q3 := mul_le_mul_of_nonneg_left z2 a2
  have q4 := mul_le_mul_of_nonneg_left z3 a2
  have eq : Δ ^ 6 * (B ^ 17 * gfun L c) = 680 ^ 7 * (Δ ^ 6 * B ^ 17 * c) +
      680 ^ 7 * 4 * (Δ ^ 6 * B ^ 17 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L ^ (1 : ℝ))))) +
      70 * 35 ^ 6 * (Δ ^ 6 * B ^ 17 * (L ^ 1 * Real.exp (-(1 * L ^ (1 : ℝ))))) := by
    unfold gfun; ring
  rw [eq]
  linear_combination 680 ^ 7 * hcc + 680 ^ 7 * p1 + 680 ^ 7 * e1 + 680 ^ 7 * 4 * e2 +
    70 * 35 ^ 6 * e3 + 680 ^ 7 * q1 + 680 ^ 7 * q2 + 680 ^ 7 * 4 * q3 + 70 * 35 ^ 6 * q4

/-- The `B^17 g(c)` part with polylogarithmic `B` and `c` of the step B shape. -/
theorem g_log {L Δ B c K K1 M CT CT2 cT b0 c0 : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ 4 * Real.log L) (hB0 : 0 ≤ B) (hB : B ≤ K * L) (hB1 : B ≤ K1 * Real.log L ^ 3)
    (hK : 0 ≤ K) (hK1 : 0 ≤ K1) (hCT : 0 ≤ CT) (hCT2 : 0 ≤ CT2) (hc0 : 0 ≤ c)
    (hM : Real.log L ^ 57 ≤ M * L ^ ((57 : ℕ) / 2 ^ 30 : ℝ))
    (hc : c ≤ CT2 * L ^ (-(1 / 2 ^ 19) : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))))
    (hb0 : 0 ≤ b0) (hb1 : b0 ≤ 1 / 2 ^ 18) (hc1 : c0 ≤ cT) (hc2 : c0 ≤ 1) :
    Δ ^ 6 * (B ^ 17 * gfun L c) ≤ 680 ^ 7 * (4 ^ 6 * K1 ^ 17 * M * CT2) * L ^ (-(1 / 2 ^ 20) : ℝ) +
      4 ^ 6 * K ^ 17 * (680 ^ 7 * CT + 680 ^ 7 * 4 + 70 * 35 ^ 6) *
        (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by
  have hb1' : b0 ≤ 1 := hb1.trans (by norm_num)
  have Lp : ∀ r : ℝ, 0 ≤ L ^ r := fun r => Real.rpow_nonneg (by linarith) r
  have ce0 : 0 ≤ CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))) := by positivity
  have p1 := poly_log (e := 1 / 2 ^ 20) (d := 1 / 2 ^ 19) hL hΔ0 hΔ hB0 hB1
    (mul_nonneg hCT2 (Lp _)) le_rfl hK1 hCT2 hM (by norm_num)
  have e1 := exp_term 0 hL hΔ0 hΔ hB0 hB ce0 le_rfl hK
  have e2 := exp_term 2 hL hΔ0 hΔ hB0 hB (by positivity) (one_mul _).symm.le hK
    (b := 1 / 2 ^ 18) (c := 1)
  have e3 := exp_term 1 hL hΔ0 hΔ hB0 hB (by positivity) (one_mul _).symm.le hK
    (b := 1) (c := 1)
  have z1 := to61 hL 0 (by norm_num) hb0 hb1' hc1
  have z2 := to61 hL 2 (by norm_num) hb0 hb1 hc2
  have z3 := to61 hL 1 (by norm_num) hb0 hb1' hc2
  have k0 : 0 ≤ Δ ^ 6 * B ^ 17 := by positivity
  have hcc : Δ ^ 6 * B ^ 17 * c ≤ Δ ^ 6 * B ^ 17 * (CT2 * L ^ (-(1 / 2 ^ 19) : ℝ)) +
      Δ ^ 6 * B ^ 17 * (CT * (L ^ 0 * Real.exp (-(1 * L ^ cT)))) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hc k0
  have a1 : 0 ≤ 4 ^ 6 * K ^ 17 * CT := by positivity
  have a2 : 0 ≤ 4 ^ 6 * K ^ 17 * (1 : ℝ) := by positivity
  have q2 := mul_le_mul_of_nonneg_left z1 a1
  have q3 := mul_le_mul_of_nonneg_left z2 a2
  have q4 := mul_le_mul_of_nonneg_left z3 a2
  have eq : Δ ^ 6 * (B ^ 17 * gfun L c) = 680 ^ 7 * (Δ ^ 6 * B ^ 17 * c) +
      680 ^ 7 * 4 * (Δ ^ 6 * B ^ 17 * (L ^ 2 * Real.exp (-(1 / 2 ^ 18 * L ^ (1 : ℝ))))) +
      70 * 35 ^ 6 * (Δ ^ 6 * B ^ 17 * (L ^ 1 * Real.exp (-(1 * L ^ (1 : ℝ))))) := by
    unfold gfun; ring
  rw [eq]
  linear_combination 680 ^ 7 * hcc + 680 ^ 7 * p1 + 680 ^ 7 * e1 + 680 ^ 7 * 4 * e2 +
    70 * 35 ^ 6 * e3 + 680 ^ 7 * q2 + 680 ^ 7 * 4 * q3 + 70 * 35 ^ 6 * q4

/-- The Siegel correction terms. -/
theorem s_lin {L Δ B s K cS b0 c0 : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L)
    (hB0 : 0 ≤ B) (hB : B ≤ K * L) (hK : 0 ≤ K) (hs0 : 0 ≤ s)
    (hs : s ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))))
    (hb0 : 0 ≤ b0) (hb : b0 ≤ cS) (hc : c0 ≤ 1 / 2) :
    Δ ^ 6 * (B ^ 17 * s) ≤ 4 ^ 6 * K ^ 17 * (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by
  have e := exp_term 1 hL hΔ0 hΔ hB0 hB hs0 (E := 1) (by rw [one_mul]; exact hs) hK
  have z := to61 hL 1 (by norm_num) hb0 hb hc
  have a2 : 0 ≤ 4 ^ 6 * K ^ 17 * (1 : ℝ) := by positivity
  have q := mul_le_mul_of_nonneg_left z a2
  linear_combination e + q

/-- The main term error. -/
theorem m_lin {L Δ Cm b0 c0 : ℝ} (hL : 1 ≤ L) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ L) (hCm : 0 ≤ Cm)
    (hb0 : 0 ≤ b0) (hb : b0 ≤ 1 / 2) (hc : c0 ≤ 1) :
    Δ ^ 6 * (Cm * (L ^ 55 * Real.exp (-(1 / 2 * L ^ (1 : ℝ))))) ≤
      Cm * (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by
  have d6 : Δ ^ 6 ≤ L ^ 6 := pow_le_pow_left₀ hΔ0 hΔ 6
  have z := exp_cmp hL hb0 hb hc (c := 1)
  have L0 : 0 ≤ L := by linarith
  calc Δ ^ 6 * (Cm * (L ^ 55 * Real.exp (-(1 / 2 * L ^ (1 : ℝ)))))
      ≤ L ^ 6 * (Cm * (L ^ 55 * Real.exp (-(1 / 2 * L ^ (1 : ℝ))))) :=
        mul_le_mul_of_nonneg_right d6 (by positivity)
    _ = Cm * (L ^ 61 * Real.exp (-(1 / 2 * L ^ (1 : ℝ)))) := by ring
    _ ≤ Cm * (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by gcongr

end Review.Lemma1
