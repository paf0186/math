/- Source: claude-young-review, Review/Lemma1/FinalF.lean. -/
import WithBV.Review.Lemma1.FinalE

/-!
# The total error of `sigma_bound` against `Y^7 / Delta^6`
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

/-- The error of `sigma_bound` divided by `Y^7`. -/
noncomputable def Inner (L BA BB c1 c2 s1 s2 Cm : ℝ) : ℝ :=
  18 * (BA ^ 17 * gfun L c1 + 35 ^ 7 * (BA ^ 17 * s1)) +
    18 * (BB ^ 17 * gfun L c2 + BB ^ 17 * gfun L c1 + 35 ^ 7 * (BB ^ 17 * s2) +
      35 ^ 7 * (BB ^ 17 * s1)) + Cm * (L ^ 55 * Real.exp (-(1 / 2 * L ^ (1 : ℝ))))

noncomputable def Aof (K K1 M CT CT2 : ℝ) : ℝ :=
  2 * 18 * 680 ^ 7 * (4 ^ 6 * 2 ^ 180 * K ^ 17 * CT) + 18 * 680 ^ 7 * (4 ^ 6 * K1 ^ 17 * M * CT2)

noncomputable def Bof (K CT Cm : ℝ) : ℝ :=
  3 * 18 * (4 ^ 6 * K ^ 17 * (680 ^ 7 * CT + 680 ^ 7 * 4 + 70 * 35 ^ 6)) +
    3 * 18 * 35 ^ 7 * (4 ^ 6 * K ^ 17) + Cm

theorem inner_bound {L Δ BA BB c1 c2 s1 s2 K K1 M CT CT2 cT cS Cm b0 c0 : ℝ} (hL : 1 ≤ L)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 4 * Real.log L) (hΔL : Δ ≤ L)
    (hBA0 : 0 ≤ BA) (hBA : BA ≤ K * L) (hBB0 : 0 ≤ BB) (hBB : BB ≤ K * L)
    (hBB1 : BB ≤ K1 * Real.log L ^ 3) (hK : 0 ≤ K) (hK1 : 0 ≤ K1) (hCT : 0 ≤ CT) (hCT2 : 0 ≤ CT2)
    (hM : Real.log L ^ 57 ≤ M * L ^ ((57 : ℕ) / 2 ^ 30 : ℝ)) (hCm : 0 ≤ Cm)
    (hc10 : 0 ≤ c1) (hc1 : c1 ≤ CT * L ^ (-20 : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))))
    (hc20 : 0 ≤ c2)
    (hc2 : c2 ≤ CT2 * L ^ (-(1 / 2 ^ 19) : ℝ) + CT * (L ^ 0 * Real.exp (-(1 * L ^ cT))))
    (hs10 : 0 ≤ s1) (hs1 : s1 ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))))
    (hs20 : 0 ≤ s2) (hs2 : s2 ≤ L ^ 1 * Real.exp (-(cS * L ^ (1 / 2 : ℝ))))
    (hb0 : 0 ≤ b0) (hb1 : b0 ≤ 1 / 2 ^ 18) (hbS : b0 ≤ cS) (hcT : c0 ≤ cT) (hch : c0 ≤ 1 / 2) :
    Δ ^ 6 * Inner L BA BB c1 c2 s1 s2 Cm ≤
      Aof K K1 M CT CT2 * L ^ (-(1 / 2 ^ 20) : ℝ) + Bof K CT Cm * (L ^ 61 * Real.exp (-(b0 * L ^ c0))) := by
  have hc1' : c0 ≤ 1 := hch.trans (by norm_num)
  have gA := g_lin hL hΔ0 hΔ hBA0 hBA hK hCT hc10 hc1 hb0 hb1 hcT hc1'
  have gB1 := g_lin hL hΔ0 hΔ hBB0 hBB hK hCT hc10 hc1 hb0 hb1 hcT hc1'
  have gB2 := g_log hL hΔ0 hΔ hBB0 hBB hBB1 hK hK1 hCT hCT2 hc20 hM hc2 hb0 hb1 hcT hc1'
  have sA := s_lin hL hΔ0 hΔ hBA0 hBA hK hs10 hs1 hb0 hbS hch
  have sB1 := s_lin hL hΔ0 hΔ hBB0 hBB hK hs10 hs1 hb0 hbS hch
  have sB2 := s_lin hL hΔ0 hΔ hBB0 hBB hK hs20 hs2 hb0 hbS hch
  have m := m_lin hL hΔ0 hΔL hCm hb0 (hb1.trans (by norm_num)) hc1'
  unfold Inner Aof Bof
  linear_combination 18 * gA + 18 * 35 ^ 7 * sA + 18 * gB2 + 18 * gB1 + 18 * 35 ^ 7 * sB2 +
    18 * 35 ^ 7 * sB1 + m

noncomputable def Cmc : ℝ := 2 ^ 18 * (8 * Real.exp 1) ^ 18 * 35 ^ 6 * 1480

theorem rhs_bound {L : ℝ} (hL : 15 ≤ L) {P N Δ R : ℕ} (hP1 : 320 * Real.exp L ≤ P)
    (hP2 : (P : ℝ) ≤ 680 * Real.exp L) (hN : 2 * (N : ℝ) + 1 ≤ 35 * Real.exp L)
    (hR3 : 3 ≤ R) (hR : (R : ℝ) ≤ L / 100) (hΔ1 : 1 ≤ Δ) (hΔ : (Δ : ℝ) ≤ L)
    {BA BB Bt c1 c2 s1 s2 : ℝ} (hBA : 0 ≤ BA) (hBB : 0 ≤ BB) (hBt0 : 0 ≤ Bt) (hBt : Bt ≤ 2 * L)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    18 * (Gerr P N (Real.exp L) BA Bt c1 + (2 * N + 1) ^ 7 * (BA ^ 17 * s1)) +
      18 * (Gerr P N (Real.exp L) BB Bt c2 + Gerr P N (Real.exp L) BB Bt c1 +
        (2 * N + 1) ^ 7 * (BB ^ 17 * s2) + (2 * N + 1) ^ 7 * (BB ^ 17 * s1)) + Merr Δ N R ≤
      Real.exp L ^ 7 * Inner L BA BB c1 c2 s1 s2 Cmc := by
  have gA := gerr_piece hL hP1 hP2 hN hBA hBt0 hBt hc1
  have gB2 := gerr_piece hL hP1 hP2 hN hBB hBt0 hBt hc2
  have gB1 := gerr_piece hL hP1 hP2 hN hBB hBt0 hBt hc1
  have m := merr_piece hL hR3 hR hΔ1 hΔ hN
  have n7 : (2 * (N : ℝ) + 1) ^ 7 ≤ 35 ^ 7 * Real.exp L ^ 7 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hN 7
  have t1 := mul_le_mul_of_nonneg_right n7 (show 0 ≤ BA ^ 17 * s1 by positivity)
  have t2 := mul_le_mul_of_nonneg_right n7 (show 0 ≤ BB ^ 17 * s2 by positivity)
  have t3 := mul_le_mul_of_nonneg_right n7 (show 0 ≤ BB ^ 17 * s1 by positivity)
  unfold Inner gfun Cmc
  linear_combination 18 * gA + 18 * t1 + 18 * gB2 + 18 * gB1 + 18 * t2 + 18 * t3 + m

end Review.Lemma1
