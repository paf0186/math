/- Source: claude-young-review, Review/Lemma1/Weak.lean. -/
import WithBV.Review.Lemma1.FinalH

/-!
# Lemma 1 of almost.tex, `o(1)` form, from Teravainen's Theorem 1.1

`lemma1_weak`: from `TeravainenThm11` (the published statement) and
`SiegelZeroFree` (Siegel's theorem, proved in Lean in the combined tree),
for every `z >= 2` and `eps > 0`, eventually every `T_sigma` equals
`M0 * prod_{3 <= p <= log(Y)/100} E_p` up to `eps Y^7 / Delta^6`, with
`0 <= M0 <= K Y^7 / Delta^6` and `K` absolute.
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

/-- Lemma 1 of almost.tex for the eighteen-form sums, with an `o(1)` error and
the product over `3 <= p <= log(Y)/100`. -/
def Lemma1Weak : Prop :=
  ∃ K > (0 : ℝ), ∀ z : ℕ, 2 ≤ z → ∀ ε > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∃ M0 : ℝ,
    0 ≤ M0 ∧ M0 ≤ K * (Y X ^ 7 / (Δ X : ℝ) ^ 6) ∧ ∀ σ : Fin 4 × Fin 2 → Bool,
      |Tσ z X σ - M0 * ∏ p ∈ primesIn 3 ⌊Real.log (Y X) / 100⌋₊,
          Ealm p (if p ≤ z then univ else Sσ σ)| ≤ ε * (Y X ^ 7 / (Δ X : ℝ) ^ 6)

theorem lemma1_weak (hT : TeravainenThm11) (sz : SiegelZeroFree) : Lemma1Weak := by
  obtain ⟨c0, hc0, hTk⟩ := hT
  obtain ⟨cT, hcT, CT, hCT, hT17⟩ := hTk 17 (by norm_num) (1 / 8) (by norm_num)
  obtain ⟨cS, hcS, w0, hsd⟩ := siegel_diff sz c0 hc0 ε1 ε1_pos
  refine ⟨2 ^ 17 * 35 ^ 7, by positivity, fun z hz ε hε => ?_⟩
  have tL := tendsto_Lg
  have tlog := Real.tendsto_log_atTop.comp tL
  have F := (tendsto_Ffun z CT cT cS hcT hcS).comp tL
  have hK := K1z_pos z
  have l3 := (lim_log_pow 3 1 one_pos).comp tL
  have l10 := (lim_log_pow 1 (1 / 10) (by norm_num)).comp tL
  have C1p : 0 < C1 := by have := C1_pos; linarith
  filter_upwards [tL.eventually_ge_atTop (max (max (70 ^ 4) (100 * ((z : ℝ) + 1))) (100 * w0)),
    tlog.eventually_ge_atTop 1, ev_Δ_le, F.eventually (gt_mem_nhds hε),
    l3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * K1z z + 4) by positivity)),
    l10.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / C1 by positivity)), ev_Y_sq]
    with X hLm hlog hΔ hF h3 h10 hY2
  simp only [Function.comp] at hlog hF h3 h10
  have hL : (70 : ℝ) ^ 4 ≤ Lg X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLm
  have hLz : 100 * ((z : ℝ) + 1) ≤ Lg X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLm
  have hLw : 100 * w0 ≤ Lg X := le_trans (le_max_right _ _) hLm
  have L0 : 0 < Lg X := by linarith
  have hl3 : Real.log (Lg X) ^ 3 ≤ Lg X / (4 * K1z z + 4) := by
    rw [Real.rpow_neg_one] at h3
    rw [le_div_iff₀ (by positivity)]
    have := (mul_lt_mul_of_pos_right h3 (show 0 < (4 * K1z z + 4) * Lg X by positivity))
    field_simp at this
    linarith
  have hl10 : C1 * Real.log (Lg X) ≤ Lg X ^ (1 / 10 : ℝ) := by
    rw [pow_one, Real.rpow_neg L0.le] at h10
    have p : 0 < Lg X ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos L0 _
    rw [← div_eq_mul_inv, div_lt_div_iff₀ p C1p, one_mul] at h10
    linarith
  have hY1 : 1 ≤ Y X := Real.one_le_exp (by positivity)
  have hX : 8 * Y X < X := by nlinarith only [hY1, hY2]
  refine ⟨M0r (Δ X) (Nn X) (Y X), M0r_nonneg _ _ _, ?_, fun σ => ?_⟩
  · have hD : (0 : ℝ) < (Δ X : ℝ) ^ 6 := by have := Δ_pos X; positivity
    have h := M0r_le (Δ X) (Nn X) (Δ_pos X) (Y X)
    have n7 : (2 * (Nn X : ℝ) + 1) ^ 7 ≤ (35 * Y X) ^ 7 :=
      pow_le_pow_left₀ (by positivity) (twoN_le X hY1) 7
    refine h.trans ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hD]
    calc (2 * (Nn X : ℝ) + 1) ^ 7 * 2 ^ 17 ≤ (35 * Y X) ^ 7 * 2 ^ 17 :=
          mul_le_mul_of_nonneg_right n7 (by norm_num)
      _ = 2 ^ 17 * 35 ^ 7 * Y X ^ 7 := by ring
  · have s := sigma_final hcT hCT hcS hT17 hsd hz hL hLz hLw hlog hΔ hl3 hl10 hX σ
    refine s.trans ?_
    rw [mul_comm ε]
    exact mul_le_mul_of_nonneg_left hF.le (by have := Y_pos X; positivity)

end Review.Lemma1
