/- Source: claude-review-cutoff, ReviewCutoff.lean. -/
import WithBV.Sharp.ReviewMoments

namespace ReviewCutoff
open ReviewMoments

/-- BMOR (1.10) for moduli at least three. -/
noncomputable def c₀ (q : ℕ) : ℝ := if q ≤ 10000 then 1 / 840 else 1 / 160

/-- BMOR Theorem 1.2, with natural representatives of residue classes.
The bounds on the two constants are (1.10) and (1.11). -/
def BMORTheorem12 : Prop :=
  ∀ (q a : ℕ), 3 ≤ q → a.Coprime q →
    ∃ c t : ℝ, 0 < c ∧ 0 < t ∧ c ≤ c₀ q ∧ t ≤ x0 q ∧
      ∀ x : ℝ, t ≤ x → |thetaAP x q a - x / (Nat.totient q : ℝ)| < c * x / Real.log x

theorem specializeBMOR (bmor : BMORTheorem12) : BMOR12 := by
  intro q a hq ha x hx
  obtain ⟨c,t,_,_,hc,ht,bound⟩ := bmor q a hq ha
  have h1 : 1 ≤ x := by
    apply le_trans _ hx
    unfold x0
    split
    · norm_num
    · apply Real.one_le_exp_iff.mpr
      have := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega) : (1:ℝ) ≤ q)
      positivity
  have hc' : c ≤ 1 / 160 := hc.trans (by unfold c₀; split <;> norm_num)
  exact (bound x (ht.trans hx)).trans_le
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by linarith))
      (Real.log_nonneg h1))

end ReviewCutoff
