/- Source: claude-young-review, Review/Lemma1/Siegel.lean. -/
import WithBV.Review.Lemma1.Tera

/-!
# The Siegel correction is small

A level `w` Siegel zero `beta` with character `chi` modulo `q <= w`:
if `q = 1` then `L = zeta`, which has no zero in `[1 - c0/log w, oo)` once
`w` is large (`zeta(s) - 1/(s-1) -> gamma` and `zeta != 0` on `Re s >= 1`);
otherwise Siegel's theorem gives `beta <= 1 - c q^(-eps) <= 1 - c w^(-eps)`.
Hence `|Lambda~_w(n) - Lambda_w(n)| <= Lambda_w(n) n^(-c w^(-eps))`.
-/

open Real Filter Topology

namespace Review.Lemma1

/-- No zero of `zeta` in `[1 - delta, oo)` for some `delta > 0`. -/
theorem zeta_ne_zero_near_one : ∃ δ > (0 : ℝ), ∀ t : ℝ, 1 - δ ≤ t → riemannZeta t ≠ 0 := by
  have h := tendsto_riemannZeta_sub_one_div
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ0, hδ0, hδ⟩ := h 1 one_pos
  have hγ : (0 : ℝ) ≤ Real.eulerMascheroniConstant := by
    have := Real.one_half_lt_eulerMascheroniConstant; linarith
  set δ := min δ0 (1 / (Real.eulerMascheroniConstant + 2)) / 2
  have δpos : 0 < δ := by positivity
  refine ⟨δ, δpos, fun t ht => ?_⟩
  rcases le_or_gt 1 t with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1)
  · intro hz
    have hne : (t : ℂ) ≠ 1 := by
      intro e; have : t = 1 := by exact_mod_cast e
      linarith
    have hd : dist (t : ℂ) 1 < δ0 := by
      rw [Complex.dist_eq, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
      have : δ ≤ δ0 / 2 := by
        simp only [δ]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    have := hδ (Set.mem_compl_singleton_iff.mpr hne) hd
    rw [hz, zero_sub, Complex.dist_eq] at this
    -- |1/(t-1)| is large
    have big : (Real.eulerMascheroniConstant + 2) < 1 / (1 - t) := by
      have h2 : 1 - t ≤ δ := by linarith
      have h3 : δ < 1 / (Real.eulerMascheroniConstant + 2) := by
        simp only [δ]
        have := min_le_right δ0 (1 / (Real.eulerMascheroniConstant + 2))
        have : (0 : ℝ) < 1 / (Real.eulerMascheroniConstant + 2) := by positivity
        linarith
      rw [lt_div_iff₀ (by linarith)]
      have : (1 - t) * (Real.eulerMascheroniConstant + 2) < 1 := by
        calc (1 - t) * (Real.eulerMascheroniConstant + 2)
            < 1 / (Real.eulerMascheroniConstant + 2) * (Real.eulerMascheroniConstant + 2) := by
              apply mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = 1 := by field_simp
      linarith
    have e : -(1 / ((t : ℂ) - 1)) - (Real.eulerMascheroniConstant : ℂ) =
        (((1 / (1 - t)) - Real.eulerMascheroniConstant : ℝ) : ℂ) := by
      push_cast
      have : (1 : ℂ) - t ≠ 0 := by
        intro e; apply hne; linear_combination -e
      have : (t : ℂ) - 1 ≠ 0 := by
        intro e; apply hne; linear_combination e
      field_simp; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs] at this
    have := (abs_lt.mp this).2
    linarith

/-- The Siegel zero is far from `1`. -/
theorem siegel_beta (sz : SiegelZeroFree) (c0 : ℝ) (hc0 : 0 < c0) :
    ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ w0 : ℝ, ∀ w ≥ w0, ∀ s : SiegelZero c0 w,
      s.β ≤ 1 - c * w ^ (-ε) := by
  intro ε hε
  obtain ⟨c, hc, hsz⟩ := sz ε hε
  obtain ⟨δ, hδ, hzeta⟩ := zeta_ne_zero_near_one
  refine ⟨c, hc, max 2 (exp (c0 / δ + 1)), fun w hw s => ?_⟩
  have hw2 : 2 ≤ w := le_trans (le_max_left _ _) hw
  have hwe : exp (c0 / δ + 1) ≤ w := le_trans (le_max_right _ _) hw
  haveI := s.nz
  by_cases h1 : s.χ = 1
  · -- conductor one: q = 1 and L = zeta
    exfalso
    have hq : s.q = 1 := by
      have := s.prim
      unfold DirichletCharacter.IsPrimitive at this
      rw [h1, DirichletCharacter.conductor_one] at this
      exact this.symm
    have hlog : c0 / Real.log w < δ := by
      have hl : c0 / δ + 1 ≤ Real.log w := by
        rw [Real.le_log_iff_exp_le (by linarith)]; exact hwe
      have hlpos : 0 < Real.log w := by
        have : 0 < c0 / δ + 1 := by positivity
        linarith
      rw [div_lt_iff₀ hlpos]
      have := mul_le_mul_of_nonneg_left hl hδ.le
      rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
      linarith
    have hb : 1 - δ ≤ s.β := by have := s.hβ; linarith
    have := s.zero
    obtain ⟨q, nz, χ, prim, real, qw, β, hβ', zero⟩ := s
    simp only at hq h1 hb this
    subst hq
    rw [DirichletCharacter.LFunction_modOne_eq] at this
    exact hzeta β hb this
  · have hle : ¬ (1 - c * (s.q : ℝ) ^ (-ε) < s.β) := fun h => hsz s.q s.χ s.real h1 s.β h s.zero
    push Not at hle
    have hq1 : (1 : ℝ) ≤ s.q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne s.q)
    have : w ^ (-ε) ≤ (s.q : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) s.qw (by linarith)
    nlinarith

end Review.Lemma1
