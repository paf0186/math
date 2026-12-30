/- Source: claude-short-khale, WithBV/ShortKhale/GenStrip.lean. -/
import WithBV.ShortKhale.GenInterface

/-!
# The zero-free strip for moduli `(log X)^B`

`zeroFreeStripB`: as `ShortKhale.zeroFreeStrip`, for `1 <= d <= (log X)^B` with a fixed
`B >= 1`; Siegel's theorem is used with `epsilon = 1/(2(B+1))`.
-/

open Complex Real Filter Asymptotics

namespace ShortKhale.Gen

lemma ev_vkB (B : ℕ) :
    ∀ᶠ u : ℝ in atTop,
      10.5 * (B * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ) ≤
        u ^ (7 / 10 : ℝ) / 2 := by
  filter_upwards [ev_log_le (7 / 10) (1 / (42 * ((B : ℝ) + 1))) (by norm_num) (by positivity),
    ev_log_le (1 / 10) (1 / 2000000000) (by norm_num) (by norm_num),
    eventually_ge_atTop (4 : ℝ)] with u h1 h2 hu4
  have hu0 : 0 < u := by linarith
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlog4 : Real.log 4 ≤ Real.log u := Real.log_le_log (by norm_num) hu4
  -- log (4u) ≤ 2 log u ≤ 1e-9 u^(1/10)
  have hl4u : Real.log (4 * u) ≤ (1 / 1000000000) * u ^ (1 / 10 : ℝ) := by
    rw [Real.log_mul (by norm_num) hu0.ne']
    linarith
  have hl4u0 : 0 ≤ Real.log (4 * u) := Real.log_nonneg (by linarith)
  have hcube : Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ (1 / 1000) * u ^ (1 / 30 : ℝ) := by
    calc Real.log (4 * u) ^ (1 / 3 : ℝ)
        ≤ ((1 / 1000000000) * u ^ (1 / 10 : ℝ)) ^ (1 / 3 : ℝ) :=
          rpow_le_rpow hl4u0 hl4u (by norm_num)
      _ = (1 / 1000) * u ^ (1 / 30 : ℝ) := by
          rw [mul_rpow (by norm_num) (rpow_nonneg hu0.le _), ← rpow_mul hu0.le]
          congr 1
          · rw [show (1 / 1000000000 : ℝ) = (1 / 1000) ^ (3 : ℝ) by norm_num,
              ← rpow_mul (by norm_num)]
            norm_num
          · norm_num
  have h4 : (4 * u) ^ (2 / 3 : ℝ) ≤ 4 * u ^ (2 / 3 : ℝ) := by
    rw [mul_rpow (by norm_num) hu0.le]
    gcongr
    calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := rpow_one 4
  have hsplit : u ^ (2 / 3 : ℝ) * u ^ (1 / 30 : ℝ) = u ^ (7 / 10 : ℝ) := by
    rw [← rpow_add hu0]; norm_num
  have hA : 0 ≤ (4 * u) ^ (2 / 3 : ℝ) := rpow_nonneg (by linarith) _
  have hB : 0 ≤ Real.log (4 * u) ^ (1 / 3 : ℝ) := rpow_nonneg hl4u0 _
  have hC : 0 ≤ u ^ (2 / 3 : ℝ) := rpow_nonneg hu0.le _
  have hmain : (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ) ≤
      (4 / 1000) * u ^ (7 / 10 : ℝ) := by
    calc (4 * u) ^ (2 / 3 : ℝ) * Real.log (4 * u) ^ (1 / 3 : ℝ)
        ≤ (4 * u ^ (2 / 3 : ℝ)) * ((1 / 1000) * u ^ (1 / 30 : ℝ)) :=
          mul_le_mul h4 hcube hB (by positivity)
      _ = (4 / 1000) * (u ^ (2 / 3 : ℝ) * u ^ (1 / 30 : ℝ)) := by ring
      _ = (4 / 1000) * u ^ (7 / 10 : ℝ) := by rw [hsplit]
  have hBl : 10.5 * (B * Real.log u) ≤ u ^ (7 / 10 : ℝ) / 4 := by
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    have hp : 0 ≤ u ^ (7 / 10 : ℝ) := rpow_nonneg hu0.le _
    calc 10.5 * (B * Real.log u) ≤ 10.5 * (B * (1 / (42 * ((B : ℝ) + 1)) * u ^ (7 / 10 : ℝ))) := by
          gcongr
      _ = (B / ((B : ℝ) + 1)) * (u ^ (7 / 10 : ℝ) / 4) := by field_simp; ring
      _ ≤ 1 * (u ^ (7 / 10 : ℝ) / 4) := by
          gcongr
          rw [div_le_one (by positivity)]; linarith
      _ = u ^ (7 / 10 : ℝ) / 4 := one_mul _
  nlinarith [hmain]

lemma ev_classicalB (c : ℝ) (hc : 0 < c) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, 2 * u ^ (-(7 / 10 : ℝ)) * (B * Real.log u + 3) < c := by
  have hB1 : (0 : ℝ) < B + 1 := by positivity
  filter_upwards [ev_classical (c / (B + 1)) (by positivity), eventually_ge_atTop (1 : ℝ)] with
    u h hu1
  have hlog : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hp : 0 ≤ 2 * u ^ (-(7 / 10 : ℝ)) := by positivity
  have hle : (B : ℝ) * Real.log u + 3 ≤ ((B : ℝ) + 1) * (2 * Real.log u + 3) := by
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
    nlinarith
  calc 2 * u ^ (-(7 / 10 : ℝ)) * (B * Real.log u + 3)
      ≤ 2 * u ^ (-(7 / 10 : ℝ)) * (((B : ℝ) + 1) * (2 * Real.log u + 3)) :=
        mul_le_mul_of_nonneg_left hle hp
    _ = ((B : ℝ) + 1) * (2 * u ^ (-(7 / 10 : ℝ)) * (2 * Real.log u + 3)) := by ring
    _ < ((B : ℝ) + 1) * (c / (B + 1)) := mul_lt_mul_of_pos_left h hB1
    _ = c := by field_simp

/-- The Khale bound at the heights and moduli in use. -/
lemma khale_applyB (B : ℕ) (hK : KhaleRegion12) {u X : ℝ} (hX : 3 ≤ X) (hu : u = Real.log X)
    (hvk : 10.5 * (B * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) *
      Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ u ^ (7 / 10 : ℝ) / 2)
    (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (hqu : (q : ℝ) ≤ u ^ B) (χ : DirichletCharacter ℂ q)
    (w : ℂ) (hre : 1 - 2 * u ^ (-(7 / 10 : ℝ)) ≤ w.re) (him : 10 ≤ |w.im|)
    (him' : |w.im| ≤ 3 * X ^ 3) : χ.LFunction w ≠ 0 := by
  have hu0 : 0 < u := by rw [hu]; exact Real.log_pos (by linarith)
  have ht0 : 0 < |w.im| := by linarith
  have hlt : 0 < Real.log |w.im| := Real.log_pos (by linarith)
  have hllt : 0 < Real.log (Real.log |w.im|) := by
    apply Real.log_pos
    calc (1 : ℝ) < Real.log 10 := by
          rw [Real.lt_log_iff_exp_lt (by norm_num)]
          exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      _ ≤ Real.log |w.im| := Real.log_le_log (by norm_num) him
  -- log |t| ≤ 4u
  have hlog3 : Real.log 3 ≤ u := by rw [hu]; exact Real.log_le_log (by norm_num) hX
  have hlt4 : Real.log |w.im| ≤ 4 * u := by
    calc Real.log |w.im| ≤ Real.log (3 * X ^ 3) := Real.log_le_log ht0 him'
      _ = Real.log 3 + 3 * Real.log X := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ 4 * u := by rw [← hu]; linarith
  have hllt4 : Real.log (Real.log |w.im|) ≤ Real.log (4 * u) := Real.log_le_log hlt hlt4
  have hlq : Real.log q ≤ B * Real.log u := by
    calc Real.log q ≤ Real.log (u ^ B) :=
          Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) hqu
      _ = B * Real.log u := by rw [Real.log_pow]
  have hlq0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hp1 : Real.log |w.im| ^ (2 / 3 : ℝ) ≤ (4 * u) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hlt.le hlt4 (by norm_num)
  have hp2 : Real.log (Real.log |w.im|) ^ (1 / 3 : ℝ) ≤ Real.log (4 * u) ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hllt.le hllt4 (by norm_num)
  have hD : 10.5 * Real.log q + 61.5 * Real.log |w.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |w.im|) ^ (1 / 3 : ℝ) ≤ u ^ (7 / 10 : ℝ) / 2 := by
    have := mul_le_mul hp1 hp2 (Real.rpow_nonneg hllt.le _) (Real.rpow_nonneg (by linarith) _)
    nlinarith
  have hDpos : 0 < 10.5 * Real.log q + 61.5 * Real.log |w.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |w.im|) ^ (1 / 3 : ℝ) := by
    have := Real.rpow_pos_of_pos hlt (2 / 3 : ℝ)
    have := Real.rpow_pos_of_pos hllt (1 / 3 : ℝ)
    positivity
  have hup : 0 < u ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have key : 1 - 1 / (10.5 * Real.log q + 61.5 * Real.log |w.im| ^ (2 / 3 : ℝ) *
      Real.log (Real.log |w.im|) ^ (1 / 3 : ℝ)) ≤ w.re := by
    have h2 : 2 * u ^ (-(7 / 10 : ℝ)) ≤ 1 / (10.5 * Real.log q + 61.5 *
        Real.log |w.im| ^ (2 / 3 : ℝ) * Real.log (Real.log |w.im|) ^ (1 / 3 : ℝ)) := by
      rw [Real.rpow_neg hu0.le, le_div_iff₀ hDpos]
      have : (u ^ (7 / 10 : ℝ))⁻¹ * u ^ (7 / 10 : ℝ) = 1 := inv_mul_cancel₀ hup.ne'
      nlinarith [inv_pos.mpr hup]
    linarith
  have := hK q hq3 χ w.re w.im him key
  rwa [Complex.re_add_im] at this

/-- Lemma 3 of `deduction.tex`: the zero-free strip, from Khale (1.2). -/
theorem zeroFreeStripB (hK : KhaleRegion12) (B : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ B →
      ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
        1 - 2 * Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → |w.im| ≤ 3 * X ^ 3 → w ≠ 1 →
        χ.LFunction w ≠ 0 := by
  obtain ⟨c, hc, hreg⟩ := BombieriVinogradov.SiegelWalfisz.dirichletZeroFreeRegion
  obtain ⟨cs, hcs, hsieg⟩ := Young.Analytic.siegelZeroFree (1 / (2 * ((B : ℝ) + 1))) (by positivity)
  obtain ⟨σ₀, hσ₀, hbox⟩ := ZetaNoZerosInBox 10
  have hev : ∀ᶠ u : ℝ in atTop,
      (10.5 * (B * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) *
        Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ u ^ (7 / 10 : ℝ) / 2) ∧
      2 * u ^ (-(7 / 10 : ℝ)) * (B * Real.log u + 3) < c ∧
      2 * u ^ (-(7 / 10 : ℝ)) < cs * u ^ (-(1 / 2 : ℝ)) ∧
      2 * u ^ (-(7 / 10 : ℝ)) ≤ min (1 - σ₀) (1 / 2) ∧ 4 ≤ u :=
    (ev_vkB B).and ((ev_classicalB c hc B).and ((ev_siegel cs hcs).and
      ((ev_small _ (lt_min (by linarith) (by norm_num))).and (eventually_ge_atTop 4))))
  filter_upwards [Real.tendsto_log_atTop.eventually hev, eventually_ge_atTop (3 : ℝ)] with
    X ⟨hvk, hcl, hsg, hsm, hu2⟩ hX
  intro d _ hd χ w hre him hw1
  set u := Real.log X with hu
  have hu0 : 0 < u := by linarith
  have hsm1 := (min_le_left _ _).trans' hsm
  have hsm2 := (min_le_right _ _).trans' hsm
  have hre0 : 0 < w.re := by linarith
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  -- Re w ≥ 1: Mathlib's nonvanishing on the closed half-plane.
  by_cases hge : 1 ≤ w.re
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inr hw1) hge
  push Not at hge
  by_cases hbig : 10 ≤ |w.im|
  · -- Khale's region.
    by_cases hd3 : 3 ≤ d
    · exact khale_applyB B hK hX hu hvk d hd3 hd χ w hre hbig him
    · -- d ∈ {1, 2}: χ is trivial; compare with the principal character mod 4.
      have hχ : χ = 1 := by
        by_contra hne
        exact hd3 (BombieriVinogradov.DirichletCharacter.three_le_level_of_ne_one χ hne)
      subst hχ
      intro h0
      have hz := zeta_eq_zero_of_trivChar hre0 hw1 h0
      have h4 : (1 : DirichletCharacter ℂ 4).LFunction w = 0 := by
        rw [← DirichletCharacter.LFunctionTrivChar,
          DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw1, hz, mul_zero]
      have h4u : ((4 : ℕ) : ℝ) ≤ u ^ B := by
        push_cast
        calc (4 : ℝ) ≤ u ^ 1 := by rw [pow_one]; linarith
          _ ≤ u ^ B := pow_le_pow_right₀ (by linarith) hB
      exact khale_applyB B hK hX hu hvk 4 (by norm_num) h4u 1 w hre hbig him h4
  push Not at hbig
  have hlogd : Real.log d ≤ B * Real.log u := by
    calc Real.log d ≤ Real.log (u ^ B) := Real.log_le_log (by exact_mod_cast hd1) hd
      _ = B * Real.log u := by rw [Real.log_pow]
  by_cases hχ : χ = 1
  · -- Principal character, bounded height: the zeta box.
    subst hχ
    intro h0
    have hz := zeta_eq_zero_of_trivChar hre0 hw1 h0
    have := hbox w.im hbig.le w.re (by linarith)
    rw [Complex.re_add_im] at this
    exact this hz
  · intro h0
    by_cases hreal : χ ^ 2 ≠ 1 ∨ w.im ≠ 0
    · -- Classical region.
      have hgap := (hreg χ hχ).1 w hre0 h0 hreal
      have hden : Real.log d + Real.log (|w.im| + 2) ≤ B * Real.log u + 3 := by
        have : Real.log (|w.im| + 2) ≤ 3 := by
          calc Real.log (|w.im| + 2) ≤ Real.log 12 :=
                Real.log_le_log (by positivity) (by linarith)
            _ ≤ 3 := by
                rw [Real.log_le_iff_le_exp (by norm_num)]
                calc (12 : ℝ) ≤ 2.7 ^ 3 := by norm_num
                  _ ≤ Real.exp 1 ^ 3 := by
                      gcongr; exact (lt_trans (by norm_num) Real.exp_one_gt_d9).le
                  _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      have hdpos : 0 < Real.log d + Real.log (|w.im| + 2) := by
        have : 0 < Real.log (|w.im| + 2) := Real.log_pos (by linarith [abs_nonneg w.im])
        have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
        linarith
      have hupos : 0 < u ^ (-(7 / 10 : ℝ)) := Real.rpow_pos_of_pos hu0 _
      have h1 : c ≤ (1 - w.re) * (Real.log d + Real.log (|w.im| + 2)) := by
        rwa [div_le_iff₀ hdpos] at hgap
      have h2 : (1 - w.re) * (Real.log d + Real.log (|w.im| + 2)) ≤
          2 * u ^ (-(7 / 10 : ℝ)) * (B * Real.log u + 3) :=
        mul_le_mul (by linarith) hden hdpos.le (by positivity)
      linarith
    · -- Real zero of a real character: Siegel.
      push Not at hreal
      obtain ⟨hsq, him0⟩ := hreal
      have hw : w = (w.re : ℂ) := by
        apply Complex.ext <;> simp [him0]
      set ε : ℝ := 1 / (2 * ((B : ℝ) + 1)) with hε
      have hdq : (d : ℝ) ^ (-ε) ≥ u ^ (-(1 / 2 : ℝ)) := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        have hu1 : 1 ≤ u := by linarith
        calc u ^ (-(1 / 2 : ℝ)) ≤ u ^ (-((B : ℝ) * ε)) := by
              apply Real.rpow_le_rpow_of_exponent_le hu1
              have : (B : ℝ) * ε ≤ 1 / 2 := by
                rw [hε, mul_one_div, div_le_iff₀ (by positivity)]; linarith
              linarith
          _ = (u ^ B) ^ (-ε) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; ring_nf
          _ ≤ (d : ℝ) ^ (-ε) :=
              Real.rpow_le_rpow_of_nonpos hd0 hd (neg_nonpos.mpr (by positivity))
      have hlt : 1 - cs * (d : ℝ) ^ (-ε) < w.re := by nlinarith
      exact hsieg d χ hsq hχ w.re hlt (hw ▸ h0)


end ShortKhale.Gen
