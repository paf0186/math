/- Source: claude-short-khale, WithBV/ShortKhale/Strip.lean. -/
import WithBV.ShortKhale.Asymp
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.Main
import WithBV.Siegel
import PrimeNumberTheoremAnd.ZetaBounds

/-!
# Khale's Theorem 1.1 and the zero-free strip of (short)

`KhaleThm11` is Theorem 1.1 of Khale, arXiv:2210.06457v1, both regions.
`zeroFreeStrip` is Lemma 3 of `deduction.tex`: for large `X`, every
modulus `1 <= d <= (log X)^2` and every character mod `d`, `L(w, chi)` has
no zero with `Re w >= 1 - 2 (log X)^(-7/10)` and `|Im w| <= 3 X^3`.
Its other inputs are proved: the classical region and Siegel's theorem
(kimihiro64/bombieri-vinogradov) and the zeta box near `1` (PNT+).
-/

open Complex Real Filter

namespace ShortKhale

/-- Khale, Theorem 1.1, region (1.2). -/
def KhaleRegion12 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (σ t : ℝ), 10 ≤ |t| →
    1 - 1 / (10.5 * Real.log q +
      61.5 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    χ.LFunction (σ + t * I) ≠ 0

/-- Khale, Theorem 1.1, region (1.3). The paper's constant is only said to
be positive (and effective, which is not expressed); requiring it to be at
least `10` makes this no stronger than the printed statement. -/
def KhaleRegion13 : Prop :=
  ∃ Y₀ : ℝ, 10 ≤ Y₀ ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (σ t : ℝ),
    Y₀ ≤ |t| →
    1 - 1 / (10.1 * Real.log q +
      49.13 * Real.log |t| ^ (2 / 3 : ℝ) * Real.log (Real.log |t|) ^ (1 / 3 : ℝ)) ≤ σ →
    χ.LFunction (σ + t * I) ≠ 0

/-- Khale, Theorem 1.1. -/
def KhaleThm11 : Prop := KhaleRegion12 ∧ KhaleRegion13

/-- The Euler factors `1 - p^(-w)` do not vanish for `Re w > 0`. -/
lemma eulerProd_ne_zero (N : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-w)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp1 : 1 < p := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hn : ‖(p : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (by omega)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1)
    simpa using hw
  intro h
  have : (p : ℂ) ^ (-w) = 1 := by linear_combination -h
  rw [this, norm_one] at hn
  exact lt_irrefl _ hn

/-- The principal character mod `N` vanishes only where `ζ` does (`Re w > 0`). -/
lemma zeta_eq_zero_of_trivChar {N : ℕ} [NeZero N] {w : ℂ} (hw : 0 < w.re) (hw1 : w ≠ 1)
    (h : (1 : DirichletCharacter ℂ N).LFunction w = 0) : riemannZeta w = 0 := by
  have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hw1
  rw [DirichletCharacter.LFunctionTrivChar, h] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (eulerProd_ne_zero N hw)

/-- The Khale bound at the heights and moduli in use. -/
lemma khale_apply (hK : KhaleRegion12) {u X : ℝ} (hX : 3 ≤ X) (hu : u = Real.log X)
    (hvk : 10.5 * (2 * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) *
      Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ u ^ (7 / 10 : ℝ) / 2)
    (q : ℕ) [NeZero q] (hq3 : 3 ≤ q) (hqu : (q : ℝ) ≤ u ^ 2) (χ : DirichletCharacter ℂ q)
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
  have hlq : Real.log q ≤ 2 * Real.log u := by
    calc Real.log q ≤ Real.log (u ^ 2) :=
          Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) hqu
      _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; ring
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
theorem zeroFreeStrip (hK : KhaleRegion12) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 →
      ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
        1 - 2 * Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → |w.im| ≤ 3 * X ^ 3 → w ≠ 1 →
        χ.LFunction w ≠ 0 := by
  obtain ⟨c, hc, hreg⟩ := BombieriVinogradov.SiegelWalfisz.dirichletZeroFreeRegion
  obtain ⟨cs, hcs, hsieg⟩ := Young.Analytic.siegelZeroFree (1 / 4) (by norm_num)
  obtain ⟨σ₀, hσ₀, hbox⟩ := ZetaNoZerosInBox 10
  have hev : ∀ᶠ u : ℝ in atTop,
      (10.5 * (2 * Real.log u) + 61.5 * (4 * u) ^ (2 / 3 : ℝ) *
        Real.log (4 * u) ^ (1 / 3 : ℝ) ≤ u ^ (7 / 10 : ℝ) / 2) ∧
      2 * u ^ (-(7 / 10 : ℝ)) * (2 * Real.log u + 3) < c ∧
      2 * u ^ (-(7 / 10 : ℝ)) < cs * u ^ (-(1 / 2 : ℝ)) ∧
      2 * u ^ (-(7 / 10 : ℝ)) ≤ min (1 - σ₀) (1 / 2) ∧ 2 ≤ u :=
    ev_vk.and ((ev_classical c hc).and ((ev_siegel cs hcs).and
      ((ev_small _ (lt_min (by linarith) (by norm_num))).and (eventually_ge_atTop 2))))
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
    · exact khale_apply hK hX hu hvk d hd3 hd χ w hre hbig him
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
      have h4u : ((4 : ℕ) : ℝ) ≤ u ^ 2 := by push_cast; nlinarith
      exact khale_apply hK hX hu hvk 4 (by norm_num) h4u 1 w hre hbig him h4
  push Not at hbig
  have hlogd : Real.log d ≤ 2 * Real.log u := by
    calc Real.log d ≤ Real.log (u ^ 2) := Real.log_le_log (by exact_mod_cast hd1) hd
      _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; ring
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
      have hden : Real.log d + Real.log (|w.im| + 2) ≤ 2 * Real.log u + 3 := by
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
          2 * u ^ (-(7 / 10 : ℝ)) * (2 * Real.log u + 3) :=
        mul_le_mul (by linarith) hden hdpos.le (by positivity)
      linarith
    · -- Real zero of a real character: Siegel.
      push Not at hreal
      obtain ⟨hsq, him0⟩ := hreal
      have hw : w = (w.re : ℂ) := by
        apply Complex.ext <;> simp [him0]
      have hdq : (d : ℝ) ^ (-(1 / 4 : ℝ)) ≥ u ^ (-(1 / 2 : ℝ)) := by
        have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
        calc u ^ (-(1 / 2 : ℝ)) = (u ^ 2) ^ (-(1 / 4 : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
          _ ≤ (d : ℝ) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hd0 hd (by norm_num)
      have hlt : 1 - cs * (d : ℝ) ^ (-(1 / 4 : ℝ)) < w.re := by nlinarith
      exact hsieg d χ hsq hχ w.re hlt (hw ▸ h0)

end ShortKhale
