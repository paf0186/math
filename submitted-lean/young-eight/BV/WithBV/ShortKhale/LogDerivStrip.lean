/- Source: claude-short-khale, WithBV/ShortKhale/LogDerivStrip.lean. -/
import WithBV.ShortKhale.LogDerivZeta

/-!
# `LogDerivStrip` from the zero-free strip

The principal character mod `d` is `prod_{p | d} (1 - p^(-s)) zeta(s)`; its Euler factors
cost `3 log d` and `zeta'/zeta` is bounded by `zeta_logDeriv_high` and `zeta_logDeriv_low`.
With `logDeriv_nonprincipal` this proves `LogDerivStrip` from `ZeroFreeStrip`.
-/

open Complex Real Filter

namespace ShortKhale

lemma hasDerivAt_euler (p : ℕ) (hp : p.Prime) (w : ℂ) :
    HasDerivAt (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) ((p : ℂ) ^ (-w) * (Real.log p : ℂ)) w := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := (((hasDerivAt_id w).neg).const_cpow (c := (p : ℂ)) (.inl hp0)).const_sub 1
  have e2 : -((p : ℂ) ^ ((-id) w) * Complex.log p * -1) = (p : ℂ) ^ (-w) * (Real.log p : ℂ) := by
    rw [Complex.natCast_log]; simp
  exact h.congr_deriv e2

lemma norm_logDeriv_euler_le {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w‖ ≤ 3 * Real.log p := by
  have hpow := norm_prime_cpow_le_three_quarters hp hw
  have hden : 1 / 4 ≤ ‖1 - (p : ℂ) ^ (-w)‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-w))
    rw [norm_one] at this; linarith
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [logDeriv_apply, (hasDerivAt_euler p hp w).deriv, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hlog, div_le_iff₀ (by linarith)]
  nlinarith

lemma euler_ne_zero {p : ℕ} (hp : p.Prime) {w : ℂ} (hw : 1 / 2 ≤ w.re) :
    1 - (p : ℂ) ^ (-w) ≠ 0 := by
  have hpow := norm_prime_cpow_le_three_quarters hp hw
  intro h
  have : (p : ℂ) ^ (-w) = 1 := by linear_combination -h
  rw [this, norm_one] at hpow; norm_num at hpow

/-- `L'/L` of the principal character mod `d`. -/
lemma logDeriv_trivChar_eq (d : ℕ) [NeZero d] {w : ℂ} (hw1 : w ≠ 1) (hw : 1 / 2 ≤ w.re)
    (hζ : riemannZeta w ≠ 0) :
    logDeriv (1 : DirichletCharacter ℂ d).LFunction w =
      ∑ p ∈ d.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w +
        logDeriv riemannZeta w := by
  set E : ℂ → ℂ := fun z => ∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-z))
  have heq : (1 : DirichletCharacter ℂ d).LFunction =ᶠ[nhds w] fun z => E z * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hw1] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hfac : ∀ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-w)) ≠ 0 :=
    fun p hp => euler_ne_zero (Nat.prime_of_mem_primeFactors hp) hw
  have hE : E w ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac
  have hEd : DifferentiableAt ℂ E w := by
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    exact (hasDerivAt_euler p (Nat.prime_of_mem_primeFactors hp) w).differentiableAt
  have hlog : logDeriv (1 : DirichletCharacter ℂ d).LFunction w =
      logDeriv (fun z => E z * riemannZeta z) w := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  rw [hlog, logDeriv_fun_mul w hE hζ hEd (differentiableAt_riemannZeta hw1)]
  congr 1
  exact logDeriv_fun_prod hfac (fun p hp =>
    (hasDerivAt_euler p (Nat.prime_of_mem_primeFactors hp) w).differentiableAt)


/-- `LogDerivStrip` for the principal character. -/
theorem logDeriv_principal (hS : ZeroFreeStrip) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 → ∀ w : ℂ,
      1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
      Real.log X ^ (-(7 / 10 : ℝ)) ≤ ‖w - 1‖ →
      ‖logDeriv (1 : DirichletCharacter ℂ d).LFunction w‖ ≤ Real.log X ^ 2 := by
  obtain ⟨K, hK, hhigh⟩ := zeta_logDeriv_high
  obtain ⟨σ₁, hσ₁, M, hlow⟩ := zeta_logDeriv_low
  have hmin : 0 < min ((1 - σ₁) / 2) (1 / 6) := lt_min (by linarith) (by norm_num)
  filter_upwards [hS, Real.tendsto_log_atTop.eventually
      (ev_np (K + 1 + |M|) (K + 1) (by positivity) (by positivity)),
    Real.tendsto_log_atTop.eventually (ev_small _ hmin),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℝ)] with
    X hSX hev hsm hu1 hX3
  intro d _ hd w hre1 hre2 him hdist
  set u := Real.log X with hu
  have hu0 : 0 < u := by linarith
  set η := u ^ (-(7 / 10 : ℝ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hu0 _
  have hη1 : η ≤ (1 - σ₁) / 2 := by have := min_le_left ((1 - σ₁) / 2) (1 / 6 : ℝ); linarith
  have hη2 : η ≤ 1 / 6 := by have := min_le_right ((1 - σ₁) / 2) (1 / 6 : ℝ); linarith
  have hinvη : 1 / η = u ^ (7 / 10 : ℝ) := by rw [hη, Real.rpow_neg hu0.le, one_div, inv_inv]
  have hX0 : (0 : ℝ) < X := by linarith
  have hX27 : (27 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hX3 3; norm_num at this; linarith
  have hw1 : w ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hdist; linarith
  -- the strip for zeta
  have hzeta : ∀ z : ℂ, 1 - 2 * η ≤ z.re → |z.im| ≤ 3 * X ^ 3 → z ≠ 1 → riemannZeta z ≠ 0 := by
    intro z h1 h2 h3
    have := hSX 1 (by push_cast; nlinarith) (1 : DirichletCharacter ℂ 1) z h1 h2 h3
    rwa [DirichletCharacter.LFunction_modOne_eq] at this
  have hζw : riemannZeta w ≠ 0 := hzeta w (by linarith) (by linarith) hw1
  rw [logDeriv_trivChar_eq d hw1 (by linarith) hζw]
  have hE : ‖∑ p ∈ d.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w‖ ≤ 6 * u := by
    calc _ ≤ ∑ p ∈ d.primeFactors, 3 * Real.log p :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
            norm_logDeriv_euler_le (Nat.prime_of_mem_primeFactors hp) (by linarith))
      _ = 3 * ∑ p ∈ d.primeFactors, Real.log p := by rw [Finset.mul_sum]
      _ ≤ 3 * Real.log d := by
          have := BombieriVinogradov.SiegelWalfisz.sum_log_primeFactors_le_log d; linarith
      _ ≤ 6 * u := by
          have : Real.log d ≤ 2 * Real.log u := by
            calc Real.log d ≤ Real.log (u ^ 2) :=
                  Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)) hd
              _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; ring
          have := (Real.log_le_sub_one_of_pos hu0).trans (by linarith : u - 1 ≤ u)
          linarith
  have hZ : ‖logDeriv riemannZeta w‖ ≤ 4 * K * u + 4 * K * u * u ^ (7 / 10 : ℝ) +
      (u ^ (7 / 10 : ℝ) + |M|) := by
    have hp : 0 ≤ u ^ (7 / 10 : ℝ) := (Real.rpow_pos_of_pos hu0 _).le
    by_cases hsmall : |w.im| < 2
    · have := hlow w (by linarith) hre2 hsmall.le hw1
      have h1 : 1 / ‖w - 1‖ ≤ 1 / η := one_div_le_one_div_of_le hη0 hdist
      rw [hinvη] at h1
      have : 0 ≤ 4 * K * u + 4 * K * u * u ^ (7 / 10 : ℝ) := by positivity
      linarith [le_abs_self M]
    · push Not at hsmall
      have hsep : ∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - (3 / 2 + I * w.im)‖ ≤ 3 / 4 →
          η ≤ w.re - ρ.re := by
        intro ρ hρ hρd
        by_contra hlt
        push Not at hlt
        have him' : |ρ.im - w.im| ≤ 3 / 4 := by
          have := Complex.abs_im_le_norm (ρ - (3 / 2 + I * w.im))
          simp at this; linarith
        have hρim : |ρ.im| ≤ 3 * X ^ 3 := by
          have := abs_sub_abs_le_abs_sub ρ.im w.im
          linarith
        have hρ1 : ρ ≠ 1 := fun h => by
          rw [h] at him'; simp at him'
          have := abs_le.mp him'
          rcases le_abs'.mp hsmall with h' | h' <;> linarith [this.1, this.2]
        exact hzeta ρ (by linarith) hρim hρ1 hρ
      have := hhigh w.im hsmall w rfl (by linarith) hre2 hζw η hη0 hsep
      have hlogT : Real.log (|w.im| + 2) ≤ 4 * u := by
        calc Real.log (|w.im| + 2) ≤ Real.log (X ^ 4) := by
              apply Real.log_le_log (by positivity)
              have : X ^ 4 = X * X ^ 3 := by ring
              rw [this]; nlinarith
          _ = 4 * u := by rw [Real.log_pow]; push_cast; ring
      rw [hinvη] at this
      have hlog0 : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
      calc _ ≤ K * Real.log (|w.im| + 2) * (1 + u ^ (7 / 10 : ℝ)) := this
        _ ≤ K * (4 * u) * (1 + u ^ (7 / 10 : ℝ)) := by gcongr
        _ = 4 * K * u + 4 * K * u * u ^ (7 / 10 : ℝ) := by ring
        _ ≤ _ := by linarith [abs_nonneg M]
  have hu7 : u ^ (7 / 10 : ℝ) ≤ u := by
    calc u ^ (7 / 10 : ℝ) ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = u := Real.rpow_one u
  calc _ ≤ ‖∑ p ∈ d.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w‖ +
        ‖logDeriv riemannZeta w‖ := norm_add_le _ _
    _ ≤ 6 * u + (4 * K * u + 4 * K * u * u ^ (7 / 10 : ℝ) + (u ^ (7 / 10 : ℝ) + |M|)) :=
        add_le_add hE hZ
    _ ≤ (6 + 6 * (K + 1 + |M|)) * u + 6 * (K + 1) * u * u ^ (7 / 10 : ℝ) := by
        have hp : 0 ≤ u ^ (7 / 10 : ℝ) := (Real.rpow_pos_of_pos hu0 _).le
        have hM : |M| ≤ |M| * u := le_mul_of_one_le_right (abs_nonneg M) hu1
        nlinarith [abs_nonneg M, mul_nonneg hu0.le hp]
    _ ≤ u ^ 2 := hev

/-- `LogDerivStrip` follows from the zero-free strip. -/
theorem logDerivStrip_of_strip (hS : ZeroFreeStrip) : LogDerivStrip := by
  filter_upwards [logDeriv_nonprincipal hS, logDeriv_principal hS] with X hnp hp
  intro d _ hd χ w h1 h2 h3 h4
  by_cases hχ : χ = 1
  · subst hχ; exact hp d hd w h1 h2 h3 h4
  · exact hnp d hd χ hχ w h1 h2 h3

/-- `LogDerivStrip` from Khale's Theorem 1.1. -/
theorem logDerivStrip_of_khale (hK : KhaleThm11) : LogDerivStrip :=
  logDerivStrip_of_strip (zeroFreeStrip' hK.1)

end ShortKhale
