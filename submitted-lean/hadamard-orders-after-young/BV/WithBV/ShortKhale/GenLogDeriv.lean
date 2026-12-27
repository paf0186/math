/- Source: claude-short-khale, WithBV/ShortKhale/GenLogDeriv.lean. -/
import WithBV.ShortKhale.GenStrip

/-!
# `L'/L` in the strip for moduli `(log X)^B`
-/

open Complex Real Filter BombieriVinogradov.SiegelWalfisz

namespace ShortKhale.Gen

/-- `LogDerivStrip` for nonprincipal characters. -/
theorem logDeriv_nonprincipalB (B : ℕ) (hS : ZeroFreeStrip B) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ B →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 → ∀ w : ℂ,
        1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
        ‖logDeriv χ.LFunction w‖ ≤ Real.log X ^ 2 := by
  obtain ⟨C1, hC1, hloc⟩ := local_logDeriv_all
  obtain ⟨C2, hC2, hcount⟩ := exists_ncard_zeroHeightWindow_le
  filter_upwards [hS, Real.tendsto_log_atTop.eventually
      (ev_np (((B : ℝ) + 4) * (C1 + 1)) (C2 * ((B : ℝ) + 4) / 6) (by positivity) (by positivity)),
    Real.tendsto_log_atTop.eventually (ev_small (1 / 2) (by norm_num)),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (3 : ℝ)] with
    X hSX hev hsm hu1 hX3
  intro d _ hd χ hχ w hre1 hre2 him
  set u := Real.log X with hu
  have hu0 : 0 < u := by linarith
  set η := u ^ (-(7 / 10 : ℝ)) with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos hu0 _
  have hηhalf : η ≤ 1 / 4 := by linarith
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  set ψ := χ.primitiveCharacter
  have hψ1 : ψ ≠ 1 := BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one χ hχ
  have hN3 : 3 ≤ χ.conductor :=
    BombieriVinogradov.DirichletCharacter.three_le_conductor_of_ne_one χ hχ
  have hNd : χ.conductor ≤ d := BombieriVinogradov.DirichletCharacter.conductor_le_level χ
  have hprod := LFunction_eq_primitive_mul_levelCorrection χ hχ
  -- the strip for χ, in the form used here
  have hX0 : (0 : ℝ) < X := by linarith
  have hX27 : (27 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hX3 3; norm_num at this; linarith
  have hX4 : X ^ 4 = X * X ^ 3 := by ring
  have hzero : ∀ z : ℂ, 1 - 2 * η ≤ z.re → |z.im| ≤ 3 * X ^ 3 → z ≠ 1 → χ.LFunction z ≠ 0 :=
    fun z h1 h2 h3 => hSX d hd χ z h1 h2 h3
  have hψw : ψ.LFunction w ≠ 0 := by
    intro h0
    by_cases hw1 : w = 1
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (.inl hψ1) (by rw [hw1]; simp) h0
    · apply hzero w (by linarith) (by nlinarith [pow_pos hX0 3]) hw1
      rw [hprod, h0, zero_mul]
  -- zeros of ψ near height `w.im` lie `η` to the left of `w`
  have hsep : ∀ p : SymmetricCompletedZeroIndex ψ, |w.im - (symmetricCompletedZeroValue p).im| < 1 →
      η ≤ w.re - (symmetricCompletedZeroValue p).re := by
    intro p hp
    set ρ := symmetricCompletedZeroValue p
    have hρψ : ψ.LFunction ρ = 0 := by
      by_contra hne
      exact ne_symmetricCompletedZeroValue_of_LFunction_ne_zero hψ1 hne p rfl
    have hρre := symmetricCompletedZeroValue_re_mem_Ioo hψ1 χ.primitiveCharacter_isPrimitive p
    have hρ1 : ρ ≠ 1 := fun h => by
      have h2 : ρ.re < 1 := hρre.2
      rw [h] at h2; simp at h2
    have hρim : |ρ.im| ≤ 3 * X ^ 3 := by
      have : |ρ.im| ≤ |w.im| + 1 := by
        have := abs_sub_abs_le_abs_sub ρ.im w.im
        rw [abs_sub_comm] at hp; linarith
      linarith
    by_contra hlt
    push Not at hlt
    apply hzero ρ (by linarith) hρim hρ1
    rw [hprod, hρψ, zero_mul]
  obtain ⟨hfin, hcard⟩ := hcount hN3 hψ1 χ.primitiveCharacter_isPrimitive w.im
  have hnear := near_sum_le hfin hη0 hsep
  have hlocal := hloc hN3 hψ1 χ.primitiveCharacter_isPrimitive (s := w) (by linarith) hre2 hψw
  have hlev := levelCorrection_half χ hχ (s := w) (by linarith) hψw
  -- sizes
  have hlogN : Real.log χ.conductor ≤ B * Real.log u := by
    calc Real.log χ.conductor ≤ Real.log (u ^ B) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < χ.conductor))
            ((by exact_mod_cast hNd : (χ.conductor : ℝ) ≤ d).trans hd)
      _ = B * Real.log u := by rw [Real.log_pow]
  have hlogd : Real.log d ≤ B * Real.log u := by
    calc Real.log d ≤ Real.log (u ^ B) :=
          Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))) hd
      _ = B * Real.log u := by rw [Real.log_pow]
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hlogT : Real.log (|w.im| + 2) ≤ 4 * u := by
    calc Real.log (|w.im| + 2) ≤ Real.log (X ^ 4) := by
          apply Real.log_le_log (by positivity)
          rw [hX4]; nlinarith
      _ = 4 * u := by rw [Real.log_pow]; push_cast; ring
  have hBlog : (B : ℝ) * Real.log u ≤ B * u := mul_le_mul_of_nonneg_left hlogu hB0
  have hA : Real.log χ.conductor + Real.log (|w.im| + 2) ≤ ((B : ℝ) + 4) * u := by nlinarith
  have hA0 : 0 ≤ Real.log χ.conductor + Real.log (|w.im| + 2) := by
    have : 0 ≤ Real.log χ.conductor := Real.log_natCast_nonneg _
    have : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
    linarith
  have hinvη : 1 / η = u ^ (7 / 10 : ℝ) := by
    rw [hη, Real.rpow_neg hu0.le, one_div, inv_inv]
  have hnear' : ((zeroHeightWindow (chi := ψ) w.im).ncard : ℝ) / η ≤
      6 * (C2 * ((B : ℝ) + 4) / 6) * u * u ^ (7 / 10 : ℝ) := by
    rw [div_eq_mul_one_div, hinvη]
    have hp : 0 ≤ u ^ (7 / 10 : ℝ) := (Real.rpow_pos_of_pos hu0 _).le
    have := mul_le_mul_of_nonneg_left hA hC2.le
    have := hcard.trans this
    nlinarith
  calc ‖logDeriv χ.LFunction w‖
      ≤ ‖logDeriv χ.LFunction w - logDeriv ψ.LFunction w‖ +
        ‖logDeriv ψ.LFunction w - (∑' p : SymmetricCompletedZeroIndex ψ,
          if |w.im - (symmetricCompletedZeroValue p).im| < 1 then
            1 / (w - symmetricCompletedZeroValue p) else 0)‖ +
        ‖∑' p : SymmetricCompletedZeroIndex ψ,
          if |w.im - (symmetricCompletedZeroValue p).im| < 1 then
            1 / (w - symmetricCompletedZeroValue p) else 0‖ := by
        have h1 := norm_add_le (logDeriv χ.LFunction w - logDeriv ψ.LFunction w)
          (logDeriv ψ.LFunction w)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (logDeriv ψ.LFunction w)
          (∑' p : SymmetricCompletedZeroIndex ψ,
            if |w.im - (symmetricCompletedZeroValue p).im| < 1 then
              1 / (w - symmetricCompletedZeroValue p) else 0) 0
        simp only [sub_zero] at h2
        simp only [sub_add_cancel] at h1
        linarith
    _ ≤ 3 * Real.log d + C1 * (Real.log χ.conductor + Real.log (|w.im| + 2)) +
          6 * (C2 * ((B : ℝ) + 4) / 6) * u * u ^ (7 / 10 : ℝ) := by
        gcongr
        exact hnear.trans hnear'
    _ ≤ (6 + 6 * (((B : ℝ) + 4) * (C1 + 1))) * u +
          6 * (C2 * ((B : ℝ) + 4) / 6) * u * u ^ (7 / 10 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hA hC1.le
        have h2 : 3 * Real.log d ≤ 3 * (B * u) := by linarith
        nlinarith
    _ ≤ u ^ 2 := hev

/-- `LogDerivStrip` for moduli `(log X)^B`. -/
def LogDerivStrip (B : ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ B →
    ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
      1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
      Real.log X ^ (-(7 / 10 : ℝ)) ≤ ‖w - 1‖ →
      ‖logDeriv χ.LFunction w‖ ≤ Real.log X ^ 2

/-- `LogDerivStrip` for the principal character. -/
theorem logDeriv_principalB (B : ℕ) (hB : 1 ≤ B) (hS : ZeroFreeStrip B) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ B → ∀ w : ℂ,
      1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
      Real.log X ^ (-(7 / 10 : ℝ)) ≤ ‖w - 1‖ →
      ‖logDeriv (1 : DirichletCharacter ℂ d).LFunction w‖ ≤ Real.log X ^ 2 := by
  obtain ⟨K, hK, hhigh⟩ := zeta_logDeriv_high
  obtain ⟨σ₁, hσ₁, M, hlow⟩ := zeta_logDeriv_low
  have hmin : 0 < min ((1 - σ₁) / 2) (1 / 6) := lt_min (by linarith) (by norm_num)
  filter_upwards [hS, Real.tendsto_log_atTop.eventually
      (ev_np (K + 1 + |M| + B) (K + 1) (by positivity) (by positivity)),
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
    have := hSX 1 (by push_cast; exact one_le_pow₀ hu1) (1 : DirichletCharacter ℂ 1) z h1 h2 h3
    rwa [DirichletCharacter.LFunction_modOne_eq] at this
  have hζw : riemannZeta w ≠ 0 := hzeta w (by linarith) (by linarith) hw1
  rw [logDeriv_trivChar_eq d hw1 (by linarith) hζw]
  have hE : ‖∑ p ∈ d.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) w‖ ≤ 3 * B * u := by
    calc _ ≤ ∑ p ∈ d.primeFactors, 3 * Real.log p :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
            norm_logDeriv_euler_le (Nat.prime_of_mem_primeFactors hp) (by linarith))
      _ = 3 * ∑ p ∈ d.primeFactors, Real.log p := by rw [Finset.mul_sum]
      _ ≤ 3 * Real.log d := by
          have := BombieriVinogradov.SiegelWalfisz.sum_log_primeFactors_le_log d; linarith
      _ ≤ 3 * B * u := by
          have : Real.log d ≤ B * Real.log u := by
            calc Real.log d ≤ Real.log (u ^ B) :=
                  Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)) hd
              _ = B * Real.log u := by rw [Real.log_pow]
          have := (Real.log_le_sub_one_of_pos hu0).trans (by linarith : u - 1 ≤ u)
          have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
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
    _ ≤ 3 * B * u + (4 * K * u + 4 * K * u * u ^ (7 / 10 : ℝ) + (u ^ (7 / 10 : ℝ) + |M|)) :=
        add_le_add hE hZ
    _ ≤ (6 + 6 * (K + 1 + |M| + B)) * u + 6 * (K + 1) * u * u ^ (7 / 10 : ℝ) := by
        have hp : 0 ≤ u ^ (7 / 10 : ℝ) := (Real.rpow_pos_of_pos hu0 _).le
        have hM : |M| ≤ |M| * u := le_mul_of_one_le_right (abs_nonneg M) hu1
        nlinarith [abs_nonneg M, mul_nonneg hu0.le hp]
    _ ≤ u ^ 2 := hev

/-- `LogDerivStrip` follows from the zero-free strip. -/
theorem logDerivStrip_of_stripB (B : ℕ) (hB : 1 ≤ B) (hS : ZeroFreeStrip B) : LogDerivStrip B := by
  filter_upwards [logDeriv_nonprincipalB B hS, logDeriv_principalB B hB hS] with X hnp hp
  intro d _ hd χ w h1 h2 h3 h4
  by_cases hχ : χ = 1
  · subst hχ; exact hp d hd w h1 h2 h3 h4
  · exact hnp d hd χ hχ w h1 h2 h3

end ShortKhale.Gen
