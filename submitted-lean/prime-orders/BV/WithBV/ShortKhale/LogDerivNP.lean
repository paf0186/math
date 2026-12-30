/- Source: claude-short-khale, WithBV/ShortKhale/LogDerivNP.lean. -/
import WithBV.ShortKhale.Core
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Horizontal.LocalLogDerivativeBound
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.Horizontal.ZeroHeightWindowCountBound
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LevelCorrectionEulerProduct
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.LevelCorrectionFactorNonvanishing
import BombieriVinogradov.Proof.SiegelWalfisz.ZeroFree.PrimeDivisorLogSum

/-!
# `L'/L` in the zero-free strip: nonprincipal characters

The local partial fraction bound of kimihiro64/bombieri-vinogradov
(`exists_norm_logDeriv_LFunction_sub_nearZeroSum_le`) holds for heights `|T| >= 2`.
`local_logDeriv_all` extends it to all heights for `1/2 <= Re s <= 2`, the only new input
being a compactness bound for the gamma factor at heights below 2.
-/

open Complex Real Filter BombieriVinogradov.SiegelWalfisz

namespace ShortKhale

/-- `logDeriv f` is bounded on a compact set inside an open set where `f` is holomorphic,
if `f` has no zero on the compact set. -/
lemma logDeriv_bdd_compact {f : ℂ → ℂ} {U K : Set ℂ} (hU : IsOpen U) (hKU : K ⊆ U)
    (hK : IsCompact K) (hf : DifferentiableOn ℂ f U) (hne : ∀ z ∈ K, f z ≠ 0) :
    ∃ M, ∀ z ∈ K, ‖logDeriv f z‖ ≤ M := by
  have hd : ContinuousOn (deriv f) K := ((hf.deriv hU).continuousOn).mono hKU
  have hc : ContinuousOn f K := hf.continuousOn.mono hKU
  have hq : ContinuousOn (fun z => deriv f z / f z) K := hd.div hc hne
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hq
  exact ⟨M, fun z hz => by rw [logDeriv_apply]; exact hM z hz⟩

/-- The gamma factor's logarithmic derivative on `1/2 <= Re s <= 2`, all heights. -/
lemma gamma_logDeriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ},
      1 / 2 ≤ s.re → s.re ≤ 2 → ‖logDeriv χ.gammaFactor s‖ ≤ C * Real.log (|s.im| + 2) := by
  obtain ⟨CH, hCH, hHigh⟩ := exists_norm_logDeriv_gammaFactor_horizontal_strip_le_log
  let K : Set ℂ := Complex.re ⁻¹' Set.Icc (1 / 2) 2 ∩ Complex.im ⁻¹' Set.Icc (-2) 2
  let U : Set ℂ := {z | 1 / 4 < z.re}
  have hK : IsCompact K := by
    have : K = (Set.Icc (1 / 2 : ℝ) 2) ×ℂ (Set.Icc (-2 : ℝ) 2) := rfl
    rw [this]; exact (isCompact_Icc).reProdIm isCompact_Icc
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hKU : K ⊆ U := fun z hz => by
    have := hz.1.1; show 1 / 4 < z.re; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiffG : ∀ z ∈ U, DifferentiableAt ℂ Gammaℝ z := fun z hz => by
    have hre : 0 < z.re := by have : 1 / 4 < z.re := hz; linarith
    have := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hre))
    have heq : (fun s => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by funext s; simp
    rwa [heq] at this
  obtain ⟨M1, hM1⟩ := logDeriv_bdd_compact hU hKU hK (f := Gammaℝ)
    (fun z hz => (hdiffG z hz).differentiableWithinAt)
    (fun z hz => Gammaℝ_ne_zero_of_re_pos (by have := hz.1.1; linarith))
  obtain ⟨M0, hM0⟩ := logDeriv_bdd_compact hU hKU hK (f := fun s => Gammaℝ (s + 1))
    (fun z hz => by
      have h1 : (z + 1) ∈ U := by show 1 / 4 < (z + 1).re; simp; have : 1 / 4 < z.re := hz; linarith
      exact ((hdiffG _ h1).comp z ((differentiableAt_id).add_const 1)).differentiableWithinAt)
    (fun z hz => Gammaℝ_ne_zero_of_re_pos (by simp; have := hz.1.1; linarith))
  refine ⟨CH + (|M1| + |M0|) / Real.log 2 + 1, by positivity, ?_⟩
  intro N χ s hs1 hs2
  have hL : Real.log 2 ≤ Real.log (|s.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hL0 : 0 < Real.log (|s.im| + 2) := lt_of_lt_of_le hlog2 hL
  by_cases hT : 2 ≤ |s.im|
  · have := hHigh χ (by linarith) hs2 hT
    calc _ ≤ CH * Real.log (|s.im| + 2) := this
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hL0.le
        have : 0 ≤ (|M1| + |M0|) / Real.log 2 := by positivity
        linarith
  · push Not at hT
    have hsK : s ∈ K := ⟨⟨hs1, hs2⟩, by
      have := abs_lt.mp hT; exact ⟨this.1.le, this.2.le⟩⟩
    have hbound : ‖logDeriv χ.gammaFactor s‖ ≤ |M1| + |M0| := by
      rcases χ.even_or_odd with he | ho
      · have hfun : χ.gammaFactor = Gammaℝ := funext he.gammaFactor_def
        rw [hfun]
        linarith [hM1 s hsK, le_abs_self M1, abs_nonneg M0]
      · have hfun : χ.gammaFactor = fun s => Gammaℝ (s + 1) := funext ho.gammaFactor_def
        rw [hfun]
        linarith [hM0 s hsK, le_abs_self M0, abs_nonneg M1]
    calc _ ≤ |M1| + |M0| := hbound
      _ = ((|M1| + |M0|) / Real.log 2) * Real.log 2 := by field_simp
      _ ≤ ((|M1| + |M0|) / Real.log 2) * Real.log (|s.im| + 2) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hL0.le
          linarith


/-- kimihiro's local partial fraction bound, for all heights when `1/2 <= Re s <= 2`. -/
theorem local_logDeriv_all :
    ∃ C : ℝ, 0 < C ∧
      ∀ {N : ℕ} [NeZero N], 3 ≤ N → ∀ {χ : DirichletCharacter ℂ N},
        χ ≠ 1 → χ.IsPrimitive → ∀ {s : ℂ}, 1 / 2 ≤ s.re → s.re ≤ 2 →
          χ.LFunction s ≠ 0 →
            ‖logDeriv χ.LFunction s -
              (∑' p : SymmetricCompletedZeroIndex χ,
                if |s.im - (symmetricCompletedZeroValue p).im| < 1 then
                  1 / (s - symmetricCompletedZeroValue p) else 0)‖ ≤
              C * (Real.log N + Real.log (|s.im| + 2)) := by
  obtain ⟨CReference, hCReferencePos, hReference⟩ :=
    exists_norm_logDeriv_LFunction_le_log_of_re_eq_two
  obtain ⟨CGamma, hCGammaPos, hGamma⟩ := gamma_logDeriv_bound
  obtain ⟨CZero, hCZeroPos, hZero⟩ := exists_norm_tsum_zeroDifference_sub_near_le
  refine ⟨CReference + 2 * CGamma + CZero, by positivity, ?_⟩
  intro N _ hN χ hχ hPrimitive s hs1 hs2 hLne
  set T := s.im with hT
  let w : ℂ := ((2 : ℝ) : ℂ) + (T : ℂ) * I
  have hsNe : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hsNegOne : -1 < s.re := by linarith
  have hGammaNe : χ.gammaFactor s ≠ 0 :=
    DirichletCharacter.gammaFactor_ne_zero_of_neg_one_lt_re_of_ne_zero χ hsNegOne hsNe
  have hGammaDiff : DifferentiableAt ℂ χ.gammaFactor s :=
    DirichletCharacter.differentiableAt_gammaFactor_of_neg_one_lt_re_of_ne_zero χ hsNegOne hsNe
  have hsAway := ne_symmetricCompletedZeroValue_of_LFunction_ne_zero hχ hLne
  have hwRe : w.re = 2 := by simp [w]
  have hwIm : w.im = T := by simp [w]
  have hExact := logDeriv_LFunction_eq_reference_add_zero_difference
    hχ hPrimitive hLne hGammaNe hGammaDiff T
  have hZeroBound := hZero hN hχ hPrimitive (T := T) (s := s) rfl (by linarith) hs2 hsAway
  have hRef : ‖logDeriv χ.LFunction w‖ ≤ CReference * Real.log (|T| + 2) := by
    have := hReference χ hwRe; rwa [hwIm] at this
  have hGs : ‖logDeriv χ.gammaFactor s‖ ≤ CGamma * Real.log (|T| + 2) := hGamma χ hs1 hs2
  have hGw : ‖logDeriv χ.gammaFactor w‖ ≤ CGamma * Real.log (|T| + 2) := by
    have := hGamma χ (s := w) (by rw [hwRe]; norm_num) (by rw [hwRe]); rwa [hwIm] at this
  have hLogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hLogT : 0 ≤ Real.log (|T| + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
  set A := Real.log N + Real.log (|T| + 2)
  have hTA : Real.log (|T| + 2) ≤ A := le_add_of_nonneg_left hLogN
  set nearT := ∑' p : SymmetricCompletedZeroIndex χ,
      if |T - (symmetricCompletedZeroValue p).im| < 1 then 1 / (s - symmetricCompletedZeroValue p)
      else 0
  set zd := ∑' p : SymmetricCompletedZeroIndex χ,
      (1 / (s - symmetricCompletedZeroValue p) - 1 / (w - symmetricCompletedZeroValue p))
  have hExact' : logDeriv χ.LFunction s =
      logDeriv χ.LFunction w - logDeriv χ.gammaFactor s + logDeriv χ.gammaFactor w + zd := by
    simpa [w, zd] using hExact
  have hZ : ‖zd - nearT‖ ≤ CZero * A := by simpa [w, zd, nearT, A] using hZeroBound
  rw [hExact']
  calc ‖logDeriv χ.LFunction w - logDeriv χ.gammaFactor s + logDeriv χ.gammaFactor w + zd - nearT‖
      = ‖(logDeriv χ.LFunction w - logDeriv χ.gammaFactor s + logDeriv χ.gammaFactor w) +
          (zd - nearT)‖ := by ring_nf
    _ ≤ ‖logDeriv χ.LFunction w‖ + ‖logDeriv χ.gammaFactor s‖ + ‖logDeriv χ.gammaFactor w‖ +
          ‖zd - nearT‖ := by
        have h1 := norm_add_le (logDeriv χ.LFunction w - logDeriv χ.gammaFactor s +
          logDeriv χ.gammaFactor w) (zd - nearT)
        have h2 := norm_add_le (logDeriv χ.LFunction w - logDeriv χ.gammaFactor s)
          (logDeriv χ.gammaFactor w)
        have h3 := norm_sub_le (logDeriv χ.LFunction w) (logDeriv χ.gammaFactor s)
        linarith
    _ ≤ CReference * A + CGamma * A + CGamma * A + CZero * A := by
        gcongr
        · exact hRef.trans (mul_le_mul_of_nonneg_left hTA hCReferencePos.le)
        · exact hGs.trans (mul_le_mul_of_nonneg_left hTA hCGammaPos.le)
        · exact hGw.trans (mul_le_mul_of_nonneg_left hTA hCGammaPos.le)
    _ = (CReference + 2 * CGamma + CZero) * A := by ring


/-- The near-zero sum when every zero in the window lies at least `η` to the left of `s`. -/
lemma near_sum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {s : ℂ} (hfin :
    (zeroHeightWindow (chi := χ) s.im).Finite) {η : ℝ} (hη : 0 < η)
    (hsep : ∀ p : SymmetricCompletedZeroIndex χ, |s.im - (symmetricCompletedZeroValue p).im| < 1 →
      η ≤ s.re - (symmetricCompletedZeroValue p).re) :
    ‖∑' p : SymmetricCompletedZeroIndex χ,
        if |s.im - (symmetricCompletedZeroValue p).im| < 1 then
          1 / (s - symmetricCompletedZeroValue p) else 0‖ ≤
      ((zeroHeightWindow (chi := χ) s.im).ncard : ℝ) / η := by
  rw [tsum_eq_sum (s := hfin.toFinset) (fun p hp => by
    rw [Set.Finite.mem_toFinset] at hp
    exact if_neg hp)]
  rw [Set.ncard_eq_toFinset_card _ hfin, div_eq_mul_one_div, ← nsmul_eq_mul,
    ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [Set.Finite.mem_toFinset] at hp
  have hp' : |s.im - (symmetricCompletedZeroValue p).im| < 1 := hp
  rw [if_pos hp', norm_div, norm_one]
  have hsep' := hsep p hp'
  have : η ≤ ‖s - symmetricCompletedZeroValue p‖ := by
    calc η ≤ (s - symmetricCompletedZeroValue p).re := by simpa using hsep'
      _ ≤ ‖s - symmetricCompletedZeroValue p‖ := Complex.re_le_norm _
  exact one_div_le_one_div_of_le hη this

lemma norm_prime_cpow_le_three_quarters {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith)
    _ ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num

/-- The level correction for `Re s >= 1/2`. -/
lemma levelCorrection_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) [NeZero χ.conductor]
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) (hPne : χ.primitiveCharacter.LFunction s ≠ 0) :
    ‖logDeriv χ.LFunction s - logDeriv χ.primitiveCharacter.LFunction s‖ ≤ 3 * Real.log N := by
  have hprim := BombieriVinogradov.DirichletCharacter.primitiveCharacter_ne_one_of_ne_one χ hχ
  have hre : 0 < s.re := by linarith
  have hFactor : ∀ p ∈ N.primeFactors, levelCorrectionFactor χ p s ≠ 0 := fun p hp =>
    levelCorrectionFactor_ne_zero_of_re_pos χ (Nat.prime_of_mem_primeFactors hp) hre
  have hCorr : levelCorrection χ s ≠ 0 := Finset.prod_ne_zero_iff.mpr hFactor
  have hFun : χ.LFunction = fun z => χ.primitiveCharacter.LFunction z * levelCorrection χ z := by
    funext z; exact LFunction_eq_primitive_mul_levelCorrection χ hχ z
  have hsplit : logDeriv χ.LFunction s =
      logDeriv χ.primitiveCharacter.LFunction s + logDeriv (levelCorrection χ) s := by
    rw [hFun]
    exact logDeriv_fun_mul s hPne hCorr
      (DirichletCharacter.differentiable_LFunction hprim).differentiableAt
      (by
        change DifferentiableAt ℂ (fun z : ℂ => ∏ p ∈ N.primeFactors, levelCorrectionFactor χ p z) s
        exact DifferentiableAt.fun_finsetProd (fun p hp =>
          differentiableAt_levelCorrectionFactor χ (Nat.prime_of_mem_primeFactors hp) s))
  have hsum : logDeriv (levelCorrection χ) s =
      ∑ p ∈ N.primeFactors, logDeriv (levelCorrectionFactor χ p) s := by
    change logDeriv (fun z : ℂ => ∏ p ∈ N.primeFactors, levelCorrectionFactor χ p z) s = _
    exact logDeriv_fun_prod hFactor (fun p hp =>
      differentiableAt_levelCorrectionFactor χ (Nat.prime_of_mem_primeFactors hp) s)
  rw [hsplit, add_sub_cancel_left, hsum]
  have hterm : ∀ p ∈ N.primeFactors, ‖logDeriv (levelCorrectionFactor χ p) s‖ ≤ 3 * Real.log p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpow := norm_prime_cpow_le_three_quarters hpp hs
    have hc : ‖χ.primitiveCharacter p‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hcp : ‖χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖ ≤ 3 / 4 := by
      rw [norm_mul]; nlinarith [norm_nonneg ((p : ℂ) ^ (-s)), norm_nonneg (χ.primitiveCharacter p)]
    have hden : 1 / 4 ≤ ‖levelCorrectionFactor χ p s‖ := by
      have := norm_sub_norm_le (1 : ℂ) (χ.primitiveCharacter p * (p : ℂ) ^ (-s))
      rw [norm_one] at this
      change 1 / 4 ≤ ‖1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)‖
      linarith
    have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    rw [logDeriv_levelCorrectionFactor, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlog]
    rw [div_le_iff₀ (by linarith)]
    have h1 : ‖χ.primitiveCharacter p‖ * Real.log p * ‖(p : ℂ) ^ (-s)‖ ≤ Real.log p * (3 / 4) := by
      have := mul_le_mul hc hpow (norm_nonneg _) zero_le_one
      nlinarith [norm_nonneg ((p : ℂ) ^ (-s)), norm_nonneg (χ.primitiveCharacter p)]
    nlinarith
  calc _ ≤ ∑ p ∈ N.primeFactors, ‖logDeriv (levelCorrectionFactor χ p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ N.primeFactors, 3 * Real.log p := Finset.sum_le_sum hterm
    _ = 3 * ∑ p ∈ N.primeFactors, Real.log p := by rw [Finset.mul_sum]
    _ ≤ 3 * Real.log N := by
        have := sum_log_primeFactors_le_log N
        linarith


lemma ev_np (C1 C2 : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) :
    ∀ᶠ u : ℝ in atTop, (6 + 6 * C1) * u + 6 * C2 * u * u ^ (7 / 10 : ℝ) ≤ u ^ 2 := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).eventually_ge_atTop
    (12 * C2), eventually_ge_atTop (12 + 12 * C1)] with u h1 h2
  have hu0 : 0 < u := by linarith
  have hsplit : u ^ (7 / 10 : ℝ) * u ^ (3 / 10 : ℝ) = u := by
    rw [← Real.rpow_add hu0]; norm_num
  have hp : 0 < u ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hu0 _
  have hA : 12 * C2 * u ^ (7 / 10 : ℝ) ≤ u := by
    calc 12 * C2 * u ^ (7 / 10 : ℝ) ≤ u ^ (3 / 10 : ℝ) * u ^ (7 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 hp.le
      _ = u := by rw [mul_comm]; exact hsplit
  nlinarith

/-- `LogDerivStrip` for nonprincipal characters. -/
theorem logDeriv_nonprincipal (hS : ZeroFreeStrip) :
    ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 → ∀ w : ℂ,
        1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
        ‖logDeriv χ.LFunction w‖ ≤ Real.log X ^ 2 := by
  obtain ⟨C1, hC1, hloc⟩ := local_logDeriv_all
  obtain ⟨C2, hC2, hcount⟩ := exists_ncard_zeroHeightWindow_le
  filter_upwards [hS, Real.tendsto_log_atTop.eventually (ev_np C1 C2 hC1 hC2),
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
  have hlogN : Real.log χ.conductor ≤ 2 * Real.log u := by
    calc Real.log χ.conductor ≤ Real.log (u ^ 2) :=
          Real.log_le_log (by exact_mod_cast (by omega : 0 < χ.conductor))
            ((by exact_mod_cast hNd : (χ.conductor : ℝ) ≤ d).trans hd)
      _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; ring
  have hlogd : Real.log d ≤ 2 * Real.log u := by
    calc Real.log d ≤ Real.log (u ^ 2) :=
          Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))) hd
      _ = 2 * Real.log u := by rw [Real.log_pow]; push_cast; ring
  have hlogu : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  have hlogT : Real.log (|w.im| + 2) ≤ 4 * u := by
    calc Real.log (|w.im| + 2) ≤ Real.log (X ^ 4) := by
          apply Real.log_le_log (by positivity)
          rw [hX4]; nlinarith
      _ = 4 * u := by rw [Real.log_pow]; push_cast; ring
  have hA : Real.log χ.conductor + Real.log (|w.im| + 2) ≤ 6 * u := by linarith
  have hA0 : 0 ≤ Real.log χ.conductor + Real.log (|w.im| + 2) := by
    have : 0 ≤ Real.log χ.conductor := Real.log_natCast_nonneg _
    have : 0 ≤ Real.log (|w.im| + 2) := Real.log_nonneg (by linarith [abs_nonneg w.im])
    linarith
  have hinvη : 1 / η = u ^ (7 / 10 : ℝ) := by
    rw [hη, Real.rpow_neg hu0.le, one_div, inv_inv]
  have hnear' : ((zeroHeightWindow (chi := ψ) w.im).ncard : ℝ) / η ≤ 6 * C2 * u * u ^ (7 / 10 : ℝ) := by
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
          6 * C2 * u * u ^ (7 / 10 : ℝ) := by
        gcongr
        exact hnear.trans hnear'
    _ ≤ (6 + 6 * C1) * u + 6 * C2 * u * u ^ (7 / 10 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hA hC1.le
        nlinarith
    _ ≤ u ^ 2 := hev

end ShortKhale
