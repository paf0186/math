/- Source: claude-six-products and codex-young-two, Young/Two/Bessel.lean. -/
import Young.Filler.Minor
import Young.Filler.Assembly

/-!
# two.tex Section 4: Bessel's inequality for the exceptional count

If every `m` in a finite set `M` has `|∫_0^1 L e(-mθ)| ≥ η`, then
`|M| η^2 ≤ ∫_0^1 |L|^2`.
-/

open Real Finset MeasureTheory

namespace Young.Filler

/-- Fourier coefficient on `[0,1]`. -/
noncomputable def coef (L : ℝ → ℂ) (m : ℤ) : ℂ := ∫ θ in (0 : ℝ)..1, L θ * e (-(m * θ))

theorem integral_e_sub (m m' : ℤ) :
    ∫ θ in (0 : ℝ)..1, e (m * θ) * (starRingEnd ℂ) (e (m' * θ)) = if m = m' then 1 else 0 := by
  have : ∀ θ : ℝ, e (m * θ) * (starRingEnd ℂ) (e (m' * θ)) = e (θ * ((m - m' : ℤ) : ℝ)) := by
    intro θ
    rw [Minor.conj_e, ← Minor.e_add]; congr 1; push_cast; ring
  simp_rw [this]
  rw [Minor.integral_e]
  simp [sub_eq_zero]

theorem bessel (L : ℝ → ℂ) (hL : IntervalIntegrable L volume 0 1)
    (hL2 : IntervalIntegrable (fun θ => ‖L θ‖ ^ 2) volume 0 1) (M : Finset ℤ) :
    ∑ m ∈ M, ‖coef L m‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖L θ‖ ^ 2 := by
  set c := coef L
  set P : ℝ → ℂ := fun θ => ∑ m ∈ M, c m * e (m * θ)
  have hPc : Continuous P := continuous_finsetSum _ fun m _ =>
    continuous_const.mul (continuous_e.comp (by fun_prop))
  have hP : IntervalIntegrable P volume 0 1 := hPc.intervalIntegrable _ _
  have hLP : IntervalIntegrable (fun θ => L θ * (starRingEnd ℂ) (P θ)) volume 0 1 :=
    hL.mul_continuousOn (Complex.continuous_conj.comp hPc).continuousOn
  -- `∫ L conj P = Σ |c_m|^2`
  have h1 : ∫ θ in (0 : ℝ)..1, L θ * (starRingEnd ℂ) (P θ) =
      ∑ m ∈ M, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    have : ∀ θ, L θ * (starRingEnd ℂ) (P θ) =
        ∑ m ∈ M, (starRingEnd ℂ) (c m) * (L θ * e (-(m * θ))) := by
      intro θ
      simp only [P, map_sum, map_mul, Minor.conj_e, mul_sum]
      refine sum_congr rfl fun m _ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_finset_sum
      (f := fun m θ => (starRingEnd ℂ) (c m) * (L θ * e (-((m : ℝ) * θ)))) (fun m _ =>
      (hL.mul_continuousOn (Continuous.continuousOn (continuous_e.comp
        (by fun_prop : Continuous fun θ : ℝ => -((m : ℝ) * θ))))).const_mul _)]
    refine sum_congr rfl fun m _ => ?_
    rw [intervalIntegral.integral_const_mul]
    show (starRingEnd ℂ) (c m) * c m = _
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- `∫ |P|^2 = Σ |c_m|^2`
  have h2 : ∫ θ in (0 : ℝ)..1, P θ * (starRingEnd ℂ) (P θ) = ∑ m ∈ M, ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
    have : ∀ θ, P θ * (starRingEnd ℂ) (P θ) = ∑ m ∈ M, ∑ m' ∈ M,
        (c m * (starRingEnd ℂ) (c m')) * (e (m * θ) * (starRingEnd ℂ) (e (m' * θ))) := by
      intro θ
      simp only [P]
      rw [map_sum, Finset.sum_mul_sum]
      refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => ?_
      rw [map_mul]; ring
    simp_rw [this]
    have ii : ∀ m m' : ℤ, IntervalIntegrable
        (fun θ : ℝ => e (m * θ) * (starRingEnd ℂ) (e (m' * θ))) volume 0 1 := fun m m' =>
      ((continuous_e.comp (by fun_prop)).mul
        (Complex.continuous_conj.comp (continuous_e.comp (by fun_prop)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_finset_sum
      (f := fun m θ => ∑ m' ∈ M, (c m * (starRingEnd ℂ) (c m')) *
        (e (m * θ) * (starRingEnd ℂ) (e (m' * θ)))) (fun m _ => by
      have := IntervalIntegrable.sum M (fun m' _ => (ii m m').const_mul (c m * (starRingEnd ℂ) (c m')))
      simpa [Finset.sum_fn] using this)]
    refine sum_congr rfl fun m hm => ?_
    rw [intervalIntegral.integral_finset_sum
      (f := fun m' θ => (c m * (starRingEnd ℂ) (c m')) *
        (e (m * θ) * (starRingEnd ℂ) (e (m' * θ)))) (fun m' _ => (ii m m').const_mul _)]
    simp_rw [intervalIntegral.integral_const_mul, integral_e_sub]
    rw [sum_eq_single m (fun m' _ hne => by rw [if_neg (Ne.symm hne), mul_zero])
      (fun h => absurd hm h), if_pos rfl, mul_one, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- positivity of `∫ |L - P|^2`
  have hnorm : ∀ θ, ‖L θ - P θ‖ ^ 2 = ‖L θ‖ ^ 2 - 2 * (L θ * (starRingEnd ℂ) (P θ)).re +
      ‖P θ‖ ^ 2 := by
    intro θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_sub]
    ring
  have hPP : ∀ θ, ‖P θ‖ ^ 2 = (P θ * (starRingEnd ℂ) (P θ)).re := by
    intro θ
    rw [Complex.mul_conj, ← Complex.normSq_eq_norm_sq]; simp
  have hre1 : ∫ θ in (0 : ℝ)..1, (L θ * (starRingEnd ℂ) (P θ)).re = ∑ m ∈ M, ‖c m‖ ^ 2 := by
    have := intervalIntegral.intervalIntegral_re hLP
    simp only [RCLike.re_to_complex] at this
    rw [this, h1, Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    exact Complex.ofReal_re _
  have hre2 : ∫ θ in (0 : ℝ)..1, ‖P θ‖ ^ 2 = ∑ m ∈ M, ‖c m‖ ^ 2 := by
    simp_rw [hPP]
    have := intervalIntegral.intervalIntegral_re
      ((hPc.mul (Complex.continuous_conj.comp hPc)).intervalIntegrable (μ := volume) 0 1)
    simp only [RCLike.re_to_complex, Pi.mul_apply, Function.comp_apply] at this
    rw [this, h2, Complex.re_sum]
    refine sum_congr rfl fun m _ => ?_
    exact Complex.ofReal_re _
  have hnn : 0 ≤ ∫ θ in (0 : ℝ)..1, ‖L θ - P θ‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun θ _ => by positivity
  have hiRe : IntervalIntegrable (fun θ => (L θ * (starRingEnd ℂ) (P θ)).re) volume 0 1 :=
    ⟨hLP.1.re, hLP.2.re⟩
  have hiP2 : IntervalIntegrable (fun θ => ‖P θ‖ ^ 2) volume 0 1 :=
    ((hPc.norm).pow 2).intervalIntegrable _ _
  simp_rw [hnorm] at hnn
  rw [intervalIntegral.integral_add (hL2.sub (hiRe.const_mul 2)) hiP2,
    intervalIntegral.integral_sub hL2 (hiRe.const_mul 2), intervalIntegral.integral_const_mul,
    hre1, hre2] at hnn
  linarith

/-- The count of large coefficients. -/
theorem bessel_count (L : ℝ → ℂ) (hL : IntervalIntegrable L volume 0 1)
    (hL2 : IntervalIntegrable (fun θ => ‖L θ‖ ^ 2) volume 0 1) (M : Finset ℤ) {η : ℝ}
    (hM : ∀ m ∈ M, η ≤ ‖coef L m‖) (hη : 0 ≤ η) :
    (M.card : ℝ) * η ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖L θ‖ ^ 2 := by
  refine le_trans ?_ (bessel L hL hL2 M)
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun m hm => pow_le_pow_left₀ hη (hM m hm) 2

end Young.Filler
