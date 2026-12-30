/- Source: claude-short-khale, WithBV/ShortKhale/GenContourPole.lean. -/
import WithBV.ShortKhale.GenContourSeries
import PrimeNumberTheoremAnd.ZetaBounds

/-!
# Holomorphy of `-L'/L` and the simple pole of the contour integrand

`Fχ_differentiableAt`: `-L'/L` is holomorphic where `L` is holomorphic and nonzero.
`gInt_pole`: for the principal character, `gInt(s) - bhat(p) Q^p/(s - p)` is bounded near
`p = -i xi`, the image of `w = 1`.
-/

open Real Complex Filter MeasureTheory Set Topology Asymptotics

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma Fχ_differentiableAt {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {w : ℂ}
    (h : w ≠ 1 ∨ χ ≠ 1) (hL : χ.LFunction w ≠ 0) : DifferentiableAt ℂ (Fχ χ) w := by
  have hU : ∃ U : Set ℂ, IsOpen U ∧ w ∈ U ∧ DifferentiableOn ℂ χ.LFunction U := by
    rcases h with h | h
    · refine ⟨{1}ᶜ, isOpen_compl_singleton, h, fun z hz => ?_⟩
      exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt
    · exact ⟨univ, isOpen_univ, mem_univ _, fun z _ =>
        (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr h)).differentiableWithinAt⟩
  obtain ⟨U, hUo, hwU, hdiff⟩ := hU
  have hd1 : DifferentiableAt ℂ χ.LFunction w := hdiff.differentiableAt (hUo.mem_nhds hwU)
  have hd2 : DifferentiableAt ℂ (deriv χ.LFunction) w :=
    (hdiff.deriv hUo).differentiableAt (hUo.mem_nhds hwU)
  exact (hd2.neg).div hd1 hL

/-- The Euler factor relating the principal character mod `d` to `zeta`. -/
noncomputable def Efac (d : ℕ) (w : ℂ) : ℂ := ∏ p ∈ d.primeFactors, (1 - (p : ℂ) ^ (-w))

lemma Efac_differentiable (d : ℕ) : Differentiable ℂ (Efac d) := by
  intro w
  unfold Efac
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const _).sub ((differentiableAt_id.neg).const_cpow (Or.inl hp0))

/-- `-L'/L(w, chi_0) - 1/(w - 1)` is bounded near `w = 1`. -/
lemma Fχ_principal_pole (d : ℕ) [NeZero d] :
    (fun w => Fχ (1 : DirichletCharacter ℂ d) w - (w - 1)⁻¹) =O[𝓝[≠] 1] (1 : ℂ → ℂ) := by
  have hE := Efac_differentiable d
  have hE1 : Efac d 1 ≠ 0 := eulerProd_ne_zero d (by norm_num)
  -- the Euler factor part
  have hcont : ContinuousAt (fun w => -(deriv (Efac d) w / Efac d w)) 1 := by
    have hdE : ContinuousAt (deriv (Efac d)) 1 :=
      ((hE.differentiableOn.deriv isOpen_univ).differentiableAt univ_mem).continuousAt
    exact (hdE.div hE.continuous.continuousAt hE1).neg
  have h1 : (fun w => -(deriv (Efac d) w / Efac d w)) =O[𝓝[≠] 1] (1 : ℂ → ℂ) :=
    (hcont.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  -- the zeta part
  obtain ⟨U, hU, hbdd⟩ := riemannZetaLogDerivResidue
  obtain ⟨M, hM⟩ := hbdd
  have h2 : (fun w => -(deriv riemannZeta w / riemannZeta w) - (w - 1)⁻¹) =O[𝓝[≠] 1]
      (1 : ℂ → ℂ) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [sdiff_mem_nhdsWithin_compl hU {1}] with w hw
    have := hM ⟨w, hw, rfl⟩
    simpa using this
  -- the identity
  have hζ : ∀ᶠ w in 𝓝[≠] (1 : ℂ), riemannZeta w ≠ 0 := by
    filter_upwards [riemannZeta_residue_one.eventually_ne one_ne_zero] with w hw
    intro h; apply hw; rw [h, mul_zero]
  have hEne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), Efac d w ≠ 0 :=
    nhdsWithin_le_nhds (hE.continuous.continuousAt.eventually_ne hE1)
  refine (h1.add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hζ, hEne, self_mem_nhdsWithin] with w hzw hEw hw1
  have hw1' : w ≠ 1 := hw1
  have heq : (1 : DirichletCharacter ℂ d).LFunction =ᶠ[𝓝 w] fun z => Efac d z * riemannZeta z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hw1'] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hder : deriv (1 : DirichletCharacter ℂ d).LFunction w =
      deriv (Efac d) w * riemannZeta w + Efac d w * deriv riemannZeta w := by
    rw [heq.deriv_eq]
    exact deriv_mul (hE w) (differentiableAt_riemannZeta hw1')
  have hval : (1 : DirichletCharacter ℂ d).LFunction w = Efac d w * riemannZeta w :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hw1'
  simp only [Fχ]
  rw [hder, hval]
  field_simp
  ring


/-- The contour integrand has a simple pole at `p = -i xi` with residue `bhat(p) Q^p`. -/
lemma gInt_pole {b : ℝ → ℝ} (hb : AdmB b) (X : ℝ) (hQ : 0 < Q X) (d : ℕ) [NeZero d] (ξ : ℝ) :
    (gInt b X (1 : DirichletCharacter ℂ d) ξ - fun s =>
      bhat b (-(ξ : ℂ) * I) * (Q X : ℂ) ^ (-(ξ : ℂ) * I) / (s - -(ξ : ℂ) * I)) =O[𝓝[≠] (-(ξ : ℂ) * I)]
      (1 : ℂ → ℂ) := by
  set p : ℂ := -(ξ : ℂ) * I with hp
  set h : ℂ → ℂ := fun s => bhat b s * (Q X : ℂ) ^ s with hh
  have hQ0 : (Q X : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hdiff : Differentiable ℂ h := fun s =>
    (hb.bhat_differentiable s).mul ((differentiableAt_id).const_cpow (Or.inl hQ0))
  -- `h` is bounded near `p`
  have hbd : h =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    ((hdiff p).continuousAt.tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
  -- the slope of `h` is bounded near `p`
  have hslope : (fun s => (h s - h p) / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have := hasDerivAt_iff_tendsto_slope.mp (hdiff p).hasDerivAt
    refine (this.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
    filter_upwards with s
    rw [slope_def_field]
  -- the shifted pole of `-L'/L`
  have htend : Tendsto (fun s : ℂ => 1 + ξ * I + s) (𝓝[≠] p) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun s : ℂ => 1 + ξ * I + s) (𝓝 p) (𝓝 (1 + ξ * I + p)) :=
        (continuous_const.add continuous_id).tendsto p
      rw [show 1 + ξ * I + p = 1 by rw [hp]; ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro h1
      apply hs
      simp only [mem_singleton_iff] at h1 ⊢
      rw [hp]; linear_combination h1
  have hF := (Fχ_principal_pole d).comp_tendsto htend
  have hprod : (fun s => h s * ((fun w => Fχ (1 : DirichletCharacter ℂ d) w - (w - 1)⁻¹) ∘
      fun s : ℂ => 1 + ξ * I + s) s) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    (hbd.mul hF).congr' EventuallyEq.rfl (Eventually.of_forall fun x => by simp)
  refine (hprod.add hslope).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s - p ≠ 0 := sub_ne_zero.mpr hs
  have hw : 1 + ξ * I + s - 1 = s - p := by rw [hp]; ring
  simp only [Pi.sub_apply, Function.comp_apply, gInt]
  rw [hw]
  field_simp
  ring

end ShortKhale.Gen
