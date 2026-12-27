/- Source: claude-six-products, Young/Six/MainTerm.lean. -/
import Young.Filler.Main
import Young.Filler.Assembly
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# The singular integral: `MainTerm`

`Imod` is the Fourier transform of the density `g` of one model product
(`g_fourier`), so `Imod^(n+1)` is the transform of the `(n+1)`-fold
convolution `cr n`.  Fourier inversion gives the singular integral as
`cr n ((n+1)/2)`, which `cr_lower` bounds below by `0.06^n`.
-/

open Real Finset MeasureTheory FourierTransform Convolution

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- The convolution powers as complex functions. -/
noncomputable def crC (n : ℕ) (z : ℝ) : ℂ := (σ.cr n z : ℂ)

theorem crC_succ (n : ℕ) :
    σ.crC (n + 1) = σ.crC 0 ⋆[ContinuousLinearMap.mul ℂ ℂ] σ.crC n := by
  funext z
  simp only [crC, convolution_def, ContinuousLinearMap.mul_apply']
  rw [show σ.cr (n + 1) z = convolution σ.g (σ.cr n) (ContinuousLinearMap.mul ℝ ℝ) volume z from rfl,
    convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  rw [← integral_complex_ofReal]
  push_cast
  rfl

theorem integrable_crC (hb : σ.Basic) (n : ℕ) : Integrable (σ.crC n) :=
  (σ.cr_props hb n).2.1.ofReal

theorem continuous_crC (hb : σ.Basic) (n : ℕ) : Continuous (σ.crC n) :=
  Complex.continuous_ofReal.comp (σ.cr_props hb n).1

theorem fourier_crC_zero (hb : σ.Basic) (ξ : ℝ) : 𝓕 (σ.crC 0) ξ = σ.Imod (-ξ) := by
  rw [Real.fourier_real_eq, ← σ.g_fourier hb (-ξ)]
  congr 1; funext v
  simp only [crC, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [show σ.cr 0 v = σ.g v from rfl, e, mul_comm]
  congr 1; congr 1; push_cast; ring

theorem fourier_crC (hb : σ.Basic) (n : ℕ) (ξ : ℝ) :
    𝓕 (σ.crC n) ξ = σ.Imod (-ξ) ^ (n + 1) := by
  induction n generalizing ξ with
  | zero => rw [zero_add, pow_one]; exact σ.fourier_crC_zero hb ξ
  | succ n ih =>
    rw [σ.crC_succ n, Real.fourier_mul_convolution_eq (σ.integrable_crC hb 0)
      (σ.integrable_crC hb n), ih, σ.fourier_crC_zero hb ξ]
    ring

theorem integrable_fourier_crC (hb : σ.Basic) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (𝓕 (σ.crC n)) := by
  have heq : 𝓕 (σ.crC n) = fun ξ => σ.Imod (-ξ) ^ (n + 1) := funext (σ.fourier_crC hb n)
  rw [heq]
  have hi := σ.iDecay hb
  have hdom : Integrable fun ξ : ℝ => (4 : ℝ) ^ (n + 1) * (1 + ‖ξ‖) ^ (-(2 : ℝ)) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine hdom.mono' ((σ.continuous_Imod.comp continuous_neg).pow _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : (0 : ℝ) < 1 + |ξ| := by positivity
  have h2 : (1 : ℝ) ≤ 1 + |ξ| := by linarith [abs_nonneg ξ]
  rw [norm_pow, Real.norm_eq_abs, rpow_neg h1.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
    rpow_natCast]
  have hb4 : ‖σ.Imod (-ξ)‖ ≤ 4 / (1 + |ξ|) := by simpa using hi (-ξ)
  calc ‖σ.Imod (-ξ)‖ ^ (n + 1) ≤ (4 / (1 + |ξ|)) ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hb4 _
    _ = 4 ^ (n + 1) / (1 + |ξ|) ^ (n + 1) := by rw [div_pow]
    _ ≤ 4 ^ (n + 1) / (1 + |ξ|) ^ 2 := by
        gcongr <;> first | exact h2 | omega
    _ = 4 ^ (n + 1) * ((1 + |ξ|) ^ 2)⁻¹ := by rw [div_eq_mul_inv]

/-- Fourier inversion: the singular integral is the density of the `(n+1)`-fold sum. -/
theorem singular_eq (hb : σ.Basic) (n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
    ∫ u : ℝ, σ.Imod u ^ (n + 1) * e (-(c * u)) = (σ.cr n c : ℂ) := by
  have inv := (σ.continuous_crC hb n).fourierInv_fourier_eq (σ.integrable_crC hb n)
    (σ.integrable_fourier_crC hb n hn)
  have hc := congrFun inv c
  rw [fourierInv_eq_fourier_neg, Real.fourier_real_eq] at hc
  simp only [crC] at hc
  rw [← hc, ← integral_neg_eq_self]
  congr 1; funext v
  rw [σ.fourier_crC hb n v, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, e, mul_comm]
  congr 2; push_cast; ring

/-- `MainTerm` for six products. -/
theorem mainTerm (hb : σ.Basic) (h6 : σ.h = 6) : σ.MainTerm := by
  unfold MainTerm
  rw [h6]
  have := σ.singular_eq hb 5 (by norm_num) 3
  rw [show ((6 : ℕ) : ℝ) / 2 = 3 by norm_num]
  rw [show (6 : ℕ) = 5 + 1 from rfl, this, Complex.ofReal_re]
  have hl := σ.cr_lower hb 5 3 (by norm_num)
  calc (2 : ℝ) ^ (-21 : ℤ) ≤ (0.06 : ℝ) ^ 5 := by norm_num
    _ ≤ σ.cr 5 3 := hl

end Setup
end Young.Filler

namespace Young.Filler
namespace Setup
variable (σ : Setup)

/-- `MainTerm` for three products: the density at `3/2` of a sum of three model products. -/
theorem mainTerm3 (hb : σ.Basic) (h3 : σ.h = 3) : σ.MainTerm := by
  unfold MainTerm
  rw [h3]
  have := σ.singular_eq hb 2 (by norm_num) (3 / 2)
  rw [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num]
  rw [show (3 : ℕ) = 2 + 1 from rfl, this, Complex.ofReal_re]
  have hl := σ.cr_lower hb 2 (3 / 2) (by norm_num)
  calc (2 : ℝ) ^ (-21 : ℤ) ≤ (0.06 : ℝ) ^ 2 := by norm_num
    _ ≤ σ.cr 2 (3 / 2) := hl

end Setup
end Young.Filler
