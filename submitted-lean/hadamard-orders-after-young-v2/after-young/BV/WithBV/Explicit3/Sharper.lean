/- Source: claude-lean-analytic, Young/Explicit3/Sharper.lean. -/
/-
The sharper estimate of smaller-full.tex, Appendix A: on the arcs of level `T` the mean
square of a sum over primes above `X` is at most `e (1 + log T)³ / log (X+1)` times the full
mean square, which by Parseval is the sum of squared coefficients.
-/
import WithBV.Explicit3.RoughSum
import WithBV.Circle.LinSing

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- Parseval for `Fsum` with real coefficients. -/
theorem parseval_Fsum (S : Finset ℕ) (c : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖Fsum S (fun n => (c n : ℂ)) α‖ ^ 2 = ∑ n ∈ S, c n ^ 2 := by
  have p := Young.Linear.parseval_gen S c (le_refl 1)
  have eqf : (fun α : ℝ => ‖Fsum S (fun n => (c n : ℂ)) α‖ ^ 2) = fun α =>
      Complex.reCLM ((∑ n ∈ S, (c n : ℂ) * ee (((1 : ℕ) : ℝ) * n * α)) *
        star (∑ n ∈ S, (c n : ℂ) * ee (((1 : ℕ) : ℝ) * n * α))) := by
    funext α
    have : ∑ n ∈ S, (c n : ℂ) * ee (((1 : ℕ) : ℝ) * n * α) = Fsum S (fun n => (c n : ℂ)) α := by
      unfold Fsum; refine sum_congr rfl fun n _ => ?_; congr 2; push_cast; ring
    rw [this, Young.Linear.norm_sq_eq_re]; rfl
  rw [eqf, ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM (by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop), p]
  simp only [Complex.reCLM_apply]
  rw [Complex.re_sum]
  refine sum_congr rfl fun n _ => ?_
  norm_cast

/-- The sharper estimate: for `T ≥ 3`, `2 T³ X² < Y` and `S` a set of primes above `X`,
`∫_{arcs of level T} |F|² ≤ e (1 + log T)³ / log (X+1) · ∑ |c n|²`. -/
theorem sharper (S : Finset ℕ) (c : ℕ → ℝ) {T X : ℕ} {Y : ℝ} (hT : 3 ≤ T) (hX : 1 ≤ X)
    (hY : 2 * (T : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y) (hS : ∀ n ∈ S, n.Prime ∧ X < n) :
    ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S (fun n => (c n : ℂ)) α‖ ^ 2) α ≤
      Real.exp 1 * (1 + Real.log T) ^ 3 / Real.log (X + 1) * ∑ n ∈ S, c n ^ 2 := by
  have tr := translated_arcs S (fun n => (c n : ℂ)) (by omega : 1 ≤ T) hY hS
  rw [parseval_Fsum] at tr
  have low := rough_sum_lower hT X
  set I := ∫ α in (0 : ℝ)..1,
    (Arc T Y).indicator (fun α => ‖Fsum S (fun n => (c n : ℂ)) α‖ ^ 2) α
  have I0 : 0 ≤ I := intervalIntegral.integral_nonneg (by norm_num) fun α _ =>
    Set.indicator_nonneg (fun _ _ => by positivity) α
  have logX : 0 < Real.log (X + 1) := Real.log_pos (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast hX
    linarith)
  have D : 0 < Real.exp 1 * (1 + Real.log T) ^ 3 := by
    have : 0 < Real.log T := Real.log_pos (by norm_cast; omega)
    positivity
  set L := Real.log (X + 1) / (Real.exp 1 * (1 + Real.log T) ^ 3)
  have L0 : 0 < L := by positivity
  have : L * I ≤ ∑ n ∈ S, c n ^ 2 :=
    (mul_le_mul_of_nonneg_right low I0).trans tr
  have eq : Real.exp 1 * (1 + Real.log T) ^ 3 / Real.log (X + 1) = 1 / L := by
    unfold L; field_simp
  rw [eq, div_mul_eq_mul_div, one_mul, le_div_iff₀ L0, mul_comm]
  exact this

end

end Young.Explicit3
