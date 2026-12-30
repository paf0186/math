import ListRepair.CubicRecord
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian

/-! The explicit two-sided Hoeffding bound for a uniform list of draws. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ListRepair

variable {A : Type*} [Fintype A] [Nonempty A]

theorem single_mgf (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) (t : ℝ) :
    uniformMean (fun a => Real.exp (t * (f a - uniformMean f))) ≤ Real.exp (t^2 / 2) := by
  classical
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let μ := Measure.uniformOfFinset (univ : Finset A)
  have hcard := Fintype.card_ne_zero (α := A)
  have hμ : IsProbabilityMeasure μ := by
    constructor
    rw [show μ = Measure.uniformOfFinset (univ : Finset A) from rfl,
      Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self, hcard]
  have hi (g : A → ℝ) : (∫ a, g a ∂μ) = uniformMean g := by
    rw [integral_fintype .of_finite]
    simp [μ,measureReal_def,uniformMean,← Finset.mul_sum,div_eq_inv_mul]
  have hh := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := -1) (b := 1)
    (measurable_of_finite f).aemeasurable (Filter.Eventually.of_forall fun a => abs_le.mp (hf a))
  have h := hh.mgf_le t
  rw [mgf,hi,hi] at h
  norm_num [Real.norm_eq_abs] at h
  exact h

theorem tuple_mgf (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) (t : ℝ) (m : ℕ) :
    uniformMean (fun s : Fin m → A =>
      Real.exp (t * ∑ k, (f (s k) - uniformMean f))) ≤ Real.exp (m * (t^2 / 2)) := by
  induction m with
  | zero => simp [uniformMean]
  | succ m ih =>
    rw [uniformMean_cons]
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_add,Real.exp_add,
      uniformMean_mul]
    rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    calc
      _ ≤ uniformMean (fun a => Real.exp (m * (t^2 / 2)) *
          Real.exp (t * (f a - uniformMean f))) := by
        apply uniformMean_mono
        intro a
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ih (by positivity)
      _ ≤ _ := by
        rw [uniformMean_mul]
        exact mul_le_mul_of_nonneg_left (single_mgf f hf t) (by positivity)

theorem uniform_tail (f : A → ℝ) (hf : ∀ a, |f a| ≤ 1) {m : ℕ} (hm : 0 < m)
    {δ : ℝ} (hd : 0 < δ) :
    uniformMean (fun s : Fin m → A =>
      if δ ≤ |(∑ k, f (s k)) / m - uniformMean f| then (1:ℝ) else 0) ≤
      2 * Real.exp (-(m:ℝ)*δ^2 / 2) := by
  let g (s : Fin m → A) := ∑ k, (f (s k) - uniformMean f)
  let c := Real.exp (-(m:ℝ)*δ^2)
  have hm' : 0 < (m:ℝ) := by positivity
  have he (s : Fin m → A) : (∑ k, f (s k)) / m - uniformMean f = g s / m := by
    simp only [g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
      mul_div_cancel_left₀ _ hm'.ne']
  have hp (s : Fin m → A) :
      (if δ ≤ |(∑ k, f (s k)) / m - uniformMean f| then (1:ℝ) else 0) ≤
        c * (Real.exp (δ * g s) + Real.exp (-δ * g s)) := by
    simp only [he,abs_div,abs_of_pos hm',le_div_iff₀ hm']
    unfold c
    split
    · rename_i h
      rw [mul_add,← Real.exp_add,← Real.exp_add]
      rcases le_abs.mp h with e|e
      · refine le_add_of_le_of_nonneg (Real.one_le_exp_iff.mpr ?_) (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left e hd.le]
      · refine le_add_of_nonneg_of_le (by positivity) (Real.one_le_exp_iff.mpr ?_)
        nlinarith [mul_le_mul_of_nonneg_left e hd.le]
    · positivity
  refine (uniformMean_mono hp).trans ?_
  rw [uniformMean_mul,uniformMean_add]
  have h := add_le_add (tuple_mgf f hf δ m) (tuple_mgf f hf (-δ) m)
  refine (mul_le_mul_of_nonneg_left h (show 0 ≤ c by unfold c; positivity)).trans_eq ?_
  rw [neg_sq,← two_mul,mul_left_comm,← Real.exp_add]
  congr 2
  ring

end ListRepair
