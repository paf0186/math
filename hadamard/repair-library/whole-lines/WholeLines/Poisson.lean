import WholeLines.Bernoulli
import Mathlib.Probability.Distributions.Poisson.Basic

/-! A comparison on all count events, including when the rate vanishes. -/
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace WholeLines.Bernoulli
open Classical Draw

theorem poisson_lower (u v : ℝ≥0) (A : Set ℕ) :
    (poissonMeasure u).real A * Real.exp (-(v:ℝ)) +
    (poissonMeasure u).real (shift A) * (Real.exp (-(v:ℝ)) * v) ≤
      (poissonMeasure (u+v)).real A := by
  let B := A ×ˢ ({0} : Set ℕ)
  let C := shift A ×ˢ ({1} : Set ℕ)
  have hd : Disjoint B C := by
    apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ ⟨_,hy⟩ ⟨_,hy'⟩
    simp at hy hy'
    omega
  have hs : B ∪ C ⊆ (fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' A := by
    rintro ⟨x,y⟩ (⟨hx,hy⟩|⟨hx,hy⟩)
    · simp at hy
      simpa [hy] using hx
    · simp at hy
      simpa [hy] using (show x+1 ∈ A from hx)
  have h := measureReal_mono (μ := (poissonMeasure u).prod (poissonMeasure v)) hs
  rw [measureReal_union hd (Set.to_countable _).measurableSet] at h
  unfold B C at h
  rw [measureReal_prod_prod,measureReal_prod_prod,poissonMeasure_real_singleton,
    poissonMeasure_real_singleton] at h
  rw [← poissonMeasure_conv_poissonMeasure,Measure.conv]
  simp only [measureReal_def]
  rw [Measure.map_apply (by fun_prop) (Set.to_countable A).measurableSet]
  simpa only [pow_zero,pow_one,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
    div_one,mul_one,measureReal_def] using h

theorem poisson_step (u v : ℝ≥0) (A : Set ℕ) :
    (1-(v:ℝ)) * (poissonMeasure u).real A + (v:ℝ) * (poissonMeasure u).real (shift A) ≤
      (poissonMeasure (u+v)).real A + (v:ℝ)^2 := by
  have he : 1-(v:ℝ) ≤ Real.exp (-(v:ℝ)) := by linarith [Real.add_one_le_exp (-(v:ℝ))]
  have h1 := mul_le_mul_of_nonneg_left he (measureReal_nonneg (μ := poissonMeasure u) (s := A))
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (show 0 ≤ (v:ℝ) from v.val_nonneg))
    (measureReal_nonneg (μ := poissonMeasure u) (s := shift A))
  have h3 := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := poissonMeasure u) (s := shift A))
    (sq_nonneg (v:ℝ))
  linear_combination h1 + h2 + h3 + poisson_lower u v A

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}

def rate (p : ℝ) (hp : 0 ≤ p) : ℝ≥0 := ⟨p^4, pow_nonneg hp _⟩

set_option maxHeartbeats 800000 in
theorem poisson_upper (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Finset (Finset I))
    (hf : ∀ Q ∈ F, Q.card = 4) {b : ℝ}
    (hb : ∀ Q ∈ F, ∀ S ⊆ F, Q ∉ S → spill p Q Q S + p^4 * spill p Q ∅ S ≤ b)
    (A : Set ℕ) :
    joint p ∅ F A ≤ (poissonMeasure (F.card * rate p hp)).real A +
      F.card * (2*b + p^8) := by
  let v := rate p hp
  have hv : (v:ℝ) = p^4 := rfl
  have aux (S : Finset (Finset I)) (hS : S ⊆ F) (U : Set ℕ) :
      joint p ∅ S U ≤ (poissonMeasure (S.card*v)).real U + S.card * (2*b+p^8) := by
    induction S using Finset.induction_on generalizing U with
    | empty =>
      by_cases hu : 0 ∈ U
      · have he := measureReal_mono (μ := poissonMeasure 0) (Set.singleton_subset_iff.mpr hu) (measure_ne_top _ _)
        rw [poissonMeasure_real_singleton] at he
        simpa [joint,hits,hu,mass_one] using he
      · simp [joint,hits,hu,mass,ind]
    | @insert Q S hq ih =>
      obtain ⟨hQ,hsub⟩ := insert_subset_iff.mp hS
      have he (V : Set ℕ) : |joint p Q S V - p^4 * joint p ∅ S V| ≤ b := by
        have h := joint_error hp hp' Q S V
        rw [hf Q hQ] at h
        exact h.trans (hb Q hQ S hsub hq)
      have h1 := mul_le_mul_of_nonneg_left (ih hsub U)
        (sub_nonneg.mpr (pow_le_one₀ hp hp' (n := 4)))
      have h2 := mul_le_mul_of_nonneg_left (ih hsub (shift U)) (pow_nonneg hp 4)
      have h3 := poisson_step (S.card*v) v U
      rw [hv] at h3
      rw [joint_insert p ∅ hq,empty_union,card_insert_of_notMem hq,Nat.cast_add,Nat.cast_one,
        add_mul,one_mul,Nat.cast_add,Nat.cast_one]
      linear_combination h1 + h2 + h3 + (abs_le.mp (he U)).1 + (abs_le.mp (he (shift U))).2
  exact aux _ (Subset.refl _) A

theorem poisson_distance (hp : 0 ≤ p) (hp' : p ≤ 1) (F : Finset (Finset I))
    (hf : ∀ Q ∈ F, Q.card = 4) {b : ℝ}
    (hb : ∀ Q ∈ F, ∀ S ⊆ F, Q ∉ S → spill p Q Q S + p^4 * spill p Q ∅ S ≤ b)
    (A : Set ℕ) :
    |mass p (fun R => hits F R ∈ A) -
       (poissonMeasure (F.card * rate p hp)).real A| ≤ F.card * (2*b+p^8) := by
  have h1 := poisson_upper hp hp' F hf hb A
  have h2 := poisson_upper hp hp' F hf hb Aᶜ
  rw [probReal_compl_eq_one_sub (Set.to_countable _).measurableSet] at h2
  simp only [joint,empty_subset,true_and,Set.mem_compl_iff] at h1 h2
  rw [mass_compl] at h2
  rw [abs_le]
  constructor <;> linarith

end WholeLines.Bernoulli
