import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [IsProbabilityMeasure μ]

private theorem exp_le_quad {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x^2 := by
  have hb := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith

theorem centered_mgf {X : Ω → ℝ} (hX : Measurable X)
    (hbound : ∀ ω, |X ω| ≤ 2) (hmean : ∫ ω, X ω ∂μ = 0)
    {v t : ℝ} (hvar : ∫ ω, (X ω)^2 ∂μ ≤ v) (ht : |t| ≤ 1/2) :
    mgf X μ t ≤ Real.exp (t^2 * v) := by
  have ha (ω : Ω) : |t * X ω| ≤ 1 := by
    rw [abs_mul]
    calc
      _ ≤ (1/2 : ℝ) * 2 := mul_le_mul ht (hbound ω) (abs_nonneg _) (by positivity)
      _ = _ := by norm_num
  have hiX : Integrable X μ :=
    Integrable.of_bound hX.aestronglyMeasurable 2 (ae_of_all _ hbound)
  have hiX₂ : Integrable (fun ω => (X ω)^2) μ := by
    apply Integrable.of_bound (by fun_prop) 4
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb := abs_le.mp (hbound ω)
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.2) ((by linarith : 0 ≤ X ω + 2))]
  have hie : Integrable (fun ω => Real.exp (t * X ω)) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp 1)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (abs_le.mp (ha ω)).2
  unfold mgf
  calc
    _ ≤ ∫ ω, (1 + t * X ω + t^2 * (X ω)^2) ∂μ := by
      apply integral_mono hie ((integrable_const 1).add (hiX.const_mul t) |>.add
        (hiX₂.const_mul (t^2)))
      intro ω
      change _ ≤ 1 + t * X ω + t^2 * (X ω)^2
      rw [← mul_pow]
      exact exp_le_quad (ha ω)
    _ = 1 + t^2 * (∫ ω, (X ω)^2 ∂μ) := by
      have hleft : Integrable (fun ω => 1 + t * X ω) μ :=
        (integrable_const 1).add (hiX.const_mul t)
      rw [integral_add hleft (hiX₂.const_mul (t^2)),
        integral_add (f := fun _ : Ω => 1) (integrable_const 1) (hiX.const_mul t)]
      simp [integral_const_mul, hmean]
    _ ≤ 1 + t^2 * v := by gcongr
    _ ≤ _ := by linarith [Real.add_one_le_exp (t^2 * v)]

theorem centered_sum_upper_tail {X : J → Ω → ℝ} (S : Finset J)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hbound : ∀ i ∈ S, ∀ ω, |X i ω| ≤ 2)
    (hmean : ∀ i ∈ S, ∫ ω, X i ω ∂μ = 0)
    (v : J → ℝ) (hvar : ∀ i ∈ S, ∫ ω, (X i ω)^2 ∂μ ≤ v i)
    (t ε : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    μ.real {ω | ε ≤ ∑ i ∈ S, X i ω} ≤
      Real.exp (-t * ε + t^2 * ∑ i ∈ S, v i) := by
  have hi (i : J) (hiS : i ∈ S) : Integrable (fun ω => Real.exp (t * X i ω)) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp 1)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ t * 2 := mul_le_mul_of_nonneg_left (abs_le.mp (hbound i hiS ω)).2 ht
      _ ≤ _ := by linarith
  have his := hind.integrable_exp_mul_sum hX hi
  have hc := measure_ge_le_exp_mul_mgf ε ht his
  simp only [Finset.sum_apply] at hc
  refine hc.trans ?_
  rw [hind.mgf_sum hX, Real.exp_add, mul_sum, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact prod_le_prod₀ (fun _ _ => mgf_nonneg) fun i hiS =>
    centered_mgf (hX i) (hbound i hiS) (hmean i hiS) (hvar i hiS)
      (by rwa [abs_of_nonneg ht])


theorem centered_sum_two_tails {X : J → Ω → ℝ} (S : Finset J)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hbound : ∀ i ∈ S, ∀ ω, |X i ω| ≤ 2)
    (hmean : ∀ i ∈ S, ∫ ω, X i ω ∂μ = 0)
    (v : J → ℝ) (hvar : ∀ i ∈ S, ∫ ω, (X i ω)^2 ∂μ ≤ v i)
    (t ε : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    μ.real {ω | ε ≤ |∑ i ∈ S, X i ω|} ≤
      2 * Real.exp (-t * ε + t^2 * ∑ i ∈ S, v i) := by
  have hmeasNeg (i : J) : Measurable (fun ω => - X i ω) := (hX i).neg
  have hindNeg : iIndepFun (fun i ω => - X i ω) μ :=
    hind.comp (fun _ x => -x) (fun _ => measurable_neg)
  have hbNeg (i : J) (hi : i ∈ S) (ω : Ω) : |- X i ω| ≤ 2 := by
    simpa using hbound i hi ω
  have hmNeg (i : J) (hi : i ∈ S) : ∫ ω, - X i ω ∂μ = 0 := by
    simp [integral_neg, hmean i hi]
  have hvNeg (i : J) (hi : i ∈ S) : ∫ ω, (- X i ω)^2 ∂μ ≤ v i := by
    simpa using hvar i hi
  have hpos := centered_sum_upper_tail S hX hind hbound hmean v hvar t ε ht ht'
  have hneg := centered_sum_upper_tail S hmeasNeg hindNeg hbNeg hmNeg v hvNeg t ε ht ht'
  have hsplit : {ω | ε ≤ |∑ i ∈ S, X i ω|} =
      {ω | ε ≤ ∑ i ∈ S, X i ω} ∪ {ω | ε ≤ ∑ i ∈ S, - X i ω} := by
    ext ω
    simp [abs_eq_max_neg, le_max_iff, sum_neg_distrib]
  rw [hsplit]
  linarith [measureReal_union_le (μ := μ) {ω | ε ≤ ∑ i ∈ S, X i ω}
    {ω | ε ≤ ∑ i ∈ S, - X i ω}]

theorem independent_bad_blocks (S : Finset J) (bad : J → Set Ω) (k : ℕ)
    (hmeas : ∀ i, MeasurableSet (bad i)) (hind : iIndepSet bad μ)
    (q : ℝ≥0∞) (hq : ∀ i ∈ S, μ (bad i) ≤ q) :
    μ {ω | k ≤ (@Finset.filter J (fun i => ω ∈ bad i) (fun _ => Classical.propDecidable _) S).card} ≤ (2 : ℝ≥0∞)^S.card * q^k := by
  classical
  let choices := S.powersetCard k
  have hcov : {ω | k ≤ (@Finset.filter J (fun i => ω ∈ bad i) (fun _ => Classical.propDecidable _) S).card} ⊆
      ⋃ A ∈ choices, ⋂ i ∈ A, bad i := by
    intro ω hω
    obtain ⟨A, hA, hk⟩ := exists_subset_card_eq hω
    refine Set.mem_iUnion₂.mpr ⟨A, mem_powersetCard.mpr ⟨
      hA.trans (filter_subset _ _), hk⟩, Set.mem_iInter₂.mpr ?_⟩
    intro i hi
    exact (mem_filter.mp (hA hi)).2
  have hterm (A : Finset J) (hA : A ∈ choices) : μ (⋂ i ∈ A, bad i) ≤ q^k := by
    rw [(iIndepSet_iff_meas_biInter hmeas).mp hind A]
    obtain ⟨hAS,hk⟩ := mem_powersetCard.mp hA
    calc
      _ ≤ ∏ _i ∈ A, q := prod_le_prod fun i hi => hq i (hAS hi)
      _ = _ := by simp [hk]
  have hc : choices.card ≤ 2^S.card := by
    rw [← card_powerset]
    exact card_le_card fun A hA => mem_powerset.mpr (mem_powersetCard.mp hA).1
  calc
    _ ≤ μ (⋃ A ∈ choices, ⋂ i ∈ A, bad i) := measure_mono hcov
    _ ≤ ∑ A ∈ choices, μ (⋂ i ∈ A, bad i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _A ∈ choices, q^k := sum_le_sum hterm
    _ = (choices.card : ℝ≥0∞) * q^k := by simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast hc

section Moments

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem channel_linear_second_moment (p m : ℝ) (w x : I → ℝ) :
    (∑ i, ∑ j, w i * w j *
      ((if i = j then p - m^2 * (x i)^2 else 0) + m^2 * x i * x j)) =
    (∑ i, (w i)^2 * (p - m^2 * (x i)^2)) + m^2 * (∑ i, w i * x i)^2 := by
  calc
    _ = (∑ i, ∑ j, if i = j then (w i)^2 * (p - m^2 * (x i)^2) else 0) +
        (∑ i, ∑ j, m^2 * ((w i * x i) * (w j * x j))) := by
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> ring
    _ = _ := by
      simp_rw [← mul_sum, sum_ite_eq, mem_univ, ite_true, ← sum_mul]
      ring

theorem decoder_second_moment_bound {p ρ q x : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hq : q ≤ (21/16)^2) (hx : x^2 ≤ (21/16)^2) :
    ((1-p*ρ^2)*q + p*ρ^2*x^2) / (p^3*ρ^6) ≤ 2 / (p^3*ρ^6) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : p * ρ^2 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) * (1 : ℝ)^2 := by gcongr
      _ = 1 := by norm_num
  have hq' := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr h)
  have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ p * ρ^2 by positivity)
  nlinarith

end Moments

end RowProducts
