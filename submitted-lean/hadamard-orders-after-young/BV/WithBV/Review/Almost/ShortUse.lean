/- Source: claude-young-review, Review/Almost/ShortUse.lean. -/
import WithBV.Review.Almost.MainTerm

/-!
# From the mean square (short) to pointwise control (almost.tex Section 5)

The errors `E(t) = S(t) - M(t)` of the kernel sums are measurable and bounded
on `[X, 2X]`, so `E(t)^2/t` is integrable there; and a nonnegative integrable
function that exceeds `c` on each of the disjoint unit intervals `[n, n+1)`,
`n in S`, has integral at least `c |S|`.
-/

open Finset Real MeasureTheory

namespace Review.Almost

theorem Skern_measurable (φ : ℝ → ℝ) (hφ : Continuous φ) (X d r : ℕ) (a : ℕ → ℝ) :
    Measurable (fun t => Skern bBump φ X d r a t) := by
  unfold Skern
  apply Finset.measurable_sum; intro L _
  apply Finset.measurable_sum; intro q _
  apply Measurable.const_mul
  exact hφ.measurable.comp (measurable_const.mul
    (Real.measurable_log.comp (measurable_const.div measurable_id)))

theorem Skern_abs_le (φ : ℝ → ℝ) (hφ : ∀ s, |φ s| ≤ 1) (X d r : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    |Skern bBump φ X d r a t| ≤
      ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter
        (fun q => q % d = r % d), |a L| * lam q := by
  unfold Skern
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun L _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ => ?_)
  have b0 := bBump_props.2.1 (q / Q X)
  have b1 := bBump_props.2.2.2.2 (q / Q X)
  have l0 := lam_nonneg q
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg l0, abs_of_nonneg b0]
  have h1 := hφ (Q X * log (L * q / t))
  have bk : (bBump : ℝ → ℝ) (q / Q X) * |φ (Q X * log (L * q / t))| ≤ 1 := by
    have := abs_nonneg (φ (Q X * log (L * q / t)))
    nlinarith
  have nn := mul_nonneg (abs_nonneg (a L)) l0
  calc |a L| * lam q * (bBump : ℝ → ℝ) (q / Q X) * |φ (Q X * log (L * q / t))|
      = |a L| * lam q * ((bBump : ℝ → ℝ) (q / Q X) * |φ (Q X * log (L * q / t))|) := by ring
    _ ≤ |a L| * lam q * 1 := mul_le_mul_of_nonneg_left bk nn
    _ = _ := mul_one _

theorem Mkern_eq (φ : ℝ → ℝ) (X d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Mkern φ X d a t = t * Mkern φ X d a 1 := by
  unfold Mkern; ring

theorem err_integrable (φ : ℝ → ℝ) (hφc : Continuous φ) (hφ : ∀ s, |φ s| ≤ 1)
    (X d r : ℕ) (a : ℕ → ℝ) (hX : (0 : ℝ) < X) :
    IntegrableOn (fun t => (Skern bBump φ X d r a t - Mkern φ X d a t) ^ 2 / t)
      (Set.Icc (X : ℝ) (2 * X)) := by
  set BS := ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter
        (fun q => q % d = r % d), |a L| * lam q
  set K := |Mkern φ X d a 1|
  have meas : Measurable (fun t => (Skern bBump φ X d r a t - Mkern φ X d a t) ^ 2 / t) := by
    have h1 := Skern_measurable φ hφc X d r a
    have h2 : Measurable (fun t => Mkern φ X d a t) := by
      have e : (fun t => Mkern φ X d a t) = fun t => t * Mkern φ X d a 1 :=
        funext (Mkern_eq φ X d a)
      rw [e]; exact measurable_id.mul_const _
    exact ((h1.sub h2).pow_const 2).div measurable_id
  refine Measure.integrableOn_of_bounded (M := (BS + 2 * X * K) ^ 2 / X)
    measure_Icc_lt_top.ne meas.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
  obtain ⟨t1, t2⟩ := ht
  have tp : 0 < t := by linarith
  have hS := Skern_abs_le φ hφ X d r a t
  have hM : |Mkern φ X d a t| ≤ 2 * X * K := by
    rw [Mkern_eq, abs_mul, abs_of_pos tp]
    exact mul_le_mul_of_nonneg_right t2 (abs_nonneg _)
  have hE : |Skern bBump φ X d r a t - Mkern φ X d a t| ≤ BS + 2 * X * K :=
    (abs_sub _ _).trans (add_le_add hS hM)
  have sq : (Skern bBump φ X d r a t - Mkern φ X d a t) ^ 2 ≤ (BS + 2 * X * K) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (Skern bBump φ X d r a t - Mkern φ X d a t) ^ 2 / t ≤ (BS + 2 * X * K) ^ 2 / t :=
        div_le_div_of_nonneg_right sq tp.le
    _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) hX t1

/-- A nonnegative integrable `f` with `f >= c` on `[n, n+1)` for every `n in S`
has `c |S| <= int_X^(2X) f`. -/
theorem count_le_integral (X : ℕ) (f : ℝ → ℝ) (hfi : IntegrableOn f (Set.Icc (X : ℝ) (2 * X)))
    (hf0 : ∀ t ∈ Set.Icc (X : ℝ) (2 * X), 0 ≤ f t) (S : Finset ℕ) (hS : ∀ n ∈ S, X ≤ n ∧ n + 1 ≤ 2 * X) (c : ℝ)
    (hc : ∀ n ∈ S, ∀ t ∈ Set.Ico (n : ℝ) (n + 1), c ≤ f t) :
    c * S.card ≤ ∫ t in Set.Icc (X : ℝ) (2 * X), f t := by
  have sub : ∀ n ∈ S, Set.Ico (n : ℝ) (n + 1) ⊆ Set.Icc (X : ℝ) (2 * X) := by
    intro n hn t ht
    obtain ⟨h1, h2⟩ := hS n hn
    have a : (X : ℝ) ≤ n := by exact_mod_cast h1
    have b : (n : ℝ) + 1 ≤ 2 * X := by exact_mod_cast h2
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have each : ∀ n ∈ S, c ≤ ∫ t in Set.Ico (n : ℝ) (n + 1), f t := by
    intro n hn
    have := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ico
      (measure_Ico_lt_top (a := (n : ℝ)) (b := n + 1)).ne (hc n hn) (hfi.mono_set (sub n hn))
    rwa [Real.volume_real_Ico_of_le (by linarith), show (n : ℝ) + 1 - n = 1 by ring,
      mul_one] at this
  have disj : Set.Pairwise (↑S) (Function.onFun Disjoint fun n : ℕ => Set.Ico (n : ℝ) (n + 1)) := by
    intro n _ m _ hnm
    simp only [Function.onFun]
    rw [Set.Ico_disjoint_Ico]
    rcases Nat.lt_or_gt_of_ne hnm with h | h
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [min_le_iff]; left; exact this.trans (le_max_right _ _)
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      rw [min_le_iff]; right; exact this.trans (le_max_left _ _)
  have U := integral_biUnion_finset (μ := volume) (f := f) S
    (fun n _ => measurableSet_Ico) disj (fun n hn => hfi.mono_set (sub n hn))
  calc c * S.card = ∑ _n ∈ S, c := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ S, ∫ t in Set.Ico (n : ℝ) (n + 1), f t := sum_le_sum each
    _ = ∫ t in ⋃ n ∈ S, Set.Ico (n : ℝ) (n + 1), f t := U.symm
    _ ≤ _ := by
      apply setIntegral_mono_set hfi
      · exact ae_restrict_of_forall_mem measurableSet_Icc hf0
      · exact HasSubset.Subset.eventuallyLE (Set.iUnion₂_subset fun n hn => sub n hn)

end Review.Almost
