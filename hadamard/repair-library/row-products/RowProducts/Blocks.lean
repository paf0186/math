import RowProducts.Channel
import Mathlib.Probability.Moments.Variance

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

namespace RowProducts

noncomputable section

def blockSize (c : Channel) : ℕ := ⌈80 / (c.p ^ 3 * c.ρ ^ 6)⌉₊

theorem blockSize_pos (c : Channel) : 0 < blockSize c := by
  have hp := c.p_pos
  have hr := c.rho_pos
  exact Nat.ceil_pos.mpr (by positivity)

variable {Ω J : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem finite_memLp (X : Ω → ℝ) : MemLp X 2 μ :=
  (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (eLpNorm_lt_top_of_finite (measurable_of_finite X).aestronglyMeasurable)

private theorem ofReal_one_div_nat (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (1 / (n : ℝ)) = 1 / (n : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hn)]
  simp

theorem bad_block_probability {m : ℕ} {u : ℝ} (hu : 0 < u) (hm : 80 / u ≤ (m : ℝ))
    {X : Fin m → Ω → ℝ} (hi : iIndepFun X μ)
    (hmean : ∀ j, (11 : ℝ) / 16 ≤ ∫ ω, X j ω ∂μ)
    (hsecond : ∀ j, (∫ ω, X j ω ^ 2 ∂μ) ≤ 2 / u) :
    μ {ω | (∑ j, X j ω) ≤ 0} ≤ 1 / 16 := by
  let Y (ω : Ω) := ∑ j, X j ω
  let d : ℝ := (m : ℝ) * (11 / 16)
  have hm' : (0 : ℝ) < m := (show (0 : ℝ) < 80 / u by positivity).trans_le hm
  have hd : 0 < d := by dsimp [d]; positivity
  have hYmean : d ≤ ∫ ω, Y ω ∂μ := by
    dsimp [Y, d]
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => hmean j)
  have hYvar : variance Y μ ≤ (m : ℝ) * (2 / u) := by
    change variance (fun ω => (∑ j, X j ω)) μ ≤ _
    simp only [← Finset.sum_apply]
    rw [IndepFun.variance_sum (fun j _ => finite_memLp _) (fun i _ j _ hij => hi.indepFun hij)]
    simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ =>
      (variance_le_expectation_sq (measurable_of_finite (X j)).aestronglyMeasurable).trans
        (hsecond j))
  have hsub : {ω | Y ω ≤ 0} ⊆ {ω | d ≤ |Y ω - μ[Y]|} := by
    intro ω hω
    have hy : Y ω ≤ 0 := hω
    change d ≤ |Y ω - (∫ v, Y v ∂μ)|
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hvar_le : variance Y μ / d^2 ≤ 1 / 16 := by
    apply (div_le_iff₀ (by positivity)).2
    refine hYvar.trans ?_
    have hmu : 80 ≤ (m : ℝ) * u := (div_le_iff₀ hu).1 hm
    have hbase : (2 : ℝ) / u ≤ (121 / 4096) * m := by
      apply (div_le_iff₀ hu).2
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbase hm'.le
    dsimp [d]
    nlinarith
  calc
    _ ≤ _ := measure_mono hsub
    _ ≤ _ := meas_ge_le_variance_div_sq (finite_memLp Y) hd
    _ ≤ ENNReal.ofReal (1 / 16) := ENNReal.ofReal_le_ofReal hvar_le
    _ = _ := ofReal_one_div_nat (show ℕ from 16) (by decide)

/-- Block sums are formed from consecutive disjoint groups of scores.
The event counts a tie as a possible error. -/
theorem bad_majority_probability {B m : ℕ} {u : ℝ} (hu : 0 < u)
    (hm : 80 / u ≤ (m : ℝ))
    {Y : J → Ω → ℝ} (hi : iIndepFun Y μ)
    (f : Fin B → Fin m → J)
    (hf : Function.Injective (fun q : Fin B × Fin m => f q.1 q.2))
    (hmean : ∀ b j, (11 : ℝ) / 16 ≤ ∫ ω, Y (f b j) ω ∂μ)
    (hsecond : ∀ b j, (∫ ω, Y (f b j) ω ^ 2 ∂μ) ≤ 2 / u) :
    μ {ω | B ≤ 2 * (univ.filter fun b : Fin B => (∑ j, Y (f b j) ω) ≤ 0).card}
      ≤ (1 / 2 : ℝ≥0∞)^B := by
  classical
  let X (b : Fin B) (ω : Ω) := ∑ j, Y (f b j) ω
  let bad (b : Fin B) : Set Ω := {ω | X b ω ≤ 0}
  have hf' : Function.Injective (fun q : Sigma (fun _ : Fin B => Fin m) => f q.1 q.2) :=
    hf.comp (Equiv.sigmaEquivProd (Fin B) (Fin m)).injective
  have hg := independent_groups (fun j => measurable_of_finite (Y j)) hi f hf'
  have hi' : iIndepFun X μ :=
    hg.comp (fun _ (x : Fin m → ℝ) => ∑ j, x j)
      (fun _ => Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
  have hb : ∀ b, MeasurableSet (bad b) := fun b => (bad b).toFinite.measurableSet
  have hind : iIndepSet bad μ := by
    apply (iIndepSet_iff_meas_biInter hb).2
    intro T
    exact hi'.meas_biInter (s := bad) (fun _ _ =>
      ⟨Set.Iic (0 : ℝ), measurableSet_Iic, rfl⟩)
  have hprob (b : Fin B) : μ (bad b) ≤ 1 / 16 := by
    apply bad_block_probability hu hm (hi.precomp (g := f b) ?_) (hmean b) (hsecond b)
    intro j k h
    have he : ((b, j) : Fin B × Fin m) = (b, k) := hf h
    exact congrArg Prod.snd he
  let k := (B + 1) / 2
  have hsubset : {ω | B ≤ 2 * (univ.filter fun b : Fin B => X b ω ≤ 0).card} ⊆
      {ω | k ≤ (@Finset.filter (Fin B) (fun b => ω ∈ bad b)
        (fun _ => Classical.propDecidable _) univ).card} := by
    intro ω hω
    have hcard : (univ.filter fun b : Fin B => X b ω ≤ 0).card =
        (@Finset.filter (Fin B) (fun b => ω ∈ bad b)
          (fun _ => Classical.propDecidable _) univ).card := by
      congr 1
    change B ≤ 2 * (univ.filter fun b : Fin B => X b ω ≤ 0).card at hω
    change k ≤ _
    rw [← hcard]
    dsimp [k]
    omega
  have h16 : ENNReal.ofReal (1 / 16) = (1 / 16 : ℝ≥0∞) := by
    simpa only [Nat.cast_ofNat] using ofReal_one_div_nat 16 (by decide)
  have h4 : ENNReal.ofReal (1 / 4) = (1 / 4 : ℝ≥0∞) := by
    simpa only [Nat.cast_ofNat] using ofReal_one_div_nat 4 (by decide)
  have h2 : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
    simpa only [Nat.cast_ofNat] using ofReal_one_div_nat 2 (by decide)
  have hpow : (2 : ℝ≥0∞)^B * (1 / 16 : ℝ≥0∞)^k ≤ (1 / 2 : ℝ≥0∞)^B := by
    have hk : B ≤ 2 * k := by dsimp [k]; omega
    calc
      _ = 2^B * (1 / 4 : ℝ≥0∞)^(2 * k) := by
        rw [pow_mul]
        have h : (1 / 16 : ℝ≥0∞) = (1 / 4)^2 := by
          rw [← h16, ← h4, ← ENNReal.ofReal_pow (by norm_num)]
          norm_num
        rw [h]
      _ ≤ 2^B * (1 / 4 : ℝ≥0∞)^B := by
        have hle : (1 / 4 : ℝ≥0∞) ≤ 1 := by rw [← h4]; exact ENNReal.ofReal_le_one.mpr (by norm_num)
        simpa only [mul_comm] using mul_le_mul_left (pow_le_pow_right_of_le_one hle hk) ((2 : ℝ≥0∞)^B)
      _ = _ := by
        rw [← mul_pow]
        have h : (2 : ℝ≥0∞) * (1 / 4) = 1 / 2 := by
          rw [← h4, ← h2, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
        rw [h]
  have hbound := independent_bad_blocks (μ := μ) (univ : Finset (Fin B)) bad k hb hind
    (1 / 16) (fun b _ => hprob b)
  rw [card_univ, Fintype.card_fin] at hbound
  exact (measure_mono hsubset).trans (hbound.trans hpow)

/-- The vote uses the sign of the lower median, assigning -1 for zero or empty input. -/
def blockVote {B : ℕ} (v : Fin B → ℝ) : ℝ :=
  if B < 2 * (univ.filter fun b => 0 < v b).card then 1 else -1

/-- The rank inequalities characterize the lower median of a nonempty tuple. -/
theorem blockVote_of_lower_median {B : ℕ} (v : Fin B → ℝ) (median : ℝ)
    (hlo : (univ.filter fun b => v b < median).card < (B + 1) / 2)
    (hhi : (B + 1) / 2 ≤ (univ.filter fun b => v b ≤ median).card) :
    blockVote v = if 0 < median then 1 else -1 := by
  have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin B))) (fun b => 0 < v b)
  simp only [card_univ, Fintype.card_fin, not_lt] at hc
  by_cases hm : 0 < median
  · have hsub : (univ.filter fun b => v b ≤ 0) ⊆ (univ.filter fun b => v b < median) := by
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hb).2).trans_lt hm⟩
    have hcard := card_le_card hsub
    have hpos : B < 2 * (univ.filter fun b => 0 < v b).card := by omega
    simp [blockVote, hpos, hm]
  · have hsub : (univ.filter fun b => v b ≤ median) ⊆ (univ.filter fun b => v b ≤ 0) := by
      intro b hb
      exact mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp hb).2).trans (le_of_not_gt hm)⟩
    have hcard := card_le_card hsub
    have hpos : ¬ B < 2 * (univ.filter fun b => 0 < v b).card := by omega
    simp [blockVote, hpos, hm]

theorem vote_failure_implies_bad_majority {B : ℕ} (v : Fin B → ℝ)
    {x : ℝ} (hx : x = 1 ∨ x = -1) (h : blockVote v ≠ x) :
    B ≤ 2 * (univ.filter fun b => x * v b ≤ 0).card := by
  rcases hx with rfl | rfl
  · simp only [blockVote, ne_eq] at h
    split_ifs at h with hp
    · simp at h
    · have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin B))) (fun b => 0 < v b)
      simp only [card_univ, Fintype.card_fin, not_lt] at hc
      simp only [one_mul]
      omega
  · simp only [blockVote, ne_eq] at h
    split_ifs at h with hp
    · have hsub : (univ.filter fun b => 0 < v b) ⊆
          (univ.filter fun b => -1 * v b ≤ 0) := by
        intro b hb
        have hv := (mem_filter.mp hb).2
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      have hc := card_le_card hsub
      omega
    · simp at h

end

end RowProducts
