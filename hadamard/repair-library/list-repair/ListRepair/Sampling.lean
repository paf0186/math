import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

open scoped BigOperators

namespace ListRepair

theorem exp_le_one_add_self_add_sq {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  have h := Real.exp_bound hz (n := 2) (by decide)
  rw [abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, div_one, pow_zero, pow_one, zero_add, sq_abs] at h
  norm_num at h
  nlinarith [h.2, sq_nonneg z]

/-- Simultaneous one-sided estimates for centered functions with magnitude at most one. -/
theorem exists_sample {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1)
    (f : J → Ω → ℝ) (hb : ∀ j ω, |f j ω| ≤ 1)
    (hmean : ∀ j, ∑ ω, μ ω * f j ω = 0)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (m : ℕ)
    (hsize : (Fintype.card J : ℝ) * Real.exp (-(m : ℝ) * δ ^ 2 / 4) < 1) :
    ∃ sample : List Ω, sample.length = m ∧
      ∀ j, (sample.map (f j)).sum < (m : ℝ) * δ := by
  classical
  let rate := δ / 2
  have hl : 0 < rate := by dsimp [rate]; positivity
  have hl' : |rate| ≤ 1 := by rw [abs_of_pos hl]; dsimp [rate]; linarith
  have hstep (j : J) :
      ∑ ω, μ ω * Real.exp (rate * f j ω) ≤ Real.exp (rate ^ 2) := by
    calc
      _ ≤ ∑ ω, μ ω * (1 + rate * f j ω + rate ^ 2) := by
        apply Finset.sum_le_sum
        intro ω _
        apply mul_le_mul_of_nonneg_left _ (hμ ω)
        have hprod : |rate * f j ω| ≤ 1 := by
          rw [abs_mul]
          simpa using mul_le_mul hl' (hb j ω) (abs_nonneg _) zero_le_one
        have hs : f j ω ^ 2 ≤ 1 := by
          rw [← sq_abs]
          simpa using pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2
        have hpoly := exp_le_one_add_self_add_sq hprod
        rw [mul_pow] at hpoly
        exact hpoly.trans (by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg rate)])
      _ = 1 + rate ^ 2 := by
        rw [show (∑ ω, μ ω * (1 + rate * f j ω + rate ^ 2)) =
            (∑ ω, μ ω) + rate * (∑ ω, μ ω * f j ω) +
            (∑ ω, μ ω) * rate ^ 2 by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro ω _
          ring]
        rw [hmass, hmean]
        ring
      _ ≤ _ := by linarith [Real.add_one_le_exp (rate ^ 2)]
  let weight (sample : List Ω) (j : J) := Real.exp (rate * (sample.map (f j)).sum)
  let potential (sample : List Ω) := ∑ j, weight sample j
  have hpot (k : ℕ) : ∃ sample : List Ω, sample.length = k ∧
      potential sample ≤ (Fintype.card J : ℝ) * Real.exp ((k : ℝ) * rate ^ 2) := by
    induction k with
    | zero => exact ⟨[], rfl, by simp [potential, weight, nsmul_eq_mul]⟩
    | succ k ih =>
      obtain ⟨sample, hk, hpot⟩ := ih
      have havg : ∑ ω, μ ω * potential (ω :: sample) ≤
          potential sample * Real.exp (rate ^ 2) := by
        calc
          _ = ∑ j, weight sample j * ∑ ω, μ ω * Real.exp (rate * f j ω) := by
            simp only [potential, Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro ω _
            simp only [weight, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
            ring
          _ ≤ _ := by
            unfold potential
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep j)
              (Real.exp_nonneg _)
      have : ∃ ω, potential (ω :: sample) ≤ potential sample * Real.exp (rate ^ 2) := by
        by_contra! h
        have hlt : ∑ ω, μ ω * (potential sample * Real.exp (rate ^ 2)) <
            ∑ ω, μ ω * potential (ω :: sample) := by
          apply Finset.sum_lt_sum
          · exact fun ω _ => mul_le_mul_of_nonneg_left (h ω).le (hμ ω)
          · have hex : ∃ ω, 0 < μ ω := by
              by_contra! hh
              have hz : ∀ ω, μ ω = 0 := fun ω => le_antisymm (hh ω) (hμ ω)
              simp [hz] at hmass
            obtain ⟨ω, hω⟩ := hex
            exact ⟨ω, Finset.mem_univ _, mul_lt_mul_of_pos_left (h ω) hω⟩
        rw [← Finset.sum_mul, hmass, one_mul] at hlt
        exact (not_lt_of_ge havg) hlt
      obtain ⟨ω, hω⟩ := this
      refine ⟨ω :: sample, by simp [hk], hω.trans ?_⟩
      calc
        _ ≤ ((Fintype.card J : ℝ) * Real.exp ((k : ℝ) * rate ^ 2)) * Real.exp (rate ^ 2) :=
          mul_le_mul_of_nonneg_right hpot (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf
  obtain ⟨sample, hm, hs⟩ := hpot m
  refine ⟨sample, hm, fun j => ?_⟩
  have hj : weight sample j ≤ potential sample :=
    Finset.single_le_sum (f := weight sample) (fun a _ => Real.exp_nonneg _) (Finset.mem_univ j)
  have ht : (Fintype.card J : ℝ) * Real.exp ((m : ℝ) * rate ^ 2) <
      Real.exp (rate * ((m : ℝ) * δ)) := by
    have hx := mul_lt_mul_of_pos_right hsize (Real.exp_pos (rate * ((m : ℝ) * δ)))
    have hexp : -(m : ℝ) * δ ^ 2 / 4 + rate * ((m : ℝ) * δ) = (m : ℝ) * rate ^ 2 := by
      dsimp [rate]
      ring
    rwa [mul_assoc, ← Real.exp_add, hexp, one_mul] at hx
  have hf := Real.exp_lt_exp.mp (hj.trans_lt (hs.trans_lt ht))
  exact (mul_lt_mul_iff_right₀ hl).mp hf

/-- The corresponding two-sided estimate for signed, bounded observations. -/
theorem exists_sample_twoSided {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω = 1)
    (f : J → Ω → ℝ) (hb : ∀ j ω, |f j ω| ≤ 1)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (m : ℕ)
    (hsize : (2 * (Fintype.card J : ℝ)) * Real.exp (-(m : ℝ) * δ ^ 2 / 4) < 1) :
    ∃ sample : List Ω, sample.length = m ∧
      ∀ j, |(sample.map fun ω => f j ω - ∑ η, μ η * f j η).sum| < (m : ℝ) * (2 * δ) := by
  let mean (j : J) := ∑ ω, μ ω * f j ω
  let g (j : J) (ω : Ω) := (f j ω - mean j) / 2
  have hm (j : J) : |mean j| ≤ 1 := by
    calc
      _ ≤ ∑ ω, |μ ω * f j ω| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ ω, μ ω := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (hμ ω)]
        simpa using mul_le_mul_of_nonneg_left (hb j ω) (hμ ω)
      _ = 1 := hmass
  have hg (j : J) (ω : Ω) : |g j ω| ≤ 1 := by
    dsimp [g]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have ht := abs_sub_le (f j ω) 0 (mean j)
    rw [sub_zero, zero_sub, abs_neg] at ht
    linarith [hb j ω, hm j]
  have hz (j : J) : ∑ ω, μ ω * g j ω = 0 := by
    simp only [g, ← mul_div_assoc, mul_sub, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hmass, one_mul]
    change (mean j - mean j) / 2 = 0
    ring
  let both : J ⊕ J → Ω → ℝ := Sum.elim g (fun j ω => -g j ω)
  obtain ⟨sample, hl, hs⟩ :=
    exists_sample μ hμ hmass both (fun j => by cases j <;> simp [both, hg])
      (fun j => by cases j <;> simp [both, hz, Finset.sum_neg_distrib])
      hd hd' m (by simpa [Fintype.card_sum, two_mul] using hsize)
  refine ⟨sample, hl, fun j => ?_⟩
  have h₁ : (sample.map (g j)).sum < (m : ℝ) * δ := hs (Sum.inl j)
  have hneg (s : List Ω) : (s.map fun ω => -g j ω).sum = -(s.map (g j)).sum := by
    induction s with
    | nil => simp
    | cons ω rest ih => simp [ih, add_comm]
  have h₂ : -(sample.map (g j)).sum < (m : ℝ) * δ := by
    simpa only [both, Sum.elim_inr, hneg] using hs (Sum.inr j)
  have hident (s : List Ω) :
      (s.map fun ω => f j ω - mean j).sum = 2 * (s.map (g j)).sum := by
    induction s with
    | nil => simp
    | cons ω rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      dsimp [g]
      ring
  change |(sample.map fun ω => f j ω - mean j).sum| < (m : ℝ) * (2 * δ)
  rw [hident sample, abs_lt]
  constructor <;> linarith

end ListRepair
