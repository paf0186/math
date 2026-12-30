import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite expectations for independent erasures. -/

open Finset Classical

namespace ListRepair.CleanErasure

noncomputable section

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def indicator (P : Prop) : ℝ := if P then 1 else 0

/-- Every cell is independently erased with probability q. -/
def weight (q : ℝ) (E : Finset I) : ℝ := q ^ E.card * (1 - q) ^ Eᶜ.card

def expect (q : ℝ) (f : Finset I → ℝ) : ℝ := ∑ E, weight q E * f E

theorem expect_contains (q : ℝ) (S : Finset I) :
    expect q (fun E => indicator (S ⊆ E)) = q ^ S.card := by
  let g (i : I) : ℝ := if i ∈ S then 0 else 1 - q
  have hfactor (i : I) : q + g i = if i ∈ S then q else 1 := by
    by_cases hi : i ∈ S <;> simp [g, hi]
  have hprod : (∏ i, (q + g i)) = q ^ S.card := by
    simp_rw [hfactor]
    rw [prod_ite_mem_eq, prod_const]
  rw [← hprod, Fintype.prod_add]
  apply sum_congr rfl
  intro E _
  by_cases h : S ⊆ E
  · have hg : (∏ i ∈ Eᶜ, g i) = (1 - q) ^ Eᶜ.card := by
      rw [← prod_const]
      apply prod_congr rfl
      intro i hi
      exact ite_eq_right fun hs => mem_compl.mp hi (h hs)
    simp [weight, indicator, h, hg]
  · obtain ⟨i, hi, he⟩ := not_subset.mp h
    have hg : (∏ i ∈ Eᶜ, g i) = 0 :=
      prod_eq_zero (mem_compl.mpr he) (by simp [g, hi])
    simp [indicator, h, hg]

@[simp] theorem expect_one (q : ℝ) : expect q (fun _ : Finset I => 1) = 1 := by
  simpa [indicator] using expect_contains q (∅ : Finset I)

theorem expect_const (q c : ℝ) : expect q (fun _ : Finset I => c) = c := by
  unfold expect
  rw [← sum_mul]
  have he : (∑ E : Finset I, weight q E) = 1 := by
    simpa [expect] using (expect_one (I := I) q)
  simp [he]

theorem expect_sub (q : ℝ) (f g : Finset I → ℝ) :
    expect q (fun E => f E - g E) = expect q f - expect q g := by
  simp only [expect, mul_sub, sum_sub_distrib]

theorem expect_const_mul (q c : ℝ) (f : Finset I → ℝ) :
    expect q (fun E => c * f E) = c * expect q f := by
  simp_rw [expect, mul_sum, mul_left_comm]

theorem expect_sum (q : ℝ) (f : Finset I → A → ℝ) :
    expect q (fun E => ∑ i, f E i) = ∑ i, expect q (fun E => f E i) := by
  simp only [expect, mul_sum]
  rw [sum_comm]

theorem expect_mono {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {f g : Finset I → ℝ} (h : ∀ E, f E ≤ g E) : expect q f ≤ expect q g :=
  sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (h E)
    (mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq') _))

/-- The count of supports entirely contained in the erased set. -/
def count (S : A → Finset I) (E : Finset I) : ℝ := ∑ i, indicator (S i ⊆ E)

def missProb (q : ℝ) (S : A → Finset I) : ℝ :=
  expect q fun E => indicator (∃ i, S i ⊆ E)

theorem expect_count (q : ℝ) (S : A → Finset I) :
    expect q (count S) = ∑ i, q ^ (S i).card := by
  unfold count
  rw [expect_sum]
  simp [expect_contains]

theorem expect_count_sq (q : ℝ) (S : A → Finset I) :
    expect q (fun E => count S E ^ 2) = ∑ i, ∑ j, q ^ (S i ∪ S j).card := by
  have hsum (E : Finset I) : count S E ^ 2 =
      ∑ i, ∑ j, indicator (S i ∪ S j ⊆ E) := by
    rw [count, pow_two, sum_mul]
    simp_rw [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : S i ⊆ E <;> by_cases hj : S j ⊆ E <;>
      simp [indicator, union_subset_iff, hi, hj]
  simp_rw [hsum, expect_sum, expect_contains]

theorem missProb_nonneg {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : A → Finset I) :
    0 ≤ missProb q S := by
  rw [← expect_const (I := I) q 0]
  apply expect_mono hq hq'
  intro E
  by_cases h : ∃ i, S i ⊆ E <;> simp [indicator, h]

theorem missProb_le_one {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : A → Finset I) :
    missProb q S ≤ 1 := by
  rw [← expect_one (I := I) q]
  apply expect_mono hq hq'
  intro E
  by_cases h : ∃ i, S i ⊆ E <;> simp [indicator, h]

theorem missProb_le_mean {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : A → Finset I) :
    missProb q S ≤ expect q (count S) := by
  apply expect_mono hq hq'
  intro E
  by_cases h : ∃ i, S i ⊆ E
  · obtain ⟨i, hi⟩ := h
    simp only [indicator, ite_eq_left (show ∃ j, S j ⊆ E from ⟨i, hi⟩), count]
    have hle := single_le_sum
      (f := fun j => indicator (S j ⊆ E))
      (fun j (_ : j ∈ univ) => by unfold indicator; split <;> norm_num) (mem_univ i)
    simpa [indicator, hi] using hle
  · simp [indicator, count, fun i => show ¬ S i ⊆ E from fun hi => h ⟨i, hi⟩]

/-- At a sample with no missed support the squared deviation is the squared mean. -/
theorem one_sub_missProb_le {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (S : A → Finset I)
    (hμ : 0 < expect q (count S)) :
    1 - missProb q S ≤ expect q (fun E => count S E ^ 2) / (expect q (count S)) ^ 2 - 1 := by
  let μ := expect q (count S)
  have hμ₂ : 0 < μ ^ 2 := pow_pos hμ _
  have hpt (E : Finset I) :
      μ ^ 2 * (1 - indicator (∃ i, S i ⊆ E)) ≤ (count S E - μ) ^ 2 := by
    by_cases h : ∃ i, S i ⊆ E
    · simpa [indicator, h] using sq_nonneg (count S E - μ)
    · simp [indicator, count, fun i => show ¬ S i ⊆ E from fun hi => h ⟨i, hi⟩]
  have h := expect_mono hq hq' hpt
  have he (E : Finset I) : (count S E - μ) ^ 2 =
      count S E ^ 2 - (2 * μ) * count S E - (-μ ^ 2) := by ring
  rw [expect_const_mul, expect_sub, expect_one] at h
  simp_rw [he] at h
  rw [expect_sub, expect_sub, expect_const_mul, expect_const] at h
  change μ ^ 2 * (1 - missProb q S) ≤
    expect q (fun E => count S E ^ 2) - 2 * μ * μ - -μ ^ 2 at h
  rw [le_sub_iff_add_le, le_div_iff₀ hμ₂]
  nlinarith only [h]

end

end ListRepair.CleanErasure
