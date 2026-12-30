import ListRepair.Fresh
import ListRepair.Walsh
import Mathlib.Analysis.Real.Sqrt

/-! A second moment bound on uniform success for the Walsh graph trades of
2612.04791, Theorem 11.5. -/

open Finset Matrix Identification
open scoped BigOperators

namespace ListRepair.Fresh

noncomputable section
open Classical

def noiseFactor (p ρ : ℝ) : ℝ := 1 + 4 * p * ρ ^ 2 / (1 - ρ ^ 2)

private theorem sq_div_self (x : ℝ) : x ^ 2 / x = x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [pow_two, mul_div_cancel_right₀ _ hx]

private theorem cell_support {p ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    {x y : ℚ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (s : Symbol) :
    cellMass p ρ x s = 0 ↔ cellMass p ρ y s = 0 := by
  have hu : 1 + ρ ≠ 0 := by linarith
  have hv : 1 - ρ ≠ 0 := by linarith
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases s <;>
    norm_num [cellMass, mul_neg, ← sub_eq_add_neg, hu, hv]

private theorem flipped_moment (p : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) :
    1 - p + (p * (1 - ρ) / 2) ^ 2 / (p * (1 + ρ) / 2) +
      (p * (1 + ρ) / 2) ^ 2 / (p * (1 - ρ) / 2) = noiseFactor p ρ := by
  by_cases hzero : p = 0
  · simp [hzero, noiseFactor]
  have hu : 1 + ρ ≠ 0 := by linarith
  have hv : 1 - ρ ≠ 0 := by linarith
  have hd : 1 - ρ ^ 2 ≠ 0 := by
    rw [show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]
    exact mul_ne_zero hu hv
  unfold noiseFactor
  field_simp [hzero, hu, hv, hd]
  ring

private theorem cell_second_moment (p : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    {x y : ℚ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    ∑ s, cellMass p ρ y s ^ 2 / cellMass p ρ x s =
      if x ≠ y then noiseFactor p ρ else 1 := by
  by_cases he : x = y
  · subst y
    simp [sq_div_self, cellMass_sum]
  rw [ite_eq_left he, sum_symbol]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (he rfl).elim
  · simpa [cellMass, sq_div_self, mul_neg, ← sub_eq_add_neg] using flipped_moment p hρ hρ'
  · simp only [cellMass, Rat.cast_neg, Rat.cast_one, mul_one, mul_neg, sub_neg_eq_add,
      ← sub_eq_add_neg, sq_div_self]
    rw [add_right_comm]
    exact flipped_moment p hρ hρ'
  · exact (he rfl).elim

variable {I : Type*} [Fintype I]

theorem sample_support {p ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    {X H : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (hH : ButsonTowers.IsSignMatrix H) (z : Sample I) :
    sampleMass p ρ X z = 0 ↔ sampleMass p ρ H z = 0 := by
  simp only [sampleMass, prod_eq_zero_iff, mem_univ, true_and]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (cell_support hρ hρ' (hX c.1 c.2) (hH c.1 c.2) _).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (cell_support hρ hρ' (hX c.1 c.2) (hH c.1 c.2) _).mpr hc⟩

/-- The second moment under the centre law, with summands zero on null outcomes. -/
theorem sample_second_moment [DecidableEq I] (p : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1)
    {X H : Matrix I I ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (hH : ButsonTowers.IsSignMatrix H) :
    ∑ z, sampleMass p ρ H z ^ 2 / sampleMass p ρ X z =
      noiseFactor p ρ ^ (changedCells X H).card := by
  calc
    _ = ∏ c : I × I, ∑ s, cellMass p ρ (H c.1 c.2) s ^ 2 /
        cellMass p ρ (X c.1 c.2) s := by
      rw [Fintype.prod_sum]
      simp only [sampleMass, prod_pow, prod_div_distrib]
    _ = ∏ c : I × I, if c ∈ changedCells X H then noiseFactor p ρ else 1 := by
      apply prod_congr rfl
      intro c _
      simpa using cell_second_moment p hρ hρ' (hX c.1 c.2) (hH c.1 c.2)
    _ = _ := by rw [prod_ite_mem_eq, prod_const]

def averageSuccess {A Ω : Type*} [Fintype Ω] (L : Finset A)
    (ν : A → Ω → ℝ) (D : A → Set Ω) : ℝ :=
  (∑ i ∈ L, eventMass (ν i) (D i)) / (L.card : ℝ)

/-- Cauchy-Schwarz on alternatives and observations, using disjoint decisions. -/
private theorem average_success_le {A Ω : Type*} [Fintype Ω] {L : Finset A}
    (hL : L.Nonempty) {μ : Ω → ℝ} (hμ : ∀ z, 0 ≤ μ z) (hmass : ∑ z, μ z = 1)
    {ν : A → Ω → ℝ} (hν : ∀ i ∈ L, ∀ z, 0 ≤ ν i z)
    (hsupport : ∀ i ∈ L, ∀ z, μ z = 0 → ν i z = 0)
    {m : ℝ} (hm : 0 ≤ m) (hmoment : ∀ i ∈ L, ∑ z, ν i z ^ 2 / μ z = m)
    {D : A → Set Ω} (hD : (↑L : Set A).Pairwise fun i j => Disjoint (D i) (D j)) :
    averageSuccess L ν D ≤ Real.sqrt (m / (L.card : ℝ)) := by
  let f (x : A × Ω) := ν x.1 x.2 ^ 2 / μ x.2
  let g (x : A × Ω) := if x.2 ∈ D x.1 then μ x.2 else 0
  have hf (x) : 0 ≤ f x := div_nonneg (sq_nonneg _) (hμ _)
  have hg (x) : 0 ≤ g x := by unfold g; split <;> first | exact hμ _ | exact le_rfl
  have hfirst : ∑ x ∈ L ×ˢ (univ : Finset Ω), f x = (L.card : ℝ) * m := by
    rw [sum_product]
    calc
      _ = ∑ _i ∈ L, m := sum_congr rfl fun i hi => hmoment i hi
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsecond : ∑ x ∈ L ×ˢ (univ : Finset Ω), g x ≤ 1 := by
    rw [sum_product, sum_comm, ← hmass]
    apply sum_le_sum
    intro z _
    by_cases hz : ∃ i ∈ L, z ∈ D i
    · obtain ⟨i, hi, hzi⟩ := hz
      rw [sum_eq_single_of_mem i hi]
      · simp [g, hzi]
      · intro j hj hji
        have hnot : z ∉ D j := fun hzj => Set.disjoint_left.mp (hD hj hi hji) hzj hzi
        simp [g, hnot]
    · push Not at hz
      exact (sum_eq_zero fun i hi => by simp [g, hz i hi]).le.trans (hμ z)
  have hsum : ∑ i ∈ L, eventMass (ν i) (D i) =
      ∑ x ∈ L ×ˢ (univ : Finset Ω), Real.sqrt (f x) * Real.sqrt (g x) := by
    rw [sum_product]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro z _
    by_cases hz : z ∈ D i
    · simp only [f, g, ite_eq_left hz]
      rw [← Real.sqrt_mul (hf (i,z))]
      by_cases hmz : μ z = 0
      · simp [hmz, hsupport i hi z hmz]
      · rw [div_mul_cancel₀ _ hmz, Real.sqrt_sq_eq_abs, abs_of_nonneg (hν i hi z)]
    · simp [f, g, hz]
  have hN : (0 : ℝ) < L.card := by exact_mod_cast card_pos.mpr hL
  unfold averageSuccess
  rw [hsum]
  calc
    _ ≤ (Real.sqrt ((L.card : ℝ) * m) * Real.sqrt 1) / (L.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      refine (Real.sum_sqrt_mul_sqrt_le _ hf hg).trans ?_
      rw [hfirst]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsecond) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_one, mul_one, Real.sqrt_mul hN.le, Real.sqrt_div hm]
      field_simp [hN.ne', (Real.sqrt_pos.2 hN).ne']
      linear_combination Real.sqrt m * (Real.sq_sqrt hN.le)

def walshSuccessBound (k : ℕ) (p ρ : ℝ) : ℝ :=
  Real.sqrt (noiseFactor p ρ ^ (2 ^ k : ℕ) / (2 : ℝ) ^ (k / 2 * (k - k / 2)))

set_option maxHeartbeats 400000 in
theorem walsh_average_success_le (k : ℕ) :
    let a := k / 2
    let b := k - a
    ∃ L : Finset (Matrix (Labels a b) (Labels a b) ℚ),
      L.card = 2 ^ (a * b) ∧
      (∀ H ∈ L, ButsonTowers.IsHadamard H ∧
        ListRepair.size (fun i j => H i j ≠ walsh a b i j) = (2 : ℚ) ^ k) ∧
      ∀ {p ρ : ℝ}, 0 ≤ p → p ≤ 1 → 0 ≤ ρ → ρ < 1 →
      ∀ (D : Matrix (Labels a b) (Labels a b) ℚ → Set (Sample (Labels a b))),
        (↑L : Set _).Pairwise (fun H Y => Disjoint (D H) (D Y)) →
        averageSuccess L (sampleMass p ρ) D ≤ walshSuccessBound k p ρ := by
  intro a b
  obtain ⟨_, hX, L, hcard, hL⟩ := (show
    Fintype.card (Labels a b) = 2 ^ k ∧ ButsonTowers.IsHadamard (walsh a b) ∧
    ∃ L : Finset (Matrix (Labels a b) (Labels a b) ℚ), L.card = 2 ^ (a * b) ∧
      ∀ H ∈ L, ButsonTowers.IsHadamard H ∧
        ListRepair.size (fun i j => H i j ≠ walsh a b i j) = (2 : ℚ) ^ k
    from walsh_list_lower k)
  refine ⟨L, hcard, hL, ?_⟩
  intro p ρ hp hp' hρ hρ' D hD
  have hnonempty : L.Nonempty := card_pos.mp (by rw [hcard]; positivity)
  have hmoment (H) (hHL : H ∈ L) :
      ∑ z, sampleMass p ρ H z ^ 2 / sampleMass p ρ (walsh a b) z =
        noiseFactor p ρ ^ (2 ^ k : ℕ) := by
    have hd := (hL H hHL).2
    have hd' : (changedCells (walsh a b) H).card = 2 ^ k := by
      have he := cast_card_changedCells (walsh a b) H
      have hswap : (fun i j => walsh a b i j ≠ H i j) = (fun i j => H i j ≠ walsh a b i j) :=
        funext fun i => funext fun j => propext ne_comm
      rw [hswap, hd] at he
      exact_mod_cast he
    rw [sample_second_moment p hρ hρ' hX.2.1 (hL H hHL).1.2.1, hd']
  have hden : 0 < 1 - ρ ^ 2 := by
    rw [show 1 - ρ ^ 2 = (1 + ρ) * (1 - ρ) by ring]
    exact mul_pos (by linarith) (by linarith)
  have hm : 0 ≤ noiseFactor p ρ ^ (2 ^ k : ℕ) := by unfold noiseFactor; positivity
  have h := average_success_le hnonempty
    (sampleMass_nonneg hp hp' hρ hρ'.le hX.2.1) (sampleMass_sum p ρ _)
    (fun H hHL => sampleMass_nonneg hp hp' hρ hρ'.le (hL H hHL).1.2.1)
    (fun H hHL z => (sample_support hρ hρ' hX.2.1 (hL H hHL).1.2.1 z).mp)
    hm hmoment hD
  simpa [walshSuccessBound, hcard, a, b] using h

end

end ListRepair.Fresh
