import ListRepair.Fresh
import ListRepair.Sampling
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Identification by minimizing observed disagreements, with ties counted as
failures. The comparison uses the exponential moment of the score difference.
See Kline 2612.04862, Section 1, Noise remark, and Section 6. -/

open Finset Matrix
open scoped BigOperators

namespace ListRepair.Fresh

noncomputable section
open Classical

private def score (h y : ℚ) (s : Symbol) : ℝ :=
  (if mismatches h s then 1 else 0) - (if mismatches y s then 1 else 0)

private theorem signed_moment_le {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) :
    1 - p + p * (1 + ρ) / 2 * Real.exp (ρ / 2 * -1) +
        p * (1 - ρ) / 2 * Real.exp (ρ / 2) ≤ Real.exp (-p * ρ ^ 2 / 4) := by
  have hneg : |ρ / 2 * -1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hpos : |ρ / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hplus : 0 ≤ p * (1 + ρ) / 2 := by positivity
  have hminus : 0 ≤ p * (1 - ρ) / 2 :=
    div_nonneg (mul_nonneg hp (sub_nonneg.mpr hρ')) (by norm_num)
  calc
    _ ≤ 1 - p + p * (1 + ρ) / 2 * (1 + ρ / 2 * -1 + (ρ / 2 * -1) ^ 2) +
        p * (1 - ρ) / 2 * (1 + ρ / 2 + (ρ / 2) ^ 2) :=
      add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
        (exp_le_one_add_self_add_sq hneg) hplus) _)
        (mul_le_mul_of_nonneg_left (exp_le_one_add_self_add_sq hpos) hminus)
    _ = 1 + (-p * ρ ^ 2 / 4) := by ring
    _ ≤ _ := by linarith [Real.add_one_le_exp (-p * ρ ^ 2 / 4)]

private theorem cell_moment_le {p ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {h y : ℚ} (hh : h = 1 ∨ h = -1) (hy : y = 1 ∨ y = -1) :
    ∑ s, cellMass p ρ h s * Real.exp (ρ / 2 * score h y s) ≤
      if h ≠ y then Real.exp (-p * ρ ^ 2 / 4) else 1 := by
  by_cases he : h = y
  · subst y
    simp [score, cellMass_sum]
  rw [ite_eq_left he, sum_symbol]
  have hpn : (1 : ℚ) ≠ -1 := by norm_num
  have hnp := hpn.symm
  rcases hh with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (he rfl).elim
  · simpa [cellMass, score, mismatches, Symbol.value, hpn, hnp] using signed_moment_le hp hρ hρ'
  · have h := signed_moment_le hp hρ hρ'
    simp [cellMass, score, mismatches, Symbol.value, hpn, hnp, ← sub_eq_add_neg] at h ⊢
    linarith only [h]
  · exact (he rfl).elim

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pair_tie_or_beat_le {p ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {H Y : Matrix I I ℚ}
    (hH : ButsonTowers.IsSignMatrix H) (hY : ButsonTowers.IsSignMatrix Y) :
    eventMass (sampleMass p ρ H) {z | disagreements Y z ≤ disagreements H z} ≤
      Real.exp (-((changedCells H Y).card : ℝ) * p * ρ ^ 2 / 4) := by
  let f (c : I × I) (s : Symbol) : ℝ :=
    cellMass p ρ (H c.1 c.2) s * Real.exp (ρ / 2 * score (H c.1 c.2) (Y c.1 c.2) s)
  calc
    _ ≤ ∑ z : Sample I, sampleMass p ρ H z *
        Real.exp (ρ / 2 * ∑ c : I × I, score (H c.1 c.2) (Y c.1 c.2) (z c)) := by
      apply sum_le_sum
      intro z _
      have hm := sampleMass_nonneg hp hp' hρ hρ' hH z
      by_cases hz : disagreements Y z ≤ disagreements H z
      · have hs : 0 ≤ ∑ c : I × I, score (H c.1 c.2) (Y c.1 c.2) (z c) := by
          have hz' : (disagreements Y z : ℝ) ≤ disagreements H z := by exact_mod_cast hz
          rw [cast_disagreements, cast_disagreements] at hz'
          simp only [score, sum_sub_distrib]
          exact sub_nonneg.mpr hz'
        have he : 1 ≤ Real.exp (ρ / 2 *
            ∑ c : I × I, score (H c.1 c.2) (Y c.1 c.2) (z c)) := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (mul_nonneg (div_nonneg hρ (by norm_num)) hs)
        simpa only [Set.mem_ofPred_eq, ite_eq_left hz, mul_one] using mul_le_mul_of_nonneg_left he hm
      · simpa only [Set.mem_ofPred_eq, ite_eq_right hz] using mul_nonneg hm (Real.exp_nonneg _)
    _ = ∏ c : I × I, ∑ s, f c s := by
      rw [Fintype.prod_sum]
      simp only [sampleMass, f, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    _ ≤ ∏ c : I × I, if c ∈ changedCells H Y then Real.exp (-p * ρ ^ 2 / 4) else 1 := by
      apply prod_le_prod₀
      · intro c _
        exact sum_nonneg fun s _ => mul_nonneg
          (cellMass_nonneg hp hp' hρ hρ' (hH c.1 c.2) s) (Real.exp_nonneg _)
      · intro c _
        simpa [f] using cell_moment_le hp hρ hρ' (hH c.1 c.2) (hY c.1 c.2)
    _ = _ := by
      rw [prod_ite_mem_eq, prod_const, ← Real.exp_natCast_mul]
      congr 1
      ring

/-- A sample fails when a distinct list member ties or beats the target. -/
def failure (L : Finset (Matrix I I ℚ)) (H : Matrix I I ℚ) : Set (Sample I) :=
  {z | ∃ Y ∈ L, Y ≠ H ∧ disagreements Y z ≤ disagreements H z}

theorem fresh_failure_le {n : ℕ} {p ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {L : Finset (Matrix (Fin n) (Fin n) ℚ)}
    {H : Matrix (Fin n) (Fin n) ℚ} (hHL : H ∈ L)
    (hL : ∀ Y ∈ L, ButsonTowers.IsHadamard Y) :
    eventMass (sampleMass p ρ H) (failure L H) ≤
      (L.card : ℝ) * Real.exp (-(n : ℝ) * p * ρ ^ 2 / 4) := by
  have hH := hL H hHL
  let rivals := L.erase H
  calc
    _ ≤ ∑ Y ∈ rivals, eventMass (sampleMass p ρ H)
        {z | disagreements Y z ≤ disagreements H z} := by
      simp only [eventMass]
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      have hz := sampleMass_nonneg hp hp' hρ hρ' hH.2.1 z
      by_cases hf : z ∈ failure L H
      · rw [ite_eq_left hf]
        obtain ⟨Y, hYL, hne, hscore⟩ := hf
        have hr : Y ∈ rivals := mem_erase.mpr ⟨hne, hYL⟩
        simpa only [Set.mem_ofPred_eq, ite_eq_left hscore] using
          (single_le_sum (f := fun Y =>
            @ite ℝ (z ∈ ({w | disagreements Y w ≤ disagreements H w} : Set (Sample (Fin n))))
              (Classical.propDecidable _) (sampleMass p ρ H z) 0)
            (fun _ _ => by split <;> first | exact hz | exact le_rfl) hr)
      · rw [ite_eq_right hf]
        exact sum_nonneg fun _ _ => by split <;> first | exact hz | exact le_rfl
    _ ≤ ∑ _Y ∈ rivals, Real.exp (-(n : ℝ) * p * ρ ^ 2 / 4) := by
      apply sum_le_sum
      intro Y hY
      obtain ⟨hne, hYL⟩ := mem_erase.mp hY
      refine (pair_tie_or_beat_le hp hp' hρ hρ' hH.2.1 (hL Y hYL).2.1).trans ?_
      have hd : (n : ℝ) ≤ (changedCells H Y).card := by
        exact_mod_cast card_changedCells_ge hH (hL Y hYL) hne.symm
      apply Real.exp_le_exp.mpr
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hp) (sq_nonneg ρ))
        (show 0 ≤ (4 : ℝ) by norm_num)
      simpa only [neg_mul, neg_div] using neg_le_neg h
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (erase_subset H L)) (Real.exp_nonneg _)

theorem fresh_failure_le_inv_sq {n : ℕ} {D p ρ : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    {L : Finset (Matrix (Fin n) (Fin n) ℚ)} {H : Matrix (Fin n) (Fin n) ℚ}
    (hHL : H ∈ L) (hL : ∀ Y ∈ L, ButsonTowers.IsHadamard Y)
    (hcard : (L.card : ℝ) ≤ Real.exp (D * Real.log (2 * n) ^ 2))
    (hbudget : (4 * D + 8 / Real.log 2) * Real.log (2 * n) ^ 2 ≤
      (n : ℝ) * p * ρ ^ 2) :
    eventMass (sampleMass p ρ H) (failure L H) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hn : 0 < n := by simpa using (hL H hHL).1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (2 * n) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogn : Real.log n ≤ Real.log (2 * n) :=
    Real.log_le_log hn' (by linarith)
  have hlog_bound : Real.log n ≤ Real.log (2 * n) ^ 2 / Real.log 2 := by
    calc
      Real.log n ≤ Real.log (2 * n) := hlogn
      _ ≤ _ := (le_div_iff₀ hlog2).mpr (by
        simpa [pow_two] using mul_le_mul_of_nonneg_left hlog
          (show 0 ≤ Real.log (2 * n) by linarith))
  calc
    _ ≤ (L.card : ℝ) * Real.exp (-(n : ℝ) * p * ρ ^ 2 / 4) :=
      fresh_failure_le hp hp' hρ hρ' hHL hL
    _ ≤ Real.exp (D * Real.log (2 * n) ^ 2) * Real.exp (-(n : ℝ) * p * ρ ^ 2 / 4) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ ≤ Real.exp (-2 * Real.log n) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      calc
        _ = D * Real.log (2 * n) ^ 2 - ((n : ℝ) * p * ρ ^ 2) / 4 := by ring
        _ ≤ D * Real.log (2 * n) ^ 2 - ((4 * D + 8 / Real.log 2) * Real.log (2 * n) ^ 2) / 4 :=
          sub_le_sub_left (div_le_div_of_nonneg_right hbudget (by norm_num)) _
        _ = -2 * (Real.log (2 * n) ^ 2 / Real.log 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonpos_left hlog_bound (by norm_num)
    _ = _ := by
      rw [show -2 * Real.log n = -(Real.log n + Real.log n) by ring,
        Real.exp_neg, Real.exp_add, Real.exp_log hn', pow_two]

end

end ListRepair.Fresh
