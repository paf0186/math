import ListRepair.RowBounds
import Mathlib.Algebra.Order.Floor.Semiring

open scoped BigOperators

namespace ListRepair

def sampleFactor (δ : ℚ) : ℕ := ⌈4 / δ ^ 2⌉₊ + 1

def logarithmicLength (n : ℕ) : ℕ := Nat.log2 (2 * n) + 1

def cubicLength (C : ℚ) (n : ℕ) : ℕ :=
  sampleFactor (1 / (16 * C)) * (2 * logarithmicLength n)

def rowLength (C : ℚ) (n : ℕ) : ℕ :=
  sampleFactor (witnessProbability C / 8) * logarithmicLength n

def innerLength (C : ℚ) : ℕ :=
  ⌈4 / ((witnessProbability C / 16) * (scoreThreshold C / 4) ^ 2)⌉₊ + 1

theorem logarithmicLength_pos (n : ℕ) : 0 < logarithmicLength n := Nat.succ_pos _

theorem cubicLength_pos (C : ℚ) (n : ℕ) : 0 < cubicLength C n :=
  Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (logarithmicLength_pos n))

theorem rowLength_pos (C : ℚ) (n : ℕ) : 0 < rowLength C n :=
  Nat.mul_pos (Nat.succ_pos _) (logarithmicLength_pos n)

theorem innerLength_pos (C : ℚ) : 0 < innerLength C := Nat.succ_pos _

theorem logarithmicLength_bound (n : ℕ) : 2 * n < 2 ^ logarithmicLength n := by
  exact Nat.lt_log2_self

theorem log_sampling_bound {δ : ℚ} (hδ : 0 < δ) {j l : ℕ} (hj : j < 2 ^ l) :
    (j : ℝ) * Real.exp (-(↑(sampleFactor δ * l) : ℝ) * (δ : ℝ) ^ 2 / 4) < 1 := by
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hc : (4 : ℝ) / (δ : ℝ) ^ 2 ≤ sampleFactor δ := by
    have h : (4 : ℚ) / δ ^ 2 ≤ (sampleFactor δ : ℚ) :=
      (Nat.le_ceil _).trans (by simp [sampleFactor])
    exact_mod_cast h
  have hm : (l : ℝ) ≤ ((sampleFactor δ * l : ℕ) : ℝ) * (δ : ℝ) ^ 2 / 4 := by
    have h := (div_le_iff₀ (by positivity : 0 < (δ : ℝ) ^ 2)).mp hc
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ l)]
  have he : (2 : ℝ) ^ l ≤ Real.exp (l : ℝ) := by
    rw [← mul_one (l : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) l
  have hj' : (j : ℝ) < (2 : ℝ) ^ l := by exact_mod_cast hj
  rw [show -(↑(sampleFactor δ * l) : ℝ) * (δ : ℝ) ^ 2 / 4 =
    -((↑(sampleFactor δ * l) : ℝ) * (δ : ℝ) ^ 2 / 4) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_one (Real.exp_pos _)).mpr (hj'.trans_le (he.trans (Real.exp_le_exp.mpr hm)))

theorem cubicLength_bound (C : ℚ) (hC : 1 ≤ C) {n : ℕ} (hn : 0 < n) :
    (2 * (n : ℝ) ^ 2) *
      Real.exp (-(cubicLength C n : ℝ) * (1 / (16 * (C : ℝ))) ^ 2 / 4) < 1 := by
  have h := logarithmicLength_bound n
  have hh : 2 * n ^ 2 < 2 ^ (2 * logarithmicLength n) := by
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rw [← pow_mul, mul_comm (logarithmicLength n) 2] at hh
    nlinarith only [hh]
  simpa [cubicLength, Rat.cast_div, Rat.cast_mul, Rat.cast_one] using
    (log_sampling_bound (δ := 1 / (16 * C)) (by positivity) hh)

theorem rowLength_bound (C : ℚ) (hC : 1 ≤ C) (n : ℕ) :
    (2 * (n : ℝ)) *
      Real.exp (-(rowLength C n : ℝ) * ((witnessProbability C : ℝ) / 8) ^ 2 / 4) < 1 := by
  simpa [rowLength] using
    (log_sampling_bound (δ := witnessProbability C / 8)
      (by unfold witnessProbability witnessScale; positivity) (logarithmicLength_bound n))

theorem innerLength_bound (C : ℚ) (hC : 1 ≤ C) :
    4 / ((innerLength C : ℝ) * ((scoreThreshold C : ℝ) / 4) ^ 2) ≤
      (witnessProbability C : ℝ) / 16 := by
  let d := (witnessProbability C / 16) * (scoreThreshold C / 4) ^ 2
  have hd : 0 < d := by unfold d witnessProbability scoreThreshold witnessScale; positivity
  have hl : 4 / d ≤ (innerLength C : ℚ) := (Nat.le_ceil _).trans (by simp [innerLength, d])
  have hh := (div_le_iff₀ hd).mp hl
  have hh' : (4 : ℝ) ≤ (innerLength C : ℝ) *
      ((witnessProbability C : ℝ) / 16 * ((scoreThreshold C : ℝ) / 4) ^ 2) := by
    dsimp [d] at hh
    exact_mod_cast hh
  apply (div_le_iff₀ _).mpr
  · nlinarith only [hh']
  · have h : (0 : ℝ) < (scoreThreshold C : ℝ) := by
      exact_mod_cast (show 0 < scoreThreshold C by unfold scoreThreshold witnessScale; positivity)
    have hq : (0 : ℝ) < innerLength C := by exact_mod_cast innerLength_pos C
    positivity

abbrev RepairRecord (I : Type*) [Fintype I] (C : ℚ) :=
  SampleRecord I (cubicLength C (Fintype.card I)) (innerLength C) (rowLength C (Fintype.card I))

def recordCount (n m q s : ℕ) : ℕ :=
  (n ^ 2 + 1) * (n ^ 2) ^ m * (n * (n + 1) * n ^ q) ^ (2 * s)

theorem sampleRecord_card (I : Type*) [Fintype I] (m q s : ℕ) :
    Fintype.card (SampleRecord I m q s) = recordCount (Fintype.card I) m q s := by
  simp [SampleRecord, RowDraw, recordCount, two_mul, pow_add, pow_two,
    mul_assoc]

theorem recordCount_bound {n : ℕ} (hn : 2 ≤ n) (m q s : ℕ) :
    recordCount n m q s ≤ n ^ (3 + 2 * m + (q + 3) * (2 * s)) := by
  have hn' : 1 ≤ n := by omega
  have h₁ : n ^ 2 + 1 ≤ n ^ 3 := by nlinarith
  have h₂ : n * (n + 1) * n ^ q ≤ n ^ (q + 3) := by
    rw [pow_add, mul_comm]
    apply Nat.mul_le_mul_left
    nlinarith
  unfold recordCount
  rw [pow_add, pow_add, pow_mul n 2 m, pow_mul n (q + 3) (2 * s)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) (Nat.pow_le_pow_left h₂ _)

theorem repairRecord_card_bound {n : ℕ} (hn : 2 ≤ n) (C : ℚ) :
    Fintype.card (RepairRecord (Fin n) C) ≤ n ^ (3 +
      (4 * sampleFactor (1 / (16 * C)) +
        2 * (innerLength C + 3) * sampleFactor (witnessProbability C / 8)) *
        logarithmicLength n) := by
  rw [sampleRecord_card, Fintype.card_fin]
  refine (recordCount_bound hn _ _ _).trans_eq ?_
  congr 1
  unfold cubicLength rowLength
  ring

end ListRepair
