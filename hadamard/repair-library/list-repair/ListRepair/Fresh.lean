import ListRepair.Coverage
import Switch.Bound

/-! The finite product observation law for a labelled sign matrix. -/

open Finset Matrix
open scoped BigOperators

namespace ListRepair.Fresh

noncomputable section
open Classical

inductive Symbol
  | erased
  | positive
  | negative
  deriving DecidableEq, Fintype

abbrev Sample (I : Type*) := I × I → Symbol

def Symbol.value : Symbol → ℚ
  | .erased => 0
  | .positive => 1
  | .negative => -1

def cellMass (p ρ : ℝ) (h : ℚ) : Symbol → ℝ
  | .erased => 1 - p
  | .positive => p * (1 + ρ * (h : ℝ)) / 2
  | .negative => p * (1 - ρ * (h : ℝ)) / 2

theorem sum_symbol {R : Type*} [AddCommMonoid R] (f : Symbol → R) :
    ∑ s, f s = f .erased + f .positive + f .negative := by
  have h : (univ : Finset Symbol) = {.negative, .positive, .erased} := by decide
  rw [h]
  simp [add_comm, add_left_comm]

theorem cellMass_sum (p ρ : ℝ) (h : ℚ) : ∑ s, cellMass p ρ h s = 1 := by
  rw [sum_symbol]
  simp only [cellMass]
  ring

theorem cellMass_nonneg {p ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {h : ℚ} (hs : h = 1 ∨ h = -1) (s : Symbol) :
    0 ≤ cellMass p ρ h s := by
  have hu : 0 ≤ p * (1 + ρ) / 2 := by positivity
  have hv : 0 ≤ p * (1 - ρ) / 2 :=
    div_nonneg (mul_nonneg hp (sub_nonneg.mpr hρ')) (by norm_num)
  rcases hs with rfl | rfl <;> cases s <;>
    simp only [cellMass, Rat.cast_one, Rat.cast_neg, mul_one, mul_neg,
      ← sub_eq_add_neg, sub_neg_eq_add] <;> first | exact sub_nonneg.mpr hp' | exact hu | exact hv

variable {I : Type*} [Fintype I]

def sampleMass (p ρ : ℝ) (H : Matrix I I ℚ) (z : Sample I) : ℝ :=
  ∏ c : I × I, cellMass p ρ (H c.1 c.2) (z c)

theorem sampleMass_sum [DecidableEq I] (p ρ : ℝ) (H : Matrix I I ℚ) :
    ∑ z, sampleMass p ρ H z = 1 := by
  unfold sampleMass
  rw [← Fintype.prod_sum]
  simp [cellMass_sum]

theorem sampleMass_nonneg {p ρ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsSignMatrix H) (z : Sample I) :
    0 ≤ sampleMass p ρ H z :=
  prod_nonneg fun c _ => cellMass_nonneg hp hp' hρ hρ' (hH c.1 c.2) (z c)

def eventMass {Ω : Type*} [Fintype Ω] (μ : Ω → ℝ) (E : Set Ω) : ℝ :=
  ∑ z, if z ∈ E then μ z else 0

def mismatches (h : ℚ) (s : Symbol) : Prop :=
  s ≠ .erased ∧ s.value ≠ h

def disagreements (H : Matrix I I ℚ) (z : Sample I) : ℕ :=
  (univ.filter fun c : I × I => mismatches (H c.1 c.2) (z c)).card

theorem cast_disagreements (H : Matrix I I ℚ) (z : Sample I) :
    (disagreements H z : ℝ) =
      ∑ c : I × I, if mismatches (H c.1 c.2) (z c) then 1 else 0 := by
  rw [disagreements, sum_boole]

def changedCells (H Y : Matrix I I ℚ) : Finset (I × I) :=
  univ.filter fun c => H c.1 c.2 ≠ Y c.1 c.2

@[simp] theorem mem_changedCells {H Y : Matrix I I ℚ} {c : I × I} :
    c ∈ changedCells H Y ↔ H c.1 c.2 ≠ Y c.1 c.2 := by
  simp [changedCells]

theorem cast_card_changedCells (H Y : Matrix I I ℚ) :
    ((changedCells H Y).card : ℚ) = ListRepair.size (fun i j => H i j ≠ Y i j) := by
  rw [ListRepair.size]
  simp only [ListRepair.rowCount, ListRepair.indicator, changedCells, ← sum_boole,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : H i j ≠ Y i j <;> simp [h]

private theorem num_cast_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℚ}
    (hH : ButsonTowers.IsSignMatrix H) (i j : Fin n) : ((H i j).num : ℚ) = H i j := by
  rcases hH i j with hs | hs <;> rw [hs] <;> rfl

private theorem num_hadamard {n : ℕ} {H : Matrix (Fin n) (Fin n) ℚ}
    (hH : ButsonTowers.IsHadamard H) : (H.map Rat.num).IsHadamard := by
  apply Switch.had_of_dot
  · intro i j
    change (H i j).num = 1 ∨ (H i j).num = -1
    rcases hH.2.1 i j with hs | hs <;> simp [hs]
  · intro i j hij
    have hg := congrArg (fun A : Matrix (Fin n) (Fin n) ℚ => A i j) hH.2.2
    have hz : (∑ k, H i k * H j k) = 0 := by
      simpa [Matrix.mul_apply, Matrix.one_apply, hij] using hg
    have hcast : (↑(Switch.dot (H.map Rat.num) i j univ) : ℚ) = 0 := by
      simpa only [Switch.dot, Int.cast_sum, Int.cast_mul, Matrix.map_apply,
        num_cast_eq hH.2.1] using hz
    exact_mod_cast hcast

/-- The minimum distance of Farrell 2612.11583, Section 3, for rational signs. -/
theorem card_changedCells_ge {n : ℕ} {H Y : Matrix (Fin n) (Fin n) ℚ}
    (hH : ButsonTowers.IsHadamard H) (hY : ButsonTowers.IsHadamard Y)
    (hne : H ≠ Y) : n ≤ (changedCells H Y).card := by
  have hne' : H.map Rat.num ≠ Y.map Rat.num := by
    intro h
    apply hne
    ext i j
    have hij := congrArg (fun A : Switch.Mat n => (A i j : ℚ)) h
    simpa only [Matrix.map_apply, num_cast_eq hH.2.1, num_cast_eq hY.2.1] using hij
  have hd := Switch.distance (num_hadamard hH) (num_hadamard hY) hne'
  apply hd.trans_eq
  have count {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ x, if p x then 1 else 0 := by
    simpa only [Nat.cast_id] using (sum_boole (R := ℕ) p univ).symm
  calc
    Switch.dist (H.map Rat.num) (Y.map Rat.num) =
        ∑ i, ∑ j, if (H i j).num ≠ (Y i j).num then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      exact count (fun j => (H i j).num ≠ (Y i j).num)
    _ = ∑ c : Fin n × Fin n, if H c.1 c.2 ≠ Y c.1 c.2 then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      have he : (H i j).num = (Y i j).num ↔ H i j = Y i j := by
        constructor
        · intro h
          have h' := congrArg (fun x : ℤ => (x : ℚ)) h
          simpa only [num_cast_eq hH.2.1, num_cast_eq hY.2.1] using h'
        · exact congrArg Rat.num
      simp [he]
    _ = (changedCells H Y).card :=
      (count (fun c : Fin n × Fin n => H c.1 c.2 ≠ Y c.1 c.2)).symm

end

end ListRepair.Fresh
