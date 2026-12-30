import ListRepair.OutputCost

/-! Explicit quasipolynomial bounds for the record search and solver output. -/
open Finset
noncomputable section
namespace ListRepair

def Quasipolynomial (f : ℕ → ℕ) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ 2^(A * logarithmicLength n ^ 2)

namespace Quasipolynomial
variable {f g : ℕ → ℕ}

theorem mono (hg : Quasipolynomial g) (h : ∀ n, 2 ≤ n → f n ≤ g n) : Quasipolynomial f := by
  obtain ⟨A,hA⟩ := hg
  exact ⟨A,fun n hn => (h n hn).trans (hA n hn)⟩

theorem mul (hf : Quasipolynomial f) (hg : Quasipolynomial g) :
    Quasipolynomial (fun n => f n * g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun n hn => ?_⟩
  rw [add_mul,pow_add]
  exact Nat.mul_le_mul (ha n hn) (hb n hn)

theorem add (hf : Quasipolynomial f) (hg : Quasipolynomial g) :
    Quasipolynomial (fun n => f n + g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun n hn => ?_⟩
  let m := logarithmicLength n ^ 2
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (logarithmicLength_pos n).ne')
  have h1 : f n ≤ 2^((a+b)*m) := (ha n hn).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have h2 : g n ≤ 2^((a+b)*m) := (hb n hn).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  calc
    _ ≤ 2^((a+b)*m) + 2^((a+b)*m) := Nat.add_le_add h1 h2
    _ = 2^((a+b)*m+1) := by rw [pow_succ,mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by rw [add_mul (a+b) 1,one_mul]; exact Nat.add_le_add_left hm _)

theorem const (a : ℕ) : Quasipolynomial (fun _ => a) := by
  refine ⟨a,fun n _ => (Nat.lt_two_pow_self (n := a)).le.trans ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  exact le_mul_of_one_le_right (by omega) (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero _ (logarithmicLength_pos n).ne'))

theorem arg : Quasipolynomial (fun n => n) := by
  refine ⟨1,fun n _ => ?_⟩
  have h := logarithmicLength_bound n
  have hp := logarithmicLength_pos n
  exact le_trans (show n ≤ 2^logarithmicLength n by omega) (Nat.pow_le_pow_right
    (by decide) (by nlinarith))

theorem logLength : Quasipolynomial logarithmicLength := by
  refine ⟨1,fun n _ => (Nat.lt_two_pow_self (n := logarithmicLength n)).le.trans ?_⟩
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [logarithmicLength_pos n])

theorem pow (hf : Quasipolynomial f) (d : ℕ) : Quasipolynomial (fun n => f n ^ d) := by
  induction d with
  | zero => simpa using const 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

theorem records (C : ℚ) : Quasipolynomial (fun n => Fintype.card (RepairRecord (Fin n) C)) := by
  let b := 4 * sampleFactor (1 / (16 * C)) +
    2 * (innerLength C + 3) * sampleFactor (witnessProbability C / 8)
  refine ⟨3+b,fun n hn => (repairRecord_card_bound hn C).trans ?_⟩
  let l := logarithmicLength n
  have h : n ≤ 2^l := by have := logarithmicLength_bound n; unfold l; omega
  have hl : 1 ≤ l := logarithmicLength_pos n
  refine (Nat.pow_le_pow_left h _).trans ?_
  rw [← pow_mul]
  change 2^(l * (3+b*l)) ≤ 2^((3+b)*l^2)
  exact Nat.pow_le_pow_right (by decide) (by nlinarith [sq_nonneg (l-1:ℤ)])

end Quasipolynomial

open Classical in
def exhaustive : ErasureSolver :=
  fun P => (univ.filter (fun H => P.completes H)).toList

theorem exhaustive_correct (B : ℚ) : exhaustive.correct B := by
  intro P _ H
  simp [exhaustive]

theorem exhaustive_list {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 1 ≤ C)
    {X : Matrix (Fin n) (Fin n) ℚ} (hX : ButsonTowers.IsSignMatrix X)
    (H : Matrix (Fin n) (Fin n) ℚ) :
    H ∈ repairList exhaustive hn (↑⌈C⌉₊ : ℚ) ⌊C*n⌋₊ X ↔
      ButsonTowers.IsHadamard H ∧ (editCount X H : ℝ) ≤ C*n := by
  have hc : 1 ≤ ⌈C⌉₊ := Nat.one_le_ceil_iff.mpr (by linarith)
  have hfloor : ⌊C * (n : ℝ)⌋₊ ≤ ⌈C⌉₊ * n := by
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
  rw [mem_repairList_iff exhaustive hn (by exact_mod_cast hc : (1:ℚ) ≤ (⌈C⌉₊ : ℕ))
    (exhaustive_correct _) _ (by exact_mod_cast hfloor) hX, Nat.le_floor_iff (by positivity)]

end ListRepair
