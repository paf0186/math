import Young.Density
import Young.Dyadic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open Finset
namespace Young.Explicit

noncomputable def mainTerm : ℝ := (2.15:ℝ)^2 / (34000000*1088)
noncomputable def rate : ℝ := mainTerm - 1/10^12

def Good (y : ℝ) (m : ℕ) : Prop :=
  Odd m ∧ H (64*m) ∧ 5*y/17 ≤ 64*m ∧ 64*(m:ℝ) ≤ y

def Evidence (y : ℝ) : Prop :=
  ∃ (S : ℝ) (A W : ℕ → ℝ), 10^26 ≤ S ∧
    mainTerm*y*S ≤ ∑ m ∈ Icc 1 ⌊y/64⌋₊, A m ∧
    (∑ m ∈ Icc 1 ⌊y/64⌋₊, (W m - S)^2) ≤ y*S ∧
    ∀ m ∈ Icc 1 ⌊y/64⌋₊, A m ≤ W m ∧ (0 < A m → Good y m)

def EvidenceAt (D y : ℝ) : Prop :=
  ∃ (S : ℝ) (A W : ℕ → ℝ), D^2 ≤ S ∧
    mainTerm*y*S ≤ ∑ m ∈ Icc 1 ⌊y/64⌋₊, A m ∧
    (∑ m ∈ Icc 1 ⌊y/64⌋₊, (W m - S)^2) ≤ y*S ∧
    ∀ m ∈ Icc 1 ⌊y/64⌋₊, A m ≤ W m ∧ (0 < A m → Good y m)

theorem supportAt {D y : ℝ} (dp : 0 < D) (hy : 0 ≤ y) (evidence : EvidenceAt D y) :
    ∃ R : Finset ℕ, (mainTerm - 1/D)*y ≤ R.card ∧ ∀ m ∈ R, Good y m := by
  obtain ⟨S,A,W,large,mass,var,good⟩ := evidence
  have hs : 0 < S := lt_of_lt_of_le (by positivity) large
  let T := Icc 1 ⌊y/64⌋₊
  let R := T.filter (fun m => 0 < A m)
  refine ⟨R,?_,fun m hm => (good m (mem_filter.mp hm).1).2 (mem_filter.mp hm).2⟩
  have size : (T.card:ℝ) ≤ y := by
    simp only [T, Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.floor_le (by positivity : 0 ≤ y/64)).trans (by linarith)
  have dev : ∑ m ∈ T, |W m - S| ≤ y*S/D := by
    have cs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun m => |W m - S|)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at cs
    have up := cs.trans (mul_le_mul size var (sum_nonneg fun _ _ => sq_nonneg _) hy)
    have bound : y*(y*S) ≤ (y*S/D)^2 := by
      rw [div_pow,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left large (by positivity : 0 ≤ y^2*S)]
    exact le_of_sq_le_sq (up.trans bound) (by positivity)
  have upper : ∑ m ∈ T, A m ≤ ∑ m ∈ T, ((if 0 < A m then S else 0) + |W m - S|) := by
    apply sum_le_sum
    intro m hm
    split
    · linarith [(good m hm).1, le_abs_self (W m - S)]
    · linarith [abs_nonneg (W m - S)]
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul] at upper
  change ∑ m ∈ T, A m ≤ (R.card:ℝ)*S + _ at upper
  change mainTerm*y*S ≤ ∑ m ∈ T, A m at mass
  apply le_of_mul_le_mul_right _ hs
  rw [sub_mul,div_mul_eq_mul_div,one_mul,mul_sub_right_distrib,div_mul_eq_mul_div]
  linarith only [mass,upper,dev]

theorem support {y : ℝ} (hy : 0 ≤ y) (evidence : Evidence y) :
    ∃ R : Finset ℕ, rate*y ≤ R.card ∧ ∀ m ∈ R, Good y m := by
  obtain ⟨S,A,W,large,rest⟩ := evidence
  exact supportAt (D := 10^12) (by norm_num) hy ⟨S,A,W,by linarith,rest⟩

end Young.Explicit
