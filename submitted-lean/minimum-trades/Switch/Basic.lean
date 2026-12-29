module

public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Perm

/-! Distances and restricted dot products of real sign matrices. -/
@[expose] public section
open Matrix Finset
namespace Switch

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
variable {n : ℕ} {H Y : Mat n}
def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1
def Signs (H : Mat n) : Prop := ∀ i j, Sign (H i j)

theorem Sign.sq {x : ℤ} (hx : Sign x) : x*x = 1 := by
  rcases hx with rfl|rfl <;> decide

theorem Sign.mul {x y : ℤ} (hx : Sign x) (hy : Sign y) : Sign (x*y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [Sign]

theorem sign_of_sq {x : ℤ} (h : x*x = 1) : Sign x := by
  have := mul_eq_zero.mp (show (x-1)*(x+1) = 0 by nlinarith)
  unfold Sign
  omega

theorem signs (h : H.IsHadamard) : Signs H :=
  fun i j => sign_of_sq (by simpa using (h.apply_mem i j).1)

def dif (H Y : Mat n) (i : Fin n) := univ.filter fun j => H i j ≠ Y i j
def rows (H Y : Mat n) := univ.filter fun i => (dif H Y i).Nonempty
def dist (H Y : Mat n) : ℕ := ∑ i, (dif H Y i).card
def dot (H : Mat n) (i j : Fin n) (s : Finset (Fin n)) : ℤ :=
  ∑ k ∈ s, H i k * H j k

@[simp] theorem mem_dif {i j : Fin n} : j ∈ dif H Y i ↔ H i j ≠ Y i j := by simp [dif]
@[simp] theorem mem_rows {i : Fin n} : i ∈ rows H Y ↔ (dif H Y i).Nonempty := by simp [rows]

theorem dist_transpose (H Y : Mat n) : dist Hᵀ Yᵀ = dist H Y := by
  have count (A B : Mat n) :
      dist A B = ∑ i, ∑ j, if A i j ≠ B i j then (1 : ℕ) else 0 := by
    unfold dist dif
    apply sum_congr rfl
    intro i _
    exact (by simpa only [Nat.cast_id] using
      (sum_boole (R := ℕ) (fun j => A i j ≠ B i j) univ).symm)
  rw [count, count, sum_comm]
  rfl

theorem dot_univ (h : H.IsHadamard) (i j : Fin n) :
    dot H i j univ = if i = j then (n : ℤ) else 0 := by
  simpa [dot, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg (fun M : Mat n => M i j) h.mul_conjTranspose

theorem dot_swap (H : Mat n) (i j : Fin n) (s) : dot H i j s = dot H j i s := by
  simp [dot, mul_comm]

theorem had_of_dot (h : Signs H) (hd : ∀ i j, i ≠ j → dot H i j univ = 0) :
    H.IsHadamard := by
  by_cases hn : n = 0
  · subst n
    exact ⟨fun i => Fin.elim0 i, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  apply IsHadamard.of_mul_conjTranspose
  · intro i j
    simp [Unitary.mem_iff, (h i j).sq]
  · ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.mul_apply, fun k => (h i k).sq]
    · simpa [Matrix.mul_apply, Matrix.one_apply, hij, dot] using hd i j hij
  · exact IsRegular.of_ne_zero (by simpa using hn)

theorem changed_sign (h : Signs H) (g : Signs Y) {i j} (hij : j ∈ dif H Y i) :
    Y i j = -H i j := by
  rw [mem_dif] at hij
  rcases h i j with h'|h' <;> rcases g i j with g'|g' <;> omega

theorem outside {i} (hi : i ∉ rows H Y) (j) : Y i j = H i j := by
  by_contra he
  exact hi (mem_rows.mpr ⟨j, mem_dif.mpr (Ne.symm he)⟩)

theorem restricted (h : H.IsHadamard) (g : Y.IsHadamard) {i j}
    (hj : j ∉ rows H Y) : dot H i j (dif H Y i) = 0 := by
  have eq : dot H i j univ - dot Y i j univ = 2 * dot H i j (dif H Y i) := by
    unfold dot dif
    rw [← sum_sub_distrib, sum_filter, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [outside hj k]
    split
    · next hk => rw [changed_sign (signs h) (signs g) (mem_dif.mpr hk)]; ring
    · next hk => rw [not_ne_iff.mp hk]; ring
  rw [dot_univ h, dot_univ g] at eq
  omega

theorem project (h : H.IsHadamard) (i) (s : Finset (Fin n)) (k : Fin n) :
    ∑ j, H i k * H j k * dot H i j s = if k ∈ s then (n : ℤ) else 0 := by
  simp only [dot, mul_sum]
  rw [sum_comm]
  have t (l : Fin n) :
      ∑ j, H i k * H j k * (H i l * H j l) =
        H i k * H i l * (if k = l then (n : ℤ) else 0) := by
    rw [← dot_univ h.transpose, dot, mul_sum]
    apply sum_congr rfl
    intro j _
    simp only [transpose_apply]
    ring
  simp_rw [t]
  simp [mul_ite, (signs h i k).sq]

theorem parseval (h : H.IsHadamard) (i) (s : Finset (Fin n)) :
    ∑ j, dot H i j s ^ 2 = (n : ℤ) * s.card := by
  have one (k : Fin n) (hk : k ∈ s) :
      ∑ j, H i k * H j k * dot H i j s = (n : ℤ) := by
    rw [project h, ite_eq_left hk]
  simp only [pow_two, dot]
  simp_rw [sum_mul]
  rw [sum_comm]
  change ∑ k ∈ s, ∑ j, H i k * H j k * dot H i j s = _
  rw [sum_congr rfl one]
  simp [mul_comm]

end Switch
