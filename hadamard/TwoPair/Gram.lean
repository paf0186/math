module

public import TwoPair.Basic
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
The coefficient certificate is independent of the group. Each pair of cells contributes
a correlation at one of just two shifts according as their directions agree or disagree.
-/
@[expose] public section

namespace TwoPair

open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]
variable {n : ℕ} {t : ℤ} {T : Table n}
variable {h : G} {u : Fin 8 → G → ℤ}

/-- A reflected channel is either even or odd according to its label. -/
def Parity (h : G) (u : Fin 8 → G → ℤ) : Prop :=
  ∀ p x, u p (h - x) = eps p * u p x

private lemma corr_flip (hu : Parity h u) (p q : Fin 8) (d : G) :
    corr (u q) (u p) d = eps p * eps q * corr (u p) (u q) d := by
  unfold corr
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.subLeft (h - d)) _ _ ?_
  intro x
  simp only [Equiv.subLeft_apply]
  rw [show h - d - x + d = h - x by abel, show h - d - x = h - (x+d) by abel,
    hu p, hu q]
  ring

/-- The optional reversal on the column coordinate of a developed block. -/
def orient (r : Bool) (y : G) : G := if r then -y else y

private def shift (r : Bool) (x : G) : G ≃ G where
  toFun y := orient r y - x
  invFun z := orient r (z + x)
  left_inv y := by cases r <;> simp [orient]
  right_inv z := by cases r <;> simp [orient]

private lemma corr_cell (hu : Parity h u) (r s : Bool) (p q : Fin 8) (x z : G) :
    (∑ y : G, u p (orient r y - x) * u q (orient s y - z)) =
    if (r == s) = true then corr (u p) (u q) (x - z)
    else eps q * corr (u p) (u q) (h + x + z) := by
  split
  · next he =>
    have hrs : r = s := by simpa using he
    subst s
    refine Fintype.sum_equiv (shift r x) _ _ ?_
    intro y
    change _ = u p (orient r y - x) * u q (orient r y - x + (x - z))
    rw [show orient r y - x + (x - z) = orient r y - z by abel]
  · next he =>
    unfold corr
    rw [mul_sum]
    refine Fintype.sum_equiv (shift r x) _ _ ?_
    intro y
    change _ = eps q * (u p (orient r y - x) * u q (orient r y - x + (h + x + z)))
    have hr : orient s y = -orient r y := by cases r <;> cases s <;> simp_all [orient]
    rw [show orient s y - z = h - (orient r y - x + (h + x + z)) by rw [hr]; abel,
      hu q]
    ring

/-- Develop each cell into a group-indexed block and sum its signed channels. -/
def assemble (T : Table n) (u : Fin 8 → G → ℤ) :
    Matrix (Fin n × G) (Fin n × G) ℤ :=
  Matrix.of fun ix jy =>
    ∑ p : Fin 8, (T ix.1 jy.1).coeff p *
      u p (orient (T ix.1 jy.1).rev jy.2 - ix.2)

/-- Split the inner product of a pair of rows into the two possible directions. -/
private lemma row_expand (hu : Parity h u) (T : Table n) (i k : Fin n) (x z : G) :
    (∑ jy, assemble T u (i,x) jy * assemble T u (k,z) jy) =
    (∑ p, ∑ q, weight T i k p q true * corr (u p) (u q) (x - z)) +
    (∑ p, ∑ q, weight T i k p q false * (eps q * corr (u p) (u q) (h + x + z))) := by
  rw [Fintype.sum_prod_type]
  simp only [assemble, Matrix.of_apply, sum_mul_sum]
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib, weight, sum_mul]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext q; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_lhs =>
    rw [sum_comm]
    arg 2; ext p; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  simp_rw [mul_mul_mul_comm ((T i j).coeff p) _ ((T k j).coeff q), ← mul_sum,
    corr_cell hu]
  cases (T i j).rev <;> cases (T k j).rev <;> simp

/-- Add a sum to its transpose. This makes both cancellations transparent. -/
private lemma double_sum (v : Fin 8 → Fin 8 → ℤ) :
    2 * (∑ p, ∑ q, v p q) = ∑ p, ∑ q, (v p q + v q p) := by
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [sum_add_distrib]

private lemma same_sum (ht : Certified T t) (hu : Parity h u) (i k : Fin n) (d : G) :
    (∑ p, ∑ q, weight T i k p q true * corr (u p) (u q) d) =
    if i = k then t * ∑ p, corr (u p) (u p) d else 0 := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [double_sum]
  calc
    _ = ∑ p, ∑ q, (if i = k ∧ p = q then 2 * t else 0) * corr (u p) (u q) d := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      rw [← ht.plus, corr_flip hu p q d]
      ring
    _ = _ := by
      by_cases h : i = k <;> simp [h, ite_mul, mul_sum, mul_assoc]

private lemma opposite_sum (ht : Certified T t) (hu : Parity h u) (i k : Fin n) (d : G) :
    (∑ p, ∑ q, weight T i k p q false * (eps q * corr (u p) (u q) d)) = 0 := by
  apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
  rw [double_sum, mul_zero]
  apply sum_eq_zero
  intro p _
  apply sum_eq_zero
  intro q _
  rw [corr_flip hu p q d, eq_neg_of_add_eq_zero_left (ht.minus i k p q)]
  have s : eps p = 1 ∨ eps p = -1 := by unfold eps; split <;> simp
  rcases s with hp | hp <;> rw [hp] <;> ring

/-- Each row inner product reduces to the sum of the eight autocorrelations. -/
theorem row_inner (ht : Certified T t) (hu : Parity h u) (i k : Fin n) (x z : G) :
    (∑ jy, assemble T u (i,x) jy * assemble T u (k,z) jy) =
    if i = k then t * ∑ p, corr (u p) (u p) (x - z) else 0 := by
  rw [row_expand hu, same_sum ht hu, opposite_sum ht hu, add_zero]

end TwoPair
