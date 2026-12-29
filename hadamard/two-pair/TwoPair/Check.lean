module

public import TwoPair.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import TwoPair.Bounds
import TwoPair.Injective
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Kernel checks of the two weight identities

Substitute powers of 256 for the eight channels. A single product of two
substituted cells represents their whole 8 by 8 outer product. The transpose
comes from swapping the substitutions. Once the absolute value of every
coefficient of the residual is bounded by 255, `digits_injective` recovers all
64 entries from a single zero test.
-/

@[expose] public section

namespace TwoPair.Packed

/-- Reduce a finite sum over an explicit range in the kernel. -/
def tally : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => tally n f + f n

def packedCell (c : Cell) (f : Fin 8 → ℤ) : ℤ :=
  c.a * f ⟨c.e.val, by omega⟩ + c.c * f ⟨c.o.val + 4, by omega⟩

def packedWeight {n : ℕ} (T : Table n) (i k : Fin n) (same : Bool)
    (f g : Fin 8 → ℤ) : ℤ :=
  tally n fun j =>
    if h : j < n then
      let left := T i ⟨j, h⟩
      let right := T k ⟨j, h⟩
      if (left.rev == right.rev) = same then packedCell left f * packedCell right g else 0
    else 0

def α (p : Fin 8) : ℤ := 256 ^ (8 * p.val)
def β (p : Fin 8) : ℤ := 256 ^ p.val

def diagConst : ℤ := tally 8 (fun i => 256 ^ (8 * i + i))

def good {n : ℕ} (T : Table n) (t : ℤ) (i k : Fin n) : Bool :=
  packedWeight T i k true α β +
    packedWeight T i k true (fun p => eps p * β p) (fun p => eps p * α p) ==
    (if i = k then 2 * t * diagConst else 0) &&
  packedWeight T i k false α β + packedWeight T i k false β α == 0

private theorem tally_eq (n : ℕ) (f : ℕ → ℤ) :
    tally n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, Fin.sum_univ_castSucc, ih]; rfl

private theorem packedCell_eq (c : Cell) (f : Fin 8 → ℤ) :
    packedCell c f = ∑ p, c.coeff p * f p := by
  have h (p : Fin 8) : c.coeff p =
      (if p = ⟨c.e.val, by omega⟩ then c.a else 0) +
      (if p = ⟨c.o.val + 4, by omega⟩ then c.c else 0) := by
    simp only [Cell.coeff, Fin.ext_iff]
    split_ifs <;> omega
  simp [packedCell, h, add_mul, Finset.sum_add_distrib, ite_mul]

variable {n : ℕ} {T : Table n} {t : ℤ}

private theorem packedWeight_eq (i k : Fin n) (same : Bool) (f g : Fin 8 → ℤ) :
    packedWeight T i k same f g =
        ∑ p, ∑ q, weight T i k p q same * (f p * g q) := by
  rw [packedWeight, tally_eq]
  simp only [dite_eq_left (Fin.isLt _), packedCell_eq, weight, Finset.sum_mul]
  conv_rhs =>
    enter [2, p]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : ((T i j).rev == (T k j).rev) = same
  · simp only [h, ite_true, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · simp [h]

private def target (i k : Fin n) (t : ℤ) (p q : Fin 8) :=
  if i = k ∧ p = q then 2 * t else 0

private theorem target_eq (i k : Fin n) :
    (∑ p, ∑ q, target i k t p q * 256 ^ (8 * p.val + q.val)) =
    if i = k then 2 * t * diagConst else 0 := by
  by_cases h : i = k <;> simp [target, h, ite_mul, diagConst, tally_eq, Finset.mul_sum]

private theorem plus_eq (i k : Fin n) (hg : good T t i k = true) :
    (∑ p, ∑ q, (weight T i k p q true + eps p * eps q * weight T i k q p true -
      target i k t p q) * 256 ^ (8 * p.val + q.val)) = 0 := by
  rw [good, Bool.and_eq_true, beq_iff_eq] at hg
  have hp := hg.1
  rw [packedWeight_eq, packedWeight_eq, ← target_eq, ← sub_eq_zero] at hp
  rw [Finset.sum_comm (f := fun p q =>
    weight T i k p q true * ((eps p * β p) * (eps q * α q)))] at hp
  refine Eq.trans ?_ hp
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [α, β, pow_add]
  ring

private theorem minus_eq (i k : Fin n) (hg : good T t i k = true) :
    (∑ p, ∑ q, (weight T i k p q false + weight T i k q p false) *
      256 ^ (8 * p.val + q.val)) = 0 := by
  rw [good, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hg
  have hm := hg.2
  rw [packedWeight_eq, packedWeight_eq] at hm
  rw [Finset.sum_comm (f := fun p q =>
    weight T i k p q false * (β p * α q))] at hm
  refine Eq.trans ?_ hm
  simp_rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  simp only [α, β, pow_add]
  ring

/-- Checking two packed equalities per row pair suffices for all weight equations.
Each residual is the sum of two weights, minus a diagonal term bounded by `2 * |t|`. -/
theorem certify (hsize : 2 * (n : ℤ) + 2 * |t| < 256)
    (hv : ∀ i j, (T i j).Valid) (hg : ∀ i k, good T t i k = true) :
    Certified T t where
  valid := hv
  plus i k p q := by
    apply sub_eq_zero.mp
    refine digits_injective (fun r s =>
      weight T i k r s true + eps r * eps s * weight T i k s r true - target i k t r s)
      ?_ (plus_eq i k (hg i k)) p q
    intro r s
    have ht := abs_le.mp (le_refl |t|)
    have h₁ := abs_le.mp (weight_bound hv i k r s true)
    have h₂ := abs_le.mp (weight_bound hv i k s r true)
    apply abs_lt.mpr
    unfold eps target
    split_ifs <;> simp <;> omega
  minus i k p q := by
    refine digits_injective (fun r s =>
      weight T i k r s false + weight T i k s r false)
      ?_ (minus_eq i k (hg i k)) p q
    intro r s
    have ht := abs_nonneg t
    have h₁ := abs_le.mp (weight_bound hv i k r s false)
    have h₂ := abs_le.mp (weight_bound hv i k s r false)
    apply abs_lt.mpr
    omega

end TwoPair.Packed
