module

public import TwoPair.Periodic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Binary functions on an odd abelian group

Multiplication `conv` below is convolution. Ordinary multiplication of functions
is pointwise. The all-nonzero indicator is a convolution identity on the
symmetric functions that vanish at the origin.
-/

@[expose] public section

namespace TwoPair.Bin

open Finset
abbrev Bit := ZMod 2

theorem twice (a : Bit) : a + a = 0 := CharTwo.add_self_eq_zero a

theorem eq_of_add_zero {a b : Bit} (h : a + b = 0) : a = b := by
  rw [← add_right_cancel_iff (a := b)]
  simpa [twice] using h

def ival (x : Bit) : ℤ := x.val

@[simp] theorem ival_cast (x : Bit) : (ival x : Bit) = x := by simp [ival]

theorem ival_cases (x : Bit) : ival x = 0 ∨ ival x = 1 := by
  have := ZMod.val_lt x
  unfold ival
  omega

theorem ival_add (x y : Bit) :
    ival (x+y) = ival x + ival y - 2 * (ival x * ival y) := by
  revert x y
  decide

def sgn (x : Bit) : ℤ := 1 - 2 * ival x

@[simp] theorem sgn_zero : sgn 0 = 1 := by decide
@[simp] theorem sgn_one : sgn 1 = -1 := by decide

theorem sgn_add (x y : Bit) : sgn (x+y) = sgn x * sgn y := by
  revert x y
  decide

theorem sgn_eq_iff {x y : Bit} : sgn x = sgn y ↔ x = y := by
  revert x y
  decide

theorem sgn_sign (x : Bit) : sgn x = 1 ∨ sgn x = -1 := by
  revert x
  decide

variable {G : Type} [AddCommGroup G]

def rev (a : G → Bit) (x : G) : Bit := a (-x)

/-- A symmetric binary label with its central bit fixed to zero. -/
structure Label (a : G → Bit) : Prop where
  zero : a 0 = 0
  symm (x : G) : a (-x) = a x

theorem Label.add {a b : G → Bit} (ha : Label a) (hb : Label b) : Label (a+b) :=
  ⟨by simp [ha.zero, hb.zero], fun x => by simp [ha.symm, hb.symm]⟩

theorem label_mirror (a : G → Bit) : Label (a + rev a) :=
  ⟨by simp [rev, twice], fun x => by simp [rev, add_comm]⟩

omit [AddCommGroup G] in
theorem add_twice (a : G → Bit) : a + a = 0 := by
  ext; exact twice _

variable [Fintype G]

theorem no_fixed (ho : Odd (Fintype.card G)) {x : G} (hx : -x = x) : x = 0 := by
  have hx2 : 2 • x = 0 := by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.mp hx
  have hc : Fintype.card G • x = 0 := card_nsmul_eq_zero
  obtain ⟨k,hk⟩ := ho
  rw [hk, add_smul, one_smul, Nat.mul_comm, mul_smul, hx2, smul_zero, zero_add] at hc
  exact hc

theorem Label.sum {a : G → Bit} (ha : Label a) (ho : Odd (Fintype.card G)) :
    ∑ x, a x = 0 := by
  refine sum_involution (fun x _ => -x) ?_ ?_ (by simp) (by simp)
  · intro x _
    rw [ha.symm, twice]
  · intro x _ hn e
    exact hn ((no_fixed ho e) ▸ ha.zero)

def conv (a b : G → Bit) (d : G) : Bit := ∑ x, a x * b (d-x)

theorem conv_comm (a b : G → Bit) : conv a b = conv b a := by
  ext d
  apply Fintype.sum_equiv (Equiv.subLeft d)
  intro x
  simp [mul_comm]

theorem conv_add (a b c : G → Bit) : conv a (b+c) = conv a b + conv a c := by
  ext; simp [conv, mul_add, sum_add_distrib]

theorem add_conv (a b c : G → Bit) : conv (a+b) c = conv a c + conv b c := by
  ext; simp [conv, add_mul, sum_add_distrib]

theorem conv_assoc (a b c : G → Bit) : conv (conv a b) c = conv a (conv b c) := by
  ext d
  simp only [conv, sum_mul, mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro x
  apply Fintype.sum_equiv (Equiv.subRight x)
  intro y
  simp only [Equiv.subRight_apply, mul_assoc]
  rw [show d-x-(y-x) = d-y by abel]

@[simp] theorem conv_zero (a : G → Bit) : conv a 0 = 0 := by ext; simp [conv]

theorem Label.convolve {a b : G → Bit} (ha : Label a) (hb : Label b) (ho : Odd (Fintype.card G)) :
    Label (Bin.conv a b) := by
  constructor
  · simp only [Bin.conv, zero_sub, hb.symm]
    apply Label.sum _ ho
    exact ⟨by simp [ha.zero], fun x => by simp [ha.symm,hb.symm]⟩
  · intro d
    apply Fintype.sum_equiv (Equiv.neg G)
    intro x
    simp only [Equiv.neg_apply, ha.symm]
    rw [show -d-x = -(d- -x) by abel, hb.symm]

variable [DecidableEq G]

/-- One nonzero site, as a binary group algebra element. -/
def single (z x : G) : Bit := if z = x then 1 else 0

/-- The indicator of the complement of the origin. -/
def E (x : G) : Bit := if x=0 then 0 else 1

omit [Fintype G] in
theorem label_E : Label (E : G → Bit) := ⟨by simp [E],by simp [E]⟩

theorem single_conv (z : G) (a : G → Bit) (x : G) : conv (single z) a x = a (x-z) := by
  simp [conv, single, ite_mul]

theorem E_conv {a : G → Bit} (ha : ∑ x, a x = 0) : conv E a = a := by
  have he : (E : G → Bit) = (fun _ => 1) + single 0 := by
    ext x
    by_cases h : x=0 <;> simp [E, single, h, Ne.symm, twice]
  rw [he, add_conv]
  ext d
  simp only [Pi.add_apply, single_conv, sub_zero]
  suffices conv (fun _ => 1) a d = 0 by rw [this, zero_add]
  simpa [conv, ha] using (Equiv.subLeft d).sum_comp a

theorem Label.unit {a : G → Bit} (ha : Label a) (ho : Odd (Fintype.card G)) :
    conv E a = a := E_conv (ha.sum ho)

end TwoPair.Bin
