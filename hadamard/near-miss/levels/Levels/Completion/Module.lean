module

public import Levels.Completion.Criterion
public import Mathlib.Algebra.Module.Submodule.Basic

/-! The scaled lattice is an integer submodule containing a copy of a Z^m. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pair
open Matrix
variable {q : Nat} (p : Pair q)

def lattice : Submodule Int (Vec q) where
  carrier := setOf p.L
  add_mem' := by
    intro x y hx hy i
    rw [mulVec_add,Pi.add_apply]
    exact dvd_add (hx i) (hy i)
  zero_mem' := by
    intro i
    rw [mulVec_zero,Pi.zero_apply]
    exact dvd_zero _
  smul_mem' := by
    intro z x hx i
    rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_of_dvd_right (hx i) _

theorem lattice_mem (x : Vec q) : Iff (Membership.mem p.lattice x) (p.L x) := Iff.rfl

theorem lattice_full (x : Vec q) : Membership.mem p.lattice (HSMul.hSMul (a q) x) :=
  p.basis_mem x

end NearMiss.Levels.Completion.Pair
