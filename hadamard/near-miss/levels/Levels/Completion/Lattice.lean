module

public import Levels.Completion.Pair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The scaled lattice is its own dual. Denominators are explicit. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q : Nat} {c d x y : Vec q}

theorem cancel {z x y : Int} (hz : 0 < z) (h : z*x = z*y) : x = y := by
  have he : z*(x-y) = 0 := by rw [mul_sub,h,sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hz))

theorem cancel_vec {z : Int} (hz : 0 < z) (h : HSMul.hSMul z c = HSMul.hSMul z d) :
    c = d := funext fun i => cancel hz (congrFun h i)

theorem cancel_two (eq : q % 2 = 0) {z : Int} (h : Dvd.dvd (a q) (2*z)) :
    Dvd.dvd (a q) z := by
  cases h
  rename_i w hw
  have e : 2*((q/2:Nat):Int) = a q + 1 := by unfold a; omega
  refine Exists.intro (((q/2:Nat):Int)*w - z) ?_
  linear_combination ((q/2:Nat):Int)*hw - z*e

namespace Pair
variable (p : Pair q)

def T := -(p.U.transpose * p.V)
def L (c : Vec q) : Prop := forall i, Dvd.dvd (a q) (p.T.mulVec c i)
def UnitLine (c : Vec q) := And (p.L c) (dotProduct c c = a q)

theorem T_gram : Gram p.T (a q*b q) := by
  have hu := p.low.dual (ne_of_gt p.apos)
  unfold Gram at hu
  rw [transpose_transpose] at hu
  have hv := p.high
  unfold Gram at hv
  unfold Gram T
  rw [transpose_neg, transpose_mul, transpose_transpose, neg_mul_neg, mul_assoc,
    <- mul_assoc p.V, hv, Matrix.smul_mul, one_mul, Matrix.mul_smul, hu,
    smul_smul, mul_comm (b q)]

theorem solve : Iff (p.Rel c d) (p.T.mulVec c = HSMul.hSMul (a q) d) := by
  have hu := p.low.dual (ne_of_gt p.apos)
  unfold Gram at hu
  rw [transpose_transpose] at hu
  unfold T Rel
  rw [neg_mulVec, <- mulVec_mulVec]
  constructor
  . intro h
    rw [h, mulVec_neg, neg_neg, mulVec_mulVec, hu, smul_mulVec, one_mulVec]
  intro h
  have e := congrArg (Matrix.mulVec p.U) h
  rw [mulVec_neg, mulVec_mulVec, show p.U * p.U.transpose = _ from p.low, smul_mulVec,
    one_mulVec, mulVec_smul] at e
  apply cancel_vec p.apos
  rw [smul_neg, <- e, neg_neg]

theorem unique (h : p.Rel c d) (g : p.Rel c y) : d = y :=
  cancel_vec p.apos ((p.solve.mp h).symm.trans (p.solve.mp g))

theorem mem : Iff (p.L c) (Exists fun d => p.Rel c d) := by
  constructor
  . intro h
    let f : Vec q := fun i => Classical.choose (h i)
    exact Exists.intro f (p.solve.mpr (funext fun i => Classical.choose_spec (h i)))
  intro h i
  cases h
  rename_i d hd
  exact Exists.intro (d i) (congrFun (p.solve.mp hd) i)

theorem basis_mem (v : Vec q) : p.L (HSMul.hSMul (a q) v) := by
  intro i
  rw [mulVec_smul]
  exact Exists.intro _ rfl

theorem transpose_mem (v : Vec q) : p.L (p.T.transpose.mulVec v) := by
  intro i
  rw [mulVec_mulVec, show p.T * p.T.transpose = _ from p.T_gram, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact dvd_mul_right _ _

theorem integral (eq : q % 2 = 0) (h : p.L c) (g : p.L x) :
    Dvd.dvd (a q) (dotProduct c x) := by
  cases p.mem.mp h
  rename_i d hd
  cases p.mem.mp g
  rename_i y hy
  have e := p.balance hd hy
  refine cancel_two eq (Exists.intro (dotProduct d y - dotProduct c x) ?_)
  unfold b a at *
  linear_combination e

def Dual (z : Vec q) (t : Int) := forall x, p.L x -> Dvd.dvd (t*a q) (dotProduct z x)

theorem self_dual (eq : q % 2 = 0) (z : Vec q) {t : Int} (ht : 0 < t) :
    Iff (p.Dual z t) (Exists fun x => And (p.L x) (z = HSMul.hSMul t x)) := by
  constructor
  . intro h
    have div (i : Idx q) : Dvd.dvd t (z i) := by
      have e := h _ (p.basis_mem (Pi.single i 1))
      rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at e
      cases e
      rename_i w hw
      refine Exists.intro w (cancel p.apos ?_)
      rw [hw, mul_comm t (a q), mul_assoc]
    let x : Vec q := fun i => Classical.choose (div i)
    have he : z = HSMul.hSMul t x := funext fun i => Classical.choose_spec (div i)
    refine Exists.intro x (And.intro ?_ he)
    intro i
    have e := h _ (p.transpose_mem (Pi.single i 1))
    rw [he, smul_dotProduct, dotProduct_transpose_mulVec, single_dotProduct, one_mul,
      smul_eq_mul] at e
    cases e
    rename_i w hw
    exact Exists.intro w (cancel ht (hw.trans (mul_assoc _ _ _)))
  intro h y hy
  cases h
  rename_i x hx
  rw [hx.2]
  rw [smul_dotProduct, smul_eq_mul]
  exact mul_dvd_mul_left t (p.integral eq hx.1 hy)

end Pair
end NearMiss.Levels.Completion
