module

public import Levels.Completion.Normal
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! An explicit completion from a signed product identity. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q n : Nat} {X : Mat n}

theorem exchange {c d : Vec q} (h : Signs (join c d)) : Signs (join d c) := by
  rintro (i|i)
  . have e : Sign (c i + d i) := h (.inl i)
    change Sign (d i + c i)
    rwa [add_comm]
  have e : Sign (c i - d i) := h (.inr i)
  change Sign (d i - c i)
  unfold Sign at *
  omega

namespace Pair
variable (p : Pair q)

def Ratios (s t : Mask q) := forall i j,
  (p.V * p.U) i j = if s i = t j then (p.U * p.V) i j else -(p.U * p.V) i j

theorem ratios_iff (s t : Mask q) :
    Iff (p.Ratios s t) (forall i, (p.pick s).Rel (p.U.transpose i)
      (if t i then p.V.transpose i else -p.V.transpose i)) := by
  have ev (i j) : p.V.mulVec (p.U.transpose i) j = (p.V * p.U) j i := rfl
  have eu (i j) : p.U.mulVec (p.V.transpose i) j = (p.U * p.V) j i := rfl
  have e (i j) : Iff
      ((p.V * p.U) j i = if s j = t i then (p.U * p.V) j i else -(p.U * p.V) j i)
      (p.V.mulVec (p.U.transpose i) j =
       -((twist s p.U).mulVec (if t i then p.V.transpose i else -p.V.transpose i) j)) := by
    rw [twist_vec,ev]
    cases h1 : s j <;> cases h2 : t i <;> simp [act,h1,mulVec_neg,eu]
  constructor
  . intro h i
    exact funext fun j => (e i j).mp (h j i)
  intro h j i
  exact (e i j).mpr (congrFun (h i) j)

theorem by_ratios {s t : Mask q} (h : p.Ratios s t) : (p.pick s).Complete := by
  let D : Sq q := Matrix.of fun i => if t i then p.V.transpose i else -p.V.transpose i
  apply (p.pick s).factors_iff.mpr
  refine Exists.intro p.U.transpose (Exists.intro D (And.intro p.dual.low ?_))
  intro i
  refine And.intro ?_ ((p.ratios_iff s t).mp h i)
  have he : Signs (join (p.U.transpose i) (p.V.transpose i)) := exchange (p.dual.signs i)
  change Signs (join (p.U.transpose i) (if t i then p.V.transpose i else -p.V.transpose i))
  split
  . exact he
  exact swap_signs he

theorem commuting (h : p.V * p.U = p.U * p.V) : p.Admits := by
  let s : Mask q := fun _ => false
  exact Exists.intro s (p.by_ratios (s := s) (t := s)
    (fun i j => by rw [ite_eq_left rfl,h]))

end Pair

theorem Normal.by_ratios (z : Normal X q) {s t : Mask q} (h : z.p.Ratios s t) :
    Extends X := z.transversal.mpr (Exists.intro s (z.p.by_ratios h))

namespace Six

def U : Sq 3 := !![0,-1,0,-1,0,0; -1,0,0,0,-1,0; 1,0,0,0,-1,0;
  0,0,-1,0,0,-1; 0,0,-1,0,0,1; 0,1,0,-1,0,0]

def V : Sq 3 := !![1,0,1,0,1,1; 0,1,1,1,0,-1; 0,-1,1,-1,0,-1;
  -1,-1,0,1,1,0; -1,1,0,-1,1,0; -1,0,1,0,-1,1]

def pair : Pair 3 where
  order := by decide
  U := U
  V := V
  signs := by unfold Signs Sign; decide +kernel
  low := gram_dot.mpr (by decide +kernel)
  high := gram_dot.mpr (by decide +kernel)

theorem order_twelve : Exists fun X : Mat 12 => And (IsSign X)
    (And (Perfect X) (And (Perfect X.transpose) (Extends X))) := by
  let e : Labels 3 12 := standard 3
  have h := pair.both_perfect e e
  have comm : pair.V * pair.U = pair.U * pair.V := by
    apply Matrix.ext
    change forall i j, (V * U) i j = (U * V) i j
    decide +kernel
  exact Exists.intro (pair.square e e) (And.intro h.1 (And.intro h.2.1
    (And.intro h.2.2 ((pair.choice_iff e e).mpr (pair.commuting comm)))))

end Six
end NearMiss.Levels.Completion
