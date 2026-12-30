module

public import Levels.Completion.Lattice
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! The dual in the ambient real space, with the product scaled by 1/a. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Pair
open Matrix Finset

variable {q : Nat} (p : Pair q)

def realDual (v : Idx q -> Real) : Prop :=
  forall x, p.L x -> Exists fun z : Int =>
    dotProduct v (fun i => (x i : Real)) / (a q : Real) = z

theorem real_self_dual (eq : q % 2 = 0) (v : Idx q -> Real) :
    Iff (p.realDual v) (Exists fun y => And (p.L y) (forall i, v i = (y i : Real))) := by
  have ha : Ne (a q : Real) 0 := ne_of_gt (by exact_mod_cast p.apos)
  have cast (y x : Vec q) :
      dotProduct (fun i => (y i : Real)) (fun i => (x i : Real)) =
      ((dotProduct y x : Int) : Real) := by
    simp [dotProduct]
  constructor
  . intro hv
    have integer (i : Idx q) : Exists fun z : Int => v i = (z : Real) := by
      cases hv _ (p.basis_mem (Pi.single i 1))
      rename_i z hz
      have e : (fun j => ((HSMul.hSMul (a q) (Pi.single i 1 : Vec q) j : Int) : Real)) =
          Pi.single i (a q : Real) := by
        funext j
        by_cases h : j = i <;> simp [h]
      rw [e,dotProduct_single,div_eq_iff ha] at hz
      exact Exists.intro z ((mul_left_inj' ha).mp hz)
    choose y hy using integer
    refine Exists.intro y (And.intro ?_ hy)
    have h : p.Dual y 1 := by
      intro x hx
      cases hv _ hx
      rename_i z hz
      rw [funext hy,cast,div_eq_iff ha,mul_comm (z : Real) (a q : Real)] at hz
      rw [one_mul]
      exact Exists.intro z (by exact_mod_cast hz)
    have hmem := (p.self_dual eq y (by decide : (0:Int) < 1)).mp h
    cases hmem
    rename_i w hw
    have he := hw.2
    have hw1 := hw.1
    rw [he,one_smul]; exact hw1
  intro h x hx
  cases h
  rename_i y h
  have he := h.2
  have hy := h.1
  cases p.integral eq hy hx
  rename_i z hz
  refine Exists.intro z ?_
  rw [funext he,cast,hz,Int.cast_mul,div_eq_iff ha,mul_comm (z : Real) (a q : Real)]

end NearMiss.Levels.Completion.Pair
