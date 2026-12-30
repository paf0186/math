module

public import Levels.Completion.Normal
public import Levels.Completion.Small.Transfer
import Mathlib.Tactic

/-! Keep any prescribed orthogonal subset of the matching input. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small
open Cutoff

theorem selected {n q : Nat} {X : Mat n} (z : Normal X q)
    (all : forall s : Mask q, (z.p.pick s).Complete)
    (F : Fin n -> Prop) (hf : forall i j, F i -> F j -> Ne i j -> rowDot X i j = 0) :
    Exists fun H => And (IsHadamard H) (forall i, F i -> H i = X i) := by
  classical
  let s : Mask q := fun i => if F (z.r (.inl i)) then false else true
  have subset (j : Fin n) (hj : F j) :
      Exists fun i => j = z.r (shuffle s (.inl i)) := by
    cases z.r.surjective j with | intro k hk =>
    subst j
    cases k with
    | inl i => exact Exists.intro i (by simp [s,shuffle,hj])
    | inr i =>
      have hn : Not (F (z.r (.inl i))) := by
        intro hi
        have ne : Ne (z.r (.inl i)) (z.r (.inr i)) := z.r.injective.ne (by simp)
        have e := z.p.square_realizes z.r z.c (.inl i) (.inr i)
        rw [<- z.form,defect_eq,ite_eq_right ne,sub_zero,signed_dot,hf _ _ hi hj ne] at e
        simp [mate] at e
      exact Exists.intro i (by simp [s,shuffle,hn])
  cases all s with | intro f a =>
    let R := (shuffle s).trans z.r
    let H := label R z.c (Sum.elim (z.p.pick s).keep f)
    have hh : IsHadamard H := (z.p.pick s).fill a.1 a.2 R z.c
    refine Exists.intro _ (And.intro (sign_hadamard z.u z.v hh) ?_)
    intro j hj
    cases subset j hj with | intro i he =>
    have eq : H j = signed X z.u z.v j := by
      funext l
      rw [he,z.form,<- z.c.apply_symm_apply l,Pair.square,label_apply,z.p.picked]
      exact label_apply R z.c (Sum.elim (z.p.pick s).keep f) (.inl i) _
    funext l
    have e := congrFun eq l
    by_cases h : z.u j = z.v l <;> simp [signed,h] at e <;> simp [signed,h,e]

end NearMiss.Levels.Completion.Small
