module

public import Levels.Completion.Small.Support.Check
import Mathlib.Tactic

/-! Relabellings of the rows and columns of a complementary pair. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix
open Finset

variable {q : Nat} {X : Sq q}

def Goal (p : Pair q) := if q = 6 then p.Admits else forall s, (p.pick s).Complete

theorem perm_gram {k : Int} (h : Gram X k) (r c : Equiv.Perm (Idx q)) :
    Gram (X.submatrix r c) k := by
  apply gram_dot.mpr
  intro i j
  exact (Equiv.sum_comp c (fun l => X (r i) l * X (r j) l)).trans
    ((gram_dot.mp h (r i) (r j)).trans (by simp [r.injective.eq_iff]))

def permute (p : Pair q) (r c : Equiv.Perm (Idx q)) : Pair q where
  order := p.order
  U := p.U.submatrix r c
  V := p.V.submatrix r c
  low := perm_gram p.low r c
  high := perm_gram p.high r c
  signs := by
    intro i j
    cases j with
    | inl j => exact p.signs (r i) (.inl (c j))
    | inr j => exact p.signs (r i) (.inr (c j))

theorem perm_complete (p : Pair q) (r c : Equiv.Perm (Idx q)) (s : Mask q)
    (h : ((permute p r c).pick s).Complete) :
    (p.pick (fun i => s (r.symm i))).Complete := by
  cases h with | intro f hf =>
  let w := Equiv.sumCongr c c
  let y := p.pick (fun i => s (r.symm i))
  have e (i : Idx q) (j : Both q) :
      y.keep (r i) (w j) = ((permute p r c).pick s).keep i j := by
    cases j <;> cases a : s i <;>
      simp [y,Pair.keep,w,Pair.pick,join,permute,twist,a]
  refine Exists.intro (fun i j => f i (w.symm j)) (And.intro ?_ ?_)
  . intro i
    refine And.intro (fun j => (hf.1 i).1 _) ?_
    intro j
    rw [<- r.apply_symm_apply j]
    change dotProduct (y.keep (r (r.symm j))) (fun k => f i (w.symm k)) = 0
    rw [dotProduct,<- w.sum_comp]
    simp only [e,Equiv.symm_apply_apply]
    exact (hf.1 i).2 (r.symm j)
  intro i j hij
  exact (w.symm.sum_comp (fun l => f i l * f j l)).trans (hf.2 i j hij)

theorem perm_goal (p : Pair q) (r c : Equiv.Perm (Idx q))
    (h : Goal (permute p r c)) : Goal p := by
  unfold Goal at *
  split at h
  next a =>
    rw [ite_eq_left a]
    cases h with | intro s hs =>
      exact Exists.intro _ (perm_complete p r c s hs)
  next a =>
    rw [ite_eq_right a]
    intro s
    simpa using perm_complete p r c (fun i => s (r i)) (h _)

theorem permutation {a b : Nat} (h : bij (2*q) a b = true) :
    Exists fun r : Equiv.Perm (Idx q) => forall i, (r i).val = idx a i.val := by
  have v (i : Idx q) : And (idx a i.val < 2*q) (idx b (idx a i.val) = i.val) := by
    simpa using List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  let f : Idx q -> Idx q := fun i => Fin.mk (idx a i.val) (v i).1
  have inj : Function.Injective f := by
    intro i j e
    have t : idx a i.val = idx a j.val := congrArg Fin.val e
    exact Fin.ext ((v i).2.symm.trans ((congrArg (idx b) t).trans (v j).2))
  exact Exists.intro (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)) (fun i => rfl)

end NearMiss.Levels.Completion.Small.Prefix
