module

public import Levels.Completion.Small.Support.Rows
import Mathlib.Tactic

/-! Induction over the stages of the support search. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix

variable {q : Nat} {p : Pair q} {z : Shape} {xs ys : Stage} {e : Edge}

def Done (q : Nat) (xs : Stage) : Prop :=
  forall z, Membership.mem xs z -> forall p : Pair q, Follows p z -> Goal p

theorem advance (h : e.ok (2*q) z ys = true) (hp : Follows p (z.push e.x)) :
    Exists fun r => Exists fun c => Exists fun y =>
      And (Membership.mem ys y) (Follows (permute p r c) y) := by
  simp only [Edge.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  cases permutation h.1.1.2 with | intro r hr =>
  cases permutation h.1.2 with | intro c hc =>
    let y := ys[e.dst]?.getD #[]
    have hy : Membership.mem ys y := by
      have a := h.1.1.1
      simp [y,a]
    refine Exists.intro r (Exists.intro c (Exists.intro y (And.intro hy ?_)))
    intro i j hi
    have a := List.all_eq_true.mp h.2 i.val (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    have b := List.all_eq_true.mp a.2 j.val (List.mem_range.mpr j.isLt)
    have l : (r i).val < (z.push e.x).size := by rw [hr,Array.size_push]; exact a.1
    have eq := hp (r i) (c j) l
    change (support y i.val).testBit j.val = _
    rw [beq_iff_eq.mp b,<- hr,<- hc,eq]
    by_cases h0 : p.U (r i) (c j) = 0 <;> simp [bits,permute,j.isLt,(c j).isLt,h0]

theorem move (h : e.ok (2*q) z ys = true) (hp : Follows p (z.push e.x))
    (hd : Done q ys) : Goal p := by
  cases advance h hp with | intro r hr =>
  cases hr with | intro c hc =>
  cases hc with | intro y hy =>
    exact perm_goal p r c (hd y hy.1 _ hy.2)

theorem step {inputs : List (Prod Shape (List Edge))}
    (rows : (inputs.map Prod.fst).toArray = xs) (ok : check q ys inputs = true)
    (hd : Done q ys) : Done q xs := by
  intro z hz p hp
  rw [<- rows, List.mem_toArray] at hz
  cases List.mem_map.mp hz with | intro t ht =>
  cases t with | mk z' es =>
    change And _ (z' = z) at ht
    have eq := ht.2
    subst z'
    have h : valid q z ys es = true := List.all_eq_true.mp ok _ ht.1
    cases pick_row h hp with | intro e he =>
      exact move he.2.1 he.2.2 hd

theorem start (h : Done q #[#[]]) (p : Pair q) : Goal p :=
  h #[] (by simp) p (by intro i j hi; simp at hi)

end NearMiss.Levels.Completion.Small.Prefix
