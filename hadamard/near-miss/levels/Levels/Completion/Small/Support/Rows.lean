module

public import Levels.Completion.Small.Support.Permute
import Mathlib.Tactic

/-! Each new row is covered by a certificate edge. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix
open Pattern Finset

variable {q : Nat} {p : Pair q} {z : Shape} {ys : Stage} {es : List Edge}

def bits (p : Pair q) (i : Idx q) (j : Nat) : Bool :=
  if h : j < 2*q then decide (Ne (p.U i (Fin.mk j h)) 0) else false

def Follows (p : Pair q) (z : Shape) : Prop :=
  forall i j : Idx q, i.val < z.size -> (support z i.val).testBit j.val = bits p i j.val

theorem entry_cases (p : Pair q) (i j : Idx q) :
    And (Or (p.U i j = 0) (Sign (p.U i j)))
      (if p.U i j = 0 then Sign (p.V i j) else p.V i j = 0) := by
  have a : Sign (p.V i j + p.U i j) := p.signs i (.inl j)
  have b : Sign (p.V i j - p.U i j) := p.signs i (.inr j)
  unfold Sign at *
  split <;> omega

theorem row_weight (p : Pair q) (i : Idx q) : wt (bits p i) (2*q) = q-1 := by
  have e : (wt (bits p i) (2*q) : Int) = dotProduct (p.U i) (p.U i) := by
    unfold wt
    rw [<- Fin.sum_univ_eq_sum_range, Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    rcases (entry_cases p i j).1 with h|h|h <;> simp [bits,j.isLt,h]
  rw [gram_dot.mp p.low,ite_eq_left rfl] at e
  unfold a at e
  omega

theorem row_overlap (p : Pair q) (i j : Idx q) (hne : Ne i j) {x : Nat}
    (hx : forall k : Idx q, x.testBit k.val = bits p j k.val) :
    Ne (overlap (bits p i) x (2*q) % 2) 1 := by
  have e : Dvd.dvd (2:Int) ((overlap (bits p i) x (2*q):Int) - dotProduct (p.U i) (p.U j)) := by
    unfold overlap dotProduct
    rw [<- Fin.sum_univ_eq_sum_range,Nat.cast_sum,<- sum_sub_distrib]
    apply dvd_sum
    intro k _
    rw [hx]
    rcases (entry_cases p i k).1 with u|u|u <;>
      rcases (entry_cases p j k).1 with v|v|v <;> simp [bits,k.isLt,u,v]
  rw [gram_dot.mp p.low,ite_eq_right hne] at e
  omega

theorem pick_row (h : valid q z ys es = true) (hp : Follows p z) :
    Exists fun e => And (Membership.mem es e) (And (e.ok (2*q) z ys = true)
      (Follows p (z.push e.x))) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  let i : Idx q := Fin.mk z.size h.1.1
  let f := bits p i
  have a := congrArg (fun t : Nat => t.testBit (point f (2*q))) h.1.2
  have w := weight_bit f (2*q)
  rw [row_weight] at w
  simp only [Nat.testBit_and,Nat.testBit_or,w,Bool.true_and,Bool.or_eq_true] at a
  rcases a with ho|he
  . cases Pattern.hit ho with | intro x hx =>
    cases List.getElem_of_mem hx.1 with | intro k hk =>
    cases hk with | intro hk ek =>
    have l : k < z.size := by simpa using hk
    let j : Idx q := Fin.mk k (by omega)
    have r : forall b : Idx q, x.testBit b.val = bits p j b.val := by
      intro b
      have eq : support z k = x := by simpa [support,l] using ek
      rw [<- eq]
      exact hp j b l
    have ne : Ne i j := fun e => by have := congrArg Fin.val e; simp [i,j] at this; omega
    have m := hx.2
    rw [odd_bit] at m
    exact False.elim (row_overlap p i j ne r (of_decide_eq_true m))
  cases Pattern.hit he with | intro e he =>
    have eq : e.x = point f (2*q) := by simpa [Nat.testBit_two_pow] using he.2
    refine Exists.intro e (And.intro he.1 (And.intro (List.all_eq_true.mp h.2 e he.1) ?_))
    intro j k hj
    simp only [Array.size_push] at hj
    by_cases l : j.val < z.size
    . simpa [support,Array.getElem?_push,l,ne_of_lt l] using hp j k l
    have ji : j = i := Fin.ext (by change j.val = z.size; omega)
    subst j
    rw [show support (z.push e.x) i.val = e.x by simp [support,i],eq]
    exact point_bit f k.isLt

end NearMiss.Levels.Completion.Small.Prefix
