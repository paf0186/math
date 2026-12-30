module

public import Levels.Completion.Odd.Check
import Mathlib.Tactic.Ring

/-! Each accepted pattern bounds every choice in it and in its negative. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Odd
open Pattern Matrix Finset
variable {r : Nat} {s b : Mask 9} {p : Pair 9} {k : Nat}

theorem same (h : Check p.U p.V r)
    (hn : forall i : I, (care r).testBit i = true -> s i = b i) (j : I) :
    Dvd.dvd 16 (p.V.transpose.mulVec (act s (vec r)) j -
      p.V.transpose.mulVec (act b (vec r)) j) := by
  unfold Matrix.mulVec dotProduct
  rw [<- sum_sub_distrib]
  apply dvd_sum
  intro i _
  rw [<- mul_sub]
  apply dvd_mul_of_dvd_right
  cases eq : (care r).testBit i
  . have := h.1 i eq
    cases hs : s i <;> cases hb : b i <;> simp only [act,hs,hb,ite_true,
      Bool.false_eq_true, ite_false] <;> omega
  rw [show act s (vec r) i = act b (vec r) i by simp only [act,hn i eq]]
  simp

theorem sound (h : Check p.U p.V r)
    (hn : Or (forall i : I, (care r).testBit i = true -> s i = mask r i)
      (forall i : I, (care r).testBit i = true -> s i = !(mask r i)))
    (hk : (p.pick s).Adds k) : k <= 10 := by
  let t := p.U.transpose.mulVec (vec r)
  let w := word p.U p.V r
  have ht (i) : Dvd.dvd 8 (t i) := Int.dvd_of_emod_eq_zero (h.2.1 i)
  have ho : Dvd.dvd 16 (univ.sum t - 8) := by
    have : univ.sum t % 16 = 8 := h.2.2.1
    omega
  have hw (i) : Dvd.dvd 16
      (w i - (t i - p.V.transpose.mulVec (act (mask r) (vec r)) i)) := by
    unfold w t word small
    omega
  have smallw : dotProduct w w <= 80 := h.2.2.2
  rcases hn with hn|hn
  . have e : (p.pick s).Residue (act s (vec r)) w := by
      apply p.residue_pick s (vec r) w ht ho
      intro i
      have d := same h hn i
      have := hw i
      change Dvd.dvd 16 (w i - (t i - p.V.transpose.mulVec (act s (vec r)) i))
      omega
    have g := (p.pick s).residue_bound hk e
    change (k:Int)*8 <= dotProduct w w at g
    omega
  have e : (p.pick s).Residue (act s (vec r)) (-w) := by
    apply p.residue_pick s (vec r) (-w) ht ho
    intro i
    have d := same h (b := fun j => !(mask r j)) hn i
    have neg : act (fun j => !(mask r j)) (vec r) = -act (mask r) (vec r) := by
      funext j
      cases hm : mask r j <;> simp [act,hm]
    rw [neg,mulVec_neg,Pi.neg_apply] at d
    have := hw i
    have d8 := ht i
    change Dvd.dvd 16 (-w i - (t i - p.V.transpose.mulVec (act s (vec r)) i))
    omega
  have g := (p.pick s).residue_bound hk e
  rw [neg_dotProduct_neg] at g
  change (k:Int)*8 <= dotProduct w w at g
  omega

theorem limit (batches : List (List Nat))
    (hc : table (table support) batches = 2^(2^18)-1)
    (hv : batches.all (fun rs => rs.all (fun t => decide (Check p.U p.V t))) = true)
    (hk : (p.pick s).Adds k) : k <= 10 := by
  let z : Nat -> Bool := fun i => if h : i < 18 then s (Fin.mk i h) else false
  have zi (i : I) : z i.val = s i := by simp [z,show i.val < 18 from i.isLt]
  cases covers (n := 18) hc z
  rename_i rs hrs
  cases hit hrs.2
  rename_i t ht
  have g := List.all_eq_true.mp hv rs hrs.1
  have check := of_decide_eq_true (List.all_eq_true.mp g t ht.1)
  apply sound check _ hk
  have h := ht.2
  rw [support,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  . exact Or.inl (fun i hi => (zi i).symm.trans (inside z _ _ _ h i i.isLt hi))
  refine Or.inr (fun i hi => (zi i).symm.trans ?_)
  have e := inside z _ _ _ h i i.isLt hi
  simpa [Nat.testBit_xor,hi,mask] using e

end NearMiss.Levels.Completion.Odd
