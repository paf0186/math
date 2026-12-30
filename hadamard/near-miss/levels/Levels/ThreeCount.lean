module

public import Levels.ThreeWing
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Count the patterns and nonzero terms used in the three-row argument. -/
@[expose] public section
namespace NearMiss.Levels.ThreeCut
open Cutoff Finset

variable {n : Nat} {X : Mat n} {i j k : Fin n} {R C : Finset (Fin n)}

theorem pattern_count (hx : IsSign X)
    (hij : rowDot X i j = 0) (hik : rowDot X i k = 0) (hjk : rowDot X j k = 0)
    {u v : Int} (hu : Or (u = 1) (u = -1)) (hv : Or (v = 1) (v = -1)) :
    4 * (univ.filter (fun c => And (X i c * X j c = u) (X i c * X k c = v))).card = n := by
  let f (c : Fin n) := 1 + u * (X i c * X j c) + v * (X i c * X k c) +
    (u*v) * (X j c * X k c)
  have hs : univ.sum f = (n:Int) := by
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,<- mul_sum]
    change _ + u * rowDot X i j + v * rowDot X i k + (u*v) * rowDot X j k = _
    simp [hij,hik,hjk]
  have hf (c : Fin n) : f c =
      if And (X i c * X j c = u) (X i c * X k c = v) then 4 else 0 := by
    unfold f
    rcases hu with a|a <;> rcases hv with b|b <;> rcases hx i c with x|x <;>
      rcases hx j c with y|y <;> rcases hx k c with z|z <;> rw [a,b,x,y,z] <;> decide
  simp only [hf,<- sum_filter,sum_const,nsmul_eq_mul] at hs
  omega

theorem nonzero_count (hx : IsSign X) (hn : 12 < n) (r : Cut X R) (s : Cut X.transpose C)
    (hi : Membership.mem R i) (z : Fin n -> Int)
    (hz : forall c, Membership.mem C c -> Or (z c = 0) (Or (z c = 4) (z c = -4)))
    (he : forall l, Not (Membership.mem R l) ->
      (C.sum fun d => X l d * z d) = 2 * defect X i l) :
    (C.filter (fun c => Ne (z c) 0)).card = 1 := by
  cases sparse hx hn r s hi z hz he with | intro c hc =>
  have hcard : (C.erase c).card = 2 := by rw [card_erase_of_mem hc.1,s.card]
  cases card_eq_two.mp hcard
  rename_i a h
  cases h
  rename_i b hab
  have ha : And (Ne a c) (Membership.mem C a) := mem_erase.mp (by simp [hab.2])
  have hb : And (Ne b c) (Membership.mem C b) := mem_erase.mp (by simp [hab.2])
  have hs (u : Int) (hu : Or (u = 1) (u = -1)) : z a + u * z b = 0 := by
    cases pattern hx.transpose hn (s.orth ha.2 hb.2 hab.1) (s.orth ha.2 hc.1 ha.1)
        (s.orth hb.2 hc.1 hb.1) hu (Or.inl (rfl : (1:Int) = 1)) r.card with
    | intro l hl =>
      have e := sum_erase_add _ (fun d => X l d * z d) hc.1
      rw [hab.2,sum_pair hab.1,he l hl.1,hc.2.2 l hl.1] at e
      have h : X l a * z a + X l b * z b = 0 := by omega
      have hsq : X l a * X l a = 1 := by rcases hx l a with h|h <;> simp [h]
      have hu' : X l a * X l b = u := hl.2.1
      have h' := congrArg (fun x => X l a * x) h
      simpa only [mul_add,<- mul_assoc,hsq,hu',one_mul,mul_zero] using h'
  have h1 := hs 1 (Or.inl rfl)
  have h2 := hs (-1) (Or.inr rfl)
  have za : z a = 0 := by omega
  have zb : z b = 0 := by omega
  have zc : Ne (z c) 0 := by have := hc.2.1; omega
  have ec : C = {c,a,b} := by rw [<- hab.2,insert_erase hc.1]
  rw [ec]
  simp [Finset.filter_insert, Finset.filter_singleton,za,zb,zc]

end NearMiss.Levels.ThreeCut
