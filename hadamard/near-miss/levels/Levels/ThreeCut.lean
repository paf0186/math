module

public import Levels.Boundary
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The minimum energy allowed by a three-element parity class. -/
@[expose] public section
namespace NearMiss.Levels.ThreeCut
open Cutoff Finset

variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)}
  {i j k c p q : Fin n}

structure Cut (X : Mat n) (R : Finset (Fin n)) : Prop where
  card : R.card = 3
  entries : forall i j, |defect X i j| = base R i j

theorem of_partition (hx : IsSign X) (hr : Partition X R) (h : R.card = 3)
    (he : E X = 24*((n:Int)-3)) : Cut X R := by
  let f (a b : Fin n) := defect X a b ^ 2 - base R a b ^ 2
  have pos (a b : Fin n) : 0 <= f a b := by
    have hd := hr.dots a b
    have hb : Or (base R a b = 0) (base R a b = 2) := by unfold base; split <;> simp
    unfold f
    rcases hb with hb|hb
    . rw [hb]; simpa using sq_nonneg (defect X a b)
    have h' : Or (defect X a b <= -2) (2 <= defect X a b) := by omega
    rw [hb]; rcases h' with h'|h' <;> nlinarith
  have hz : (univ.sum fun a => univ.sum (f a)) = 0 := by
    simp only [f,sum_sub_distrib,<- E_defect hx,cut_mass,he,h]
    push_cast
    ring
  refine Cut.mk h ?_
  intro a b
  have h1 := (sum_eq_zero_iff_of_nonneg (fun a _ =>
    sum_nonneg (s := univ) (fun b _ => pos a b))).mp hz a (mem_univ a)
  have h2 := (sum_eq_zero_iff_of_nonneg (fun b _ => pos a b)).mp h1 b (mem_univ b)
  unfold f at h2
  rw [<- sq_abs] at h2
  have ha := abs_nonneg (defect X a b)
  have hb : 0 <= base R a b := by unfold base; split <;> decide
  nlinarith

theorem Cut.inside (r : Cut X R) (hi : Membership.mem R i) (hj : Membership.mem R j) :
    defect X i j = 0 := by
  apply abs_eq_zero.mp
  simp [r.entries,base,hi,hj]

theorem Cut.outside (r : Cut X R) (hi : Not (Membership.mem R i))
    (hj : Not (Membership.mem R j)) : defect X i j = 0 := by
  apply abs_eq_zero.mp
  simp [r.entries,base,hi,hj]

theorem Cut.across (r : Cut X R) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) :
    Or (defect X i j = 2) (defect X i j = -2) := by
  apply (abs_eq (by decide : (0:Int) <= 2)).mp
  simp [r.entries,base,hi,hj]

theorem Cut.card_large (r : Cut X R) : ((compl R).card:Int) = (n:Int)-3 := by
  have := card_add_card_compl R
  rw [Fintype.card_fin,r.card] at this
  omega

theorem Cut.orth (r : Cut X R) (hi : Membership.mem R i) (hj : Membership.mem R j)
    (hne : Ne i j) : rowDot X i j = 0 := by
  simpa [defect_eq,hne] using r.inside hi hj

theorem pattern (hx : IsSign X) (hn : 12 < n)
    (hij : rowDot X i j = 0) (hik : rowDot X i k = 0) (hjk : rowDot X j k = 0)
    {u v : Int} (hu : Or (u = 1) (u = -1)) (hv : Or (v = 1) (v = -1))
    (hc : C.card = 3) :
    Exists fun c => And (Not (Membership.mem C c))
      (And (X i c * X j c = u) (X i c * X k c = v)) := by
  let f (c : Fin n) := 1 + u * (X i c * X j c) + v * (X i c * X k c) +
    (u*v) * (X j c * X k c)
  have hs : univ.sum f = (n:Int) := by
    simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,<- mul_sum]
    change _ + u * rowDot X i j + v * rowDot X i k + (u*v) * rowDot X j k = _
    simp [hij,hik,hjk]
  have hf (c : Fin n) : Or (f c = 0)
      (And (f c = 4) (And (X i c * X j c = u) (X i c * X k c = v))) := by
    unfold f
    rcases hu with a|a <;> rcases hv with b|b <;> rcases hx i c with x|x <;>
      rcases hx j c with y|y <;> rcases hx k c with z|z <;> rw [a,b,x,y,z] <;> decide
  by_contra he
  have hh' : C.sum f = univ.sum f := by
    apply sum_subset (subset_univ _)
    intro c _ h
    rcases hf c with h0|h4
    . exact h0
    exact False.elim (he (Exists.intro c (And.intro h h4.2)))
  have h : C.sum f <= C.sum (fun _ => (4:Int)) := by
    apply sum_le_sum
    intro c _
    change f c <= 4
    rcases hf c with h|h
    . rw [h]; decide
    exact le_of_eq h.1
  rw [hh',hs,sum_const,nsmul_eq_mul] at h
  omega

theorem ax (r : Cut X R) (s : Cut X.transpose C)
    (hi : Not (Membership.mem R i)) (hc : Not (Membership.mem C c)) :
    (R.sum fun j => defect X j i * X j c) =
      C.sum fun k => X i k * defect X.transpose k c := by
  have h := congrFun (congrFun (intertwine X) i) c
  rw [Matrix.mul_apply,Matrix.mul_apply,<- sum_add_sum_compl R,
    <- sum_add_sum_compl C (fun k => X i k * defect X.transpose k c),
    sum_eq_zero (s := compl R) (fun j hj => by
      rw [r.outside hi (mem_compl.mp hj),zero_mul]),
    sum_eq_zero (s := compl C) (fun k hk => by
      rw [s.outside (mem_compl.mp hk) hc,mul_zero]),add_zero,add_zero] at h
  rw [<- h]
  exact sum_congr rfl fun j _ => by rw [defect_comm]

end NearMiss.Levels.ThreeCut
