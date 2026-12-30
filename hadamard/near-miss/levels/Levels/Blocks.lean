module

public import Levels.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int

/-! Counting on the active square, without choosing block representatives. -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
variable {n s : Nat} {X : Mat n} {i j k : Fin n}

theorem Regular.fiber (r : Regular X s) (h : Membership.mem (neighbors X i) j) :
    (active X).filter (fun l => neighbors X l = neighbors X i) = neighbors X j := by
  ext l
  rw [mem_filter]
  constructor
  . intro h1
    exact symN (by rw [h1.2]; exact h)
  . intro hl
    exact And.intro (subA X j hl) (r.blocks (symN hl) h)

theorem Regular.dvd_sum (r : Regular X s) (f : Fin n -> Int)
    (hd : forall c, Dvd.dvd (4:Int) (f c))
    (he : forall u c d, Membership.mem (neighbors X u) c ->
      Membership.mem (neighbors X u) d -> f c = f d) :
    Dvd.dvd (4 * (s:Int)) ((active X).sum f) := by
  rw [<- sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem (neighbors X) (s := active X)) f]
  apply Finset.dvd_sum
  intro t ht
  cases mem_image.mp ht with | intro c hc =>
    rw [<- hc.2]
    cases memA.mp hc.1 with | intro u hu =>
      rw [r.fiber hu,sum_congr rfl (g := fun _ => f c) (fun d hd => he u d c hd (symN hu)),
        sum_const,nsmul_eq_mul,r.degree _ (subA X c hu),mul_comm]
      exact mul_dvd_mul (dvd_refl _) (hd c)

/-- On active columns two rows in a common neighborhood agree up to a sign. -/
theorem Regular.proportional (r : Regular X s) (h : Membership.mem (neighbors X i) j)
    (g : Membership.mem (neighbors X i) k) (c d : Fin n)
    (hc : Membership.mem (active X.transpose) c) (hd : Membership.mem (active X.transpose) d) :
    X j c * X k c = X j d * X k d := by
  have e := r.twins h g
  have aux (u : Int) (hu : Or (u = 1) (u = -1))
      (he : dot X j k = u * ((active X.transpose).card:Int)) :
      forall l, Membership.mem (active X.transpose) l -> X j l * X k l = u := by
    have hz : (active X.transpose).sum (fun l => 1 - u * (X j l * X k l)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,<- mul_sum]
      change _ - u * dot X j k = _
      rw [he]
      rcases hu with h|h <;> rw [h] <;> ring
    have hn (l : Fin n) : 0 <= 1 - u * (X j l * X k l) := by
      rcases hu with a|a <;> rcases r.sign j l with b|b <;> rcases r.sign k l with t|t <;>
        rw [a,b,t] <;> decide
    intro l hl
    have ha := (sum_eq_zero_iff_of_nonneg (fun l _ => hn l)).mp hz l hl
    rcases hu with ha'|ha' <;> rw [ha'] at ha <;> rw [ha'] <;> omega
  rcases (abs_eq (Int.natCast_nonneg _)).mp e with a|a
  . have he := aux 1 (Or.inl rfl) (by rw [a,one_mul])
    exact (he _ hc).trans (he _ hd).symm
  . have he := aux (-1) (Or.inr rfl) (by rw [a,neg_one_mul])
    exact (he _ hc).trans (he _ hd).symm

theorem triangle_dvd (r : Regular X s) (t : Regular X.transpose s)
    (hi : Membership.mem (active X) i) (hj : Membership.mem (active X) j)
    (hk : Membership.mem (active X) k) :
    Dvd.dvd (4 * (s:Int)) (((active X).card:Int) + dot X i j + dot X i k + dot X j k) := by
  let f (l : Fin n) := 1 + X i l * X j l + X i l * X k l + X j l * X k l
  have hd (l : Fin n) : Dvd.dvd (4:Int) (f l) := by
    unfold f
    rcases r.sign i l with a|a <;> rcases r.sign j l with b|b <;> rcases r.sign k l with c|c <;>
      rw [a,b,c] <;> decide
  have he (u c d : Fin n) (h : Membership.mem (neighbors X.transpose u) c)
      (g : Membership.mem (neighbors X.transpose u) d) : f c = f d := by
    have p (a b : Fin n) (ha : Membership.mem (active X) a) (hb : Membership.mem (active X) b) :
        X a c * X b c = X a d * X b d := by
      have p' := t.proportional h g a b (by rwa [Matrix.transpose_transpose])
        (by rwa [Matrix.transpose_transpose])
      simp only [Matrix.transpose_apply] at p'
      rcases r.sign a c with x|x <;> rcases r.sign a d with y|y <;>
        rcases r.sign b c with z|z <;> rcases r.sign b d with w|w <;>
        rw [x,y,z,w] at p' <;> rw [x,y,z,w] <;> first | rfl | contradiction
    unfold f
    rw [p i j hi hj,p i k hi hk,p j k hj hk]
  have h := t.dvd_sum f hd he
  simp only [f,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at h
  rw [r.bal]
  exact h

theorem pair_dvd (r : Regular X s) (t : Regular X.transpose s)
    (hi : Membership.mem (active X) i) (hj : Membership.mem (active X) j) :
    Dvd.dvd (2 * (s:Int)) (((active X).card:Int) + dot X i j) := by
  have h := triangle_dvd r t hi hj hj
  rw [dot_eq X j j,proj_self r.sign,defect_self r.sign,<- r.bal] at h
  cases h with | intro a ha =>
    exact Dvd.intro a (by linarith)

end NearMiss.Levels
