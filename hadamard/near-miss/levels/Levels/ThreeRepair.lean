module

public import Levels.ThreeWing
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A change of one entry reaches the strict two-entry level. -/
@[expose] public section
namespace NearMiss.Levels.ThreeCut
open Cutoff Finset
variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)} {i c : Fin n}

theorem half (s : Cut X.transpose C) (i : Fin n) :
    2 * C.sum (score X i) = univ.sum (score X i) := by
  let f (j k : Fin n) := X i j * (X i k * defect X.transpose k j)
  have expr (j : Fin n) : score X i j = univ.sum (f j) := by
    rw [score,intertwine,Matrix.mul_apply,mul_sum]
  have sym (j k : Fin n) : f j k = f k j := by
    unfold f
    rw [defect_comm]
    ring
  have ca (j : Fin n) (hj : Membership.mem C j) :
      score X i j = (compl C).sum (f j) := by
    rw [expr,<- sum_add_sum_compl C,sum_eq_zero (s := C) (fun k hk => by
      simp [s.inside hk hj]),zero_add]
  have cb (k : Fin n) (hk : Membership.mem (compl C) k) :
      score X i k = C.sum (fun j => f j k) := by
    rw [expr,<- sum_add_sum_compl C,sum_eq_zero (s := compl C) (fun j hj => by
      simp [s.outside (mem_compl.mp hj) (mem_compl.mp hk)]),add_zero]
    exact sum_congr rfl fun j _ => sym k j
  rw [<- sum_add_sum_compl C, two_mul]
  congr 1
  rw [sum_congr rfl ca,sum_congr rfl cb,sum_comm]

theorem first (hx : IsSign X) (r : Cut X R) (hi : Membership.mem R i) :
    univ.sum (score X i) = 4*((n:Int)-3) := by
  have one (l : Fin n) (hl : Membership.mem (compl R) l) :
      defect X i l ^ 2 = 4 := by
    rcases r.across hi (mem_compl.mp hl) with h|h <;> rw [h] <;> decide
  rw [score_first hx,<- sum_add_sum_compl R,sum_eq_zero (s := R) (fun j hj => by
    simp [r.inside hi hj]),zero_add,sum_congr rfl one,sum_const,nsmul_eq_mul,r.card_large,mul_comm]

theorem cap (hx : IsSign X) (r : Cut X R) (hi : Membership.mem R i) (c : Fin n) :
    |score X i c| <= 2*((n:Int)-3) := by
  have h := abs_score_le hx.transpose c i
  rw [score_transpose, Matrix.transpose_transpose] at h
  have one (l : Fin n) (hl : Membership.mem (compl R) l) :
      |defect X i l| = 2 := by simp [r.entries,base,hi,mem_compl.mp hl]
  rw [<- sum_add_sum_compl R,sum_eq_zero (s := R) (fun j hj => by
    simp [r.inside hi hj]),zero_add,sum_congr rfl one,sum_const,nsmul_eq_mul,r.card_large,
    mul_comm] at h
  exact h

theorem full (hx : IsSign X) (r : Cut X R) (hi : Membership.mem R i) {z : Int}
    (hz : Or (z = 4) (z = -4))
    (he : forall l, Not (Membership.mem R l) -> X l c * z = 2 * defect X i l) :
    |score X i c| = 2*((n:Int)-3) := by
  have one (l : Fin n) (hl : Membership.mem (compl R) l) :
      2 * (defect X i l * X l c) = z := by
    have e := he l (mem_compl.mp hl)
    rcases hx l c with a|a <;> rw [a] at e <;> rw [a] <;> omega
  have h : 2 * ((defect X * X) i c) = ((n:Int)-3) * z := by
    rw [Matrix.mul_apply,<- sum_add_sum_compl R,sum_eq_zero (s := R) (fun j hj => by
      rw [r.inside hi hj, zero_mul]),zero_add,mul_sum,sum_congr rfl one,sum_const,nsmul_eq_mul,
      r.card_large]
  have hn := r.card_large
  rw [score,abs_mul]
  have a : |X i c| = 1 := by rcases hx i c with a|a <;> simp [a]
  rw [a,one_mul,abs_eq (by omega : 0 <= 2*((n:Int)-3))]
  rcases hz with h'|h' <;> rw [h'] at h <;> omega

theorem positive (hx : IsSign X) (r : Cut X R) (s : Cut X.transpose C)
    (hi : Membership.mem R i) (hc : Membership.mem C c)
    (he : |score X i c| = 2*((n:Int)-3)) :
    Exists fun a => And (Membership.mem C a) (score X i a = 2*((n:Int)-3)) := by
  by_contra h
  have lt (a : Fin n) (ha : Membership.mem C a) : score X i a < 2*((n:Int)-3) := by
    have hu := (abs_le.mp (cap hx r hi a)).2
    exact lt_of_le_of_ne hu (fun eq => h (Exists.intro a (And.intro ha eq)))
  have hn := r.card_large
  have hneg := ((abs_eq (by omega : 0 <= 2*((n:Int)-3))).mp he).resolve_left
    (ne_of_lt (lt c hc))
  have hsum := half s i
  rw [first hx r hi,<- add_sum_erase _ _ hc] at hsum
  have ub : (C.erase c).sum (score X i) <= (C.erase c).sum (fun _ => 2*((n:Int)-3)-1) :=
    sum_le_sum fun a ha => by have := lt a (mem_erase.mp ha).2; omega
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hc,s.card] at ub
  norm_num at ub
  linarith only [hneg,hsum,ub]

theorem step (hx : IsSign X) (hn : 12 < n)
    (r : Cut X R) (s : Cut X.transpose C) :
    Exists fun a => Exists fun b => And (Membership.mem R a)
      (And (Membership.mem C b) (score X a b = 2*((n:Int)-3))) := by
  cases card_eq_three.mp r.card
  rename_i a h
  cases h
  rename_i b h
  cases h
  rename_i d h
  have ha : Membership.mem R a := by simp [h.2.2.2]
  have hb : Membership.mem R b := by simp [h.2.2.2]
  have hd : Membership.mem R d := by simp [h.2.2.2]
  have pat {u v : Int} (hu : Or (u = 1) (u = -1)) (hv : Or (v = 1) (v = -1)) :=
    pattern hx hn (r.orth ha hb h.1) (r.orth ha hd h.2.1) (r.orth hb hd h.2.2.1) hu hv s.card
  cases pat (Or.inl rfl) (Or.inl rfl) with | intro p hp =>
    cases pat (Or.inr rfl) (Or.inr rfl) with | intro q hq =>
      have eff := effect hx r s h.1 h.2.1 h.2.2.1 h.2.2.2 hp.1 hq.1 hp.2.1 hp.2.2 hq.2.1 hq.2.2
      cases sparse hx hn r s ha (coeff X a p q)
          (fun _ hc => coefficients hx s hp.1 hq.1 hc a) eff with | intro c hc =>
        cases positive hx r s ha hc.1 (full hx r ha hc.2.1 hc.2.2) with | intro j hj =>
          exact Exists.intro a (Exists.intro j (And.intro ha hj))

theorem three_by_three (hx : IsSign X) (hn : 12 < n) (h4 : Dvd.dvd 4 n)
    (hr : Partition X R) (hc : Partition X.transpose C)
    (mr : R.card = 3) (mc : C.card = 3) (he : E X = 24*((n:Int)-3)) :
    And (atDistance X 3)
      (Exists fun i => Exists fun j => And (Membership.mem R i)
        (And (Membership.mem C j) (E (Cutoff.flip X i j) = 16*((n:Int)-2)))) := by
  have r := of_partition hx hr mr he
  have s := of_partition hx.transpose hc mc ((E_transpose hx).trans he)
  cases step hx hn r s with | intro a ha =>
    cases ha with | intro b hb =>
      have e : E (Cutoff.flip X a b) = 16*((n:Int)-2) := by
        rw [mark_flip X hx,he,hb.2.2]; ring
      exact And.intro ((recognize_three hx (by omega) h4 (by omega)).mpr
        (Exists.intro a (Exists.intro b (Or.inl (by omega)))))
        (Exists.intro a (Exists.intro b (And.intro hb.1 (And.intro hb.2.1 e))))

end NearMiss.Levels.ThreeCut
