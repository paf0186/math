module

public import Levels.Completion.Choice
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-! When a change of several choices preserves the same unit vector. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {q : Nat} {x y : Vec q}

def turn (J : Finset (Idx q)) : Mask q := fun i => decide (Membership.mem J i)

def Independent (U : Sq q) (J : Finset (Idx q)) (m : Nat) : Prop :=
  forall z : Vec q, (forall j, Dvd.dvd (m:Int) (J.sum fun i => U i j * z i)) ->
    forall i, Membership.mem J i -> Dvd.dvd (m:Int) (z i)

theorem lift_independence {U : Sq q} {J : Finset (Idx q)} {m : Nat}
    (hm : 0 < m) (hp : forall p : Nat, p.Prime -> Dvd.dvd p m -> Independent U J p) :
    Independent U J m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : m = 1
    . subst m
      intro z _ i _
      simp
    cases Nat.exists_prime_and_dvd he
    rename_i r hr
    cases hr.2
    rename_i l hl
    subst m
    have hr2 := hr.1.two_le
    have hlp : 0 < l := Nat.pos_of_mul_pos_left hm
    have hlt : l < r*l := by nlinarith
    have reci := ih l hlt hlp (fun p ht hd => hp p ht (dvd_mul_of_dvd_right hd _))
    intro z hz i hi
    have hdiv (j) : Dvd.dvd (r:Int) (J.sum fun i => U i j * z i) := by
      apply dvd_trans _ (hz j)
      rw [Nat.cast_mul]
      exact dvd_mul_right _ _
    have h1 := hp r hr.1 (dvd_mul_right _ _) z hdiv
    let t : Vec q := fun k => z k / (r:Int)
    have h2 (k) (hk : Membership.mem J k) : (r:Int)*t k = z k :=
      Int.mul_ediv_cancel' (h1 k hk)
    have hd (j) : Dvd.dvd (l:Int) (J.sum fun i => U i j * t i) := by
      have hsum : (r:Int)*(J.sum fun i => U i j * t i) = J.sum fun i => U i j * z i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        rw [mul_left_comm,h2 k hk]
      cases hz j
      rename_i w hw
      rw [Nat.cast_mul,mul_assoc] at hw
      exact Exists.intro w (cancel (by omega : (0:Int) < r) (hsum.trans hw))
    rw [Nat.cast_mul,<- h2 i hi]
    exact mul_dvd_mul_left _ (reci t hd i hi)

theorem ternary (h : Signs (join x y)) (i : Idx q) :
    And (Or (x i = 0) (Sign (x i))) (Or (y i = 0) (Sign (y i))) := by
  have h1 : Sign (x i + y i) := h (.inl i)
  have h2 : Sign (x i - y i) := h (.inr i)
  unfold Sign at *
  omega

namespace Pair
variable (p : Pair q) {c : Vec q}

theorem joint (eq : q % 2 = 0) (h : p.UnitLine c) (J : Finset (Idx q)) :
    Iff ((p.pick (turn J)).UnitLine c)
      (forall j, Dvd.dvd (a q) (J.sum fun i => p.U i j * dotProduct (p.V i) c)) := by
  have old (j) : Dvd.dvd (a q) (univ.sum fun i => p.U i j * dotProduct (p.V i) c) := by
    have he := h.1 j
    unfold T at he
    rw [neg_mulVec,Pi.neg_apply,dvd_neg,<- mulVec_mulVec] at he
    exact he
  have diff (j) : (univ.sum fun i => p.U i j *
      (if turn J i then -dotProduct (p.V i) c else dotProduct (p.V i) c)) =
      (univ.sum fun i => p.U i j * dotProduct (p.V i) c) -
        2 * (J.sum fun i => p.U i j * dotProduct (p.V i) c) := by
    rw [mul_sum,<- sum_ite_mem_eq J (fun i => 2 * (p.U i j * dotProduct (p.V i) c)),<- sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : Membership.mem J i <;> simp [turn,hi]
    ring
  unfold UnitLine
  rw [p.test,and_iff_left h.2]
  apply forall_congr'
  intro j
  rw [diff]
  constructor
  . intro h'
    apply cancel_two eq
    simpa only [sub_sub_cancel] using dvd_sub (old j) h'
  intro h'
  exact dvd_sub (old j) (dvd_mul_of_dvd_right h' _)

theorem one (eq : q % 2 = 0) (h : p.UnitLine c) (i : Idx q) :
    Iff ((p.pick (turn {i})).UnitLine c) (Dvd.dvd (a q) (dotProduct (p.V i) c)) := by
  rw [p.joint eq h]
  simp only [sum_singleton]
  constructor
  . intro g
    have hu : Exists fun j => Ne (p.U i j) 0 := by
      by_contra! he
      have ht := (gram_dot.mp p.low i i).trans (ite_eq_left rfl)
      have h0 : p.U i = 0 := funext he
      rw [h0,zero_dotProduct] at ht
      exact (ne_of_gt p.apos) ht.symm
    cases hu
    rename_i j hj
    rcases ((ternary (p.signs i) j).2.resolve_left hj) with e|e <;>
      simpa [e] using g j
  exact fun g j => dvd_mul_of_dvd_right g _

theorem one_values (eq : q % 2 = 0) (h : p.UnitLine c) (i : Idx q) :
    Iff ((p.pick (turn {i})).UnitLine c)
      (Or (dotProduct (p.V i) c = 0)
        (Or (dotProduct (p.V i) c = a q) (dotProduct (p.V i) c = -a q))) := by
  rw [p.one eq h]
  cases p.mem.mp h.1
  rename_i d hd
  have hs := p.unit_sign eq hd h.2
  have bounds (j) : And (-(c j * c j) <= p.V i j * c j) (p.V i j * c j <= c j * c j) := by
    rcases (ternary hs j).1 with t|t|t <;> rcases (ternary (p.signs i) j).1 with s|s|s <;>
      rw [t,s] <;> decide
  have low : -dotProduct c c <= dotProduct (p.V i) c := by
    unfold dotProduct
    rw [<- sum_neg_distrib]
    exact sum_le_sum fun j _ => (bounds j).1
  have high : dotProduct (p.V i) c <= dotProduct c c := sum_le_sum fun j _ => (bounds j).2
  rw [h.2] at low high
  constructor
  . intro e
    cases e
    rename_i k hk
    have ha := p.apos
    have hk1 : -1 <= k := by nlinarith
    have hk2 : k <= 1 := by nlinarith
    interval_cases k <;> simp [hk]
  rintro (e|e|e) <;> rw [e] <;> simp only [dvd_neg,dvd_refl,dvd_zero]

theorem joint_iff_one (eq : q % 2 = 0) (h : p.UnitLine c) (J : Finset (Idx q))
    (hi : forall l : Nat, l.Prime -> Dvd.dvd l (q-1) -> Independent p.U J l) :
    Iff ((p.pick (turn J)).UnitLine c)
      (forall i, Membership.mem J i -> (p.pick (turn {i})).UnitLine c) := by
  rw [p.joint eq h]
  have hq := p.order
  have indep := lift_independence (by omega : 0 < q-1) hi
  have cast : ((q-1:Nat):Int) = a q := by unfold a; omega
  unfold Independent at indep
  rw [cast] at indep
  constructor
  . intro e i hi'
    exact (p.one eq h i).mpr (indep (fun j => dotProduct (p.V j) c) e i hi')
  intro e j
  exact dvd_sum fun i hi' => dvd_mul_of_dvd_right ((p.one eq h i).mp (e i hi')) _

end Pair
end NearMiss.Levels.Completion
