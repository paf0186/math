module

public import Levels.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-! Far matrices at two energies also attained by three edits. -/
@[expose] public section
namespace NearMiss.Levels
open Cutoff Finset

variable {n : Nat} {X H : Mat n}

theorem Perfect.partner (hp : Perfect X) :
    Exists fun p : Equiv.Perm (Fin n) => And (Function.Involutive p)
      (forall i, And (Ne i (p i)) (And (|defect X i (p i)| = 4)
        (forall k, Ne k (p i) -> defect X i k = 0))) := by
  let p (i : Fin n) := Classical.choose (hp i)
  have h (i : Fin n) : And (Ne i (p i)) (And (|defect X i (p i)| = 4)
      (forall k, Ne k (p i) -> defect X i k = 0)) := Classical.choose_spec (hp i)
  have inv : Function.Involutive p := by
    intro i
    by_contra hne
    have he := (h i).2.1
    rw [defect_comm,(h (p i)).2.2 i (Ne.symm hne)] at he
    contradiction
  exact Exists.intro (Equiv.mk p p inv inv) (And.intro inv h)

theorem score_edge {i j : Fin n} (c : Fin n) (h : forall k, Ne k j -> defect X i k = 0) :
    score X i c = X i c * (defect X i j * X j c) := by
  rw [score,Matrix.mul_apply,sum_eq_single j]
  . intro k _ hk
    rw [h k hk,zero_mul]
  . simp

theorem Perfect.score_abs (hp : Perfect X) (hx : IsSign X) (i c : Fin n) :
    |score X i c| = 4 := by
  cases hp i with | intro j hj =>
    rw [score_edge c hj.2.2,abs_mul,abs_mul,hj.2.1]
    rcases hx i c with a|a <;> rcases hx j c with b|b <;> rw [a,b] <;> decide

theorem Perfect.negative (hp : Perfect X) (hx : IsSign X) (hn : 4 < n) (i : Fin n) :
    Exists fun c => score X i c = -4 := by
  by_contra hh
  have h (c : Fin n) : score X i c = 4 := by
    have he := (abs_eq (by decide : (0:Int) <= 4)).mp (hp.score_abs hx i c)
    exact he.resolve_right (fun e => hh (Exists.intro c e))
  cases hp i with | intro j hj =>
    have ht := score_first hx i
    rw [sum_congr rfl (g := fun _ => (4:Int)) (fun c _ => h c),
      sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_eq_single j] at ht
    . rw [<- sq_abs,hj.2.1] at ht
      omega
    . intro k _ hk
      simp [hj.2.2 k hk]
    . simp

theorem Perfect.negative_far (hp : Perfect X) (hx : IsSign X)
    (hh : IsHadamard H) (i c : Fin n) (hneg : score X i c = -4) :
    (n:Int)+1 <= d (Cutoff.flip X i c) H := by
  let Y := Cutoff.flip X i c
  have hy : IsSign Y := flip_sign hx i c
  cases hp.partner with | intro p h =>
    have h6 : |defect Y i (p i)| = 6 := by
      rw [score_edge c (h.2 i).2.2] at hneg
      unfold Y
      rw [defect_flip X i c (p i) (h.2 i).1.symm]
      rcases hx i c with a|a <;> rcases hx (p i) c with b|b <;>
        rw [a,b] at hneg <;> rw [a,b,abs_eq (by decide : (0:Int) <= 6)] <;> omega
    have habs (l : Fin n) : 4 <= |defect Y l (p l)| := by
      by_cases hl : l = i
      . rw [hl,h6]; decide
      by_cases hm : p l = i
      . have h' := congrArg p hm
        rw [h.1 l] at h'
        rw [defect_comm,hm,h',h6]; decide
      unfold Y
      rw [defect_other _ _ _ _ _ hl hm,(h.2 l).2.1]
    have hlower (l : Fin n) : |defect Y l (p l)| <= 2*(k Y H l + k Y H (p l)) := by
      rw [defect_eq,ite_eq_right (h.2 l).1,sub_zero]
      exact abs_rowDot_le hy hh (h.2 l).1
    have hsum : (univ.sum fun _ : Fin n => (2:Int)) <
        univ.sum (fun l => k Y H l + k Y H (p l)) := by
      apply sum_lt_sum
      . intro l _
        linarith [habs l,hlower l]
      exact Exists.intro i (And.intro (mem_univ _) (by linarith [hlower i]))
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
      Equiv.sum_comp p (k Y H)] at hsum
    change (n:Int) * 2 < d Y H + d Y H at hsum
    change (n:Int)+1 <= d Y H
    omega

theorem edit_at (hx : IsSign X) (hh : IsSign H) {i c : Fin n}
    (hc : Ne (X i c) (H i c)) : d (Cutoff.flip X i c) H = d X H - 1 := by
  have he : -X i c = H i c := by
    rcases hx i c with a|a <;> rcases hh i c with b|b <;> omega
  rw [d_sum,d_sum]
  have eq (a b : Fin n) :
      (if Ne (Cutoff.flip X i c a b) (H a b) then (1:Int) else 0) =
      (if Ne (X a b) (H a b) then (1:Int) else 0) -
      (if a = i then (if b = c then 1 else 0) else 0) := by
    by_cases ha : a = i
    . subst a
      by_cases hb : b = c
      . subst b; simp [Cutoff.flip,he,hc]
      simp [Cutoff.flip,hb]
    simp [Cutoff.flip,ha]
  simp only [eq,sum_sub_distrib]
  simp

theorem edit_towards (hx : IsSign X) (hh : IsSign H) (hd : 0 < d X H) :
    Exists fun i => Exists fun c => d (Cutoff.flip X i c) H = d X H - 1 := by
  have h : Exists fun i => Exists fun c => Ne (X i c) (H i c) := by
    by_contra h
    have he : X = H := by
      ext i c
      by_contra he
      exact h (Exists.intro i (Exists.intro c he))
    simp [he,d_sum] at hd
  cases h with | intro i hi =>
    cases hi with | intro c hc =>
      exact Exists.intro i (Exists.intro c (edit_at hx hh hc))

def atDistance (X : Mat n) (t : Int) : Prop :=
  And (Exists fun H => And (IsHadamard H) (d X H = t)) (minDist X = t)

theorem distance_of_witness (hh : IsHadamard H) {t : Int}
    (h : d X H <= t) (hl : forall K, IsHadamard K -> t <= d X K) : atDistance X t := by
  have he := le_antisymm h (hl H hh)
  have hm := minDist_spec X (Exists.intro _ hh)
  refine And.intro (Exists.intro H (And.intro hh he)) (le_antisymm (hm.2
    (Exists.intro H (And.intro hh he))) ?_)
  cases hm.1 with | intro K hK =>
    rw [<- hK.2]; exact hl K hK.1

def hasFlip (X : Mat n) (e t : Int) : Prop :=
  Exists fun i => Exists fun c => And (E (Cutoff.flip X i c) = e)
    (atDistance (Cutoff.flip X i c) t)

theorem adjacent (hp : Perfect X) (hx : IsSign X) (hn : 4 < n)
    (he : E X = 16*(n:Int)) (hh : IsHadamard H) (hd : d X H = (n:Int)) :
    And (hasFlip X (24*(n:Int)-40) ((n:Int)-1))
      (hasFlip X (24*(n:Int)+24) ((n:Int)+1)) := by
  cases edit_towards hx hh.1 (by omega : 0 < d X H) with | intro i hi =>
    cases hi with | intro c hc =>
      have pos : score X i c = 4 := by
        rcases (abs_eq (by decide : (0:Int) <= 4)).mp (hp.score_abs hx i c) with h|h
        . exact h
        have := hp.negative_far hx hh i c h
        omega
      cases hp.negative hx hn i with | intro b hb =>
        constructor
        . refine Exists.intro i (Exists.intro c (And.intro ?_ ?_))
          . rw [mark_flip _ hx,he,pos]; ring
          . apply distance_of_witness hh (by omega)
            intro K hK
            have := hp.far hx hK
            have h := triangle X (Cutoff.flip X i c) K
            rw [dist_flip hx] at h
            omega
        . refine Exists.intro i (Exists.intro b (And.intro ?_ ?_))
          . rw [mark_flip _ hx,he,hb]; ring
          . apply distance_of_witness hh _ (fun _ hK => hp.negative_far hx hK i b hb)
            have h := triangle (Cutoff.flip X i b) X H
            rw [d_symm X _,dist_flip hx,hd] at h
            omega

end NearMiss.Levels

namespace NearMiss.Levels

theorem adjacent_family {q : Nat} {K : Mat q} (hq : 2 <= q) (hK : IsSkewHadamard K) :
    And (hasFlip (familyX K) (24*((4*q:Nat):Int)-40) (((4*q:Nat):Int)-1))
      (hasFlip (familyX K) (24*((4*q:Nat):Int)+24) (((4*q:Nat):Int)+1)) := by
  have hp : Perfect (familyX K) := by
    intro i
    refine Exists.intro (halfSwap q i) (And.intro (halfSwap_ne q i) (And.intro ?_ ?_))
    . rw [Cutoff.defect_eq,familyX_rowDot hK _ _ (halfSwap_ne q i),
        ite_eq_left rfl,ite_eq_right (halfSwap_ne q i)]
      decide
    intro k hk
    by_cases he : i = k
    . rw [he,Cutoff.defect_self (familyX_sign hK)]
    rw [Cutoff.defect_eq,familyX_rowDot hK _ _ he,ite_eq_right hk,ite_eq_right he,sub_zero]
  exact adjacent hp (familyX_sign hK) (by omega) (familyX_E hK)
    (familyY_hadamard hK) (familyXY_d hK)

end NearMiss.Levels
