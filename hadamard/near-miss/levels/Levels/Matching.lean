module

public import Levels.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Int

/-! Consequences of the perfect matching conclusion. -/
@[expose] public section
namespace NearMiss.Levels
open Finset Cutoff
variable {n : Nat} {X H : Mat n}

theorem Perfect.matching (hp : Perfect X) : RowMatching X := by
  intro i j hij hne
  have aux (l : Fin n) (hl : Ne i l) : defect X i l = rowDot X i l := by
    rw [defect_eq,ite_eq_right hl,sub_zero]
  cases hp i with | intro p h =>
    have eq : j = p := by
      by_contra h'
      exact hne ((aux j hij).symm.trans (h.2.2 j h'))
    refine And.intro (by rw [<- aux j hij,eq,h.2.1]) ?_
    intro k hk he
    rw [eq]
    by_contra h'
    exact he ((aux k hk).symm.trans (h.2.2 k h'))

theorem Perfect.far (hp : Perfect X) (hx : IsSign X) (hh : IsHadamard H) :
    (n:Int) <= d X H := by
  let p (i : Fin n) := Classical.choose (hp i)
  have h (i : Fin n) : And (Ne i (p i)) (And (|defect X i (p i)| = 4)
      (forall k, Ne k (p i) -> defect X i k = 0)) := Classical.choose_spec (hp i)
  have inv (i : Fin n) : p (p i) = i := by
    by_contra hne
    have he := (h i).2.1
    rw [defect_comm,(h (p i)).2.2 i (Ne.symm hne)] at he
    contradiction
  let e : Equiv.Perm (Fin n) := Equiv.mk p p inv inv
  have b (i : Fin n) : 2 <= k X H i + k X H (e i) := by
    have he := (h i).2.1
    rw [defect_eq,ite_eq_right (h i).1,sub_zero] at he
    change 2 <= k X H i + k X H (p i)
    linarith [abs_rowDot_le hx hh (h i).1]
  have ht := sum_le_sum (s := univ) (fun i _ => b i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,
    Equiv.sum_comp e (k X H)] at ht
  change (n:Int) * 2 <= d X H + d X H at ht
  omega

theorem homogeneous_obstruction (hx : IsSign X) (hn : 12 <= n) (he : E X = 16 * (n:Int))
    (hr : homogeneous X) (hc : homogeneous X.transpose) :
    And (And (Perfect X) (Perfect X.transpose))
      (And (forall H, IsHadamard H -> (n:Int) <= d X H)
        (forall R C, E X <= E (reverseRect X R C))) := by
  have p := homogeneous_boundary hx hn he hr hc
  exact And.intro p (And.intro (fun _ hh => p.1.far hx hh)
    (E_le_reverseRect (by omega) hx p.1.matching p.2.matching))

end NearMiss.Levels
