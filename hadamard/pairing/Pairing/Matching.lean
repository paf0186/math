module

public import Pairing.Balance
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace Young

variable {J L I : Type} [Fintype L] [DecidableEq L] {S : J -> Finset L}

/-- An unordered matching on the original rows. A label rules out fixed points. -/
abbrev Matching (S : J -> Finset L) :=
  {p : J -> J // And (Function.Involutive p) (forall j, S (p j) = compl (S j))}

namespace Matching

open BalancedCounts

theorem fixedPointFree (p : Matching S) (z : L) (j : J) : Not (p.val j = j) := by
  intro h
  have he := p.property.2 j
  rw [h] at he
  have hf := (congrArg (fun T => Membership.mem T z) he)
  exact iff_not_self ((Iff.of_eq hf).trans Finset.mem_compl)

def ofPairs (e : Equiv (Prod I Bool) J)
    (c : forall i, S (e (i, true)) = compl (S (e (i, false)))) : Matching S := by
  let p := fun j => e ((e.symm j).1, !(e.symm j).2)
  have flip (i : I) (b : Bool) : p (e (i, b)) = e (i, !b) := by simp [p]
  refine Subtype.mk p (And.intro ?_ ?_)
  all_goals
    intro j
    cases e.surjective j with
    | intro x hx =>
      subst j
      cases x with
      | mk i b => cases b <;> simp only [flip, Bool.not_true, Bool.not_false, c, compl_compl]

theorem flip (e : Equiv (Prod I Bool) J)
    (c : forall i, S (e (i, true)) = compl (S (e (i, false)))) (i : I) (b : Bool) :
    (ofPairs e c).val (e (i, b)) = e (i, !b) := by simp [ofPairs]

def restrict (p : Matching S) (T : Finset L) :
    Equiv (PatternFiber S T) (PatternFiber S (compl T)) where
  toFun j := Subtype.mk (p.val j.val) (by rw [p.property.2, j.property])
  invFun j := Subtype.mk (p.val j.val) (by rw [p.property.2, j.property, compl_compl])
  left_inv _ := Subtype.ext (p.property.1 _)
  right_inv _ := Subtype.ext (p.property.1 _)

theorem balanced [Fintype J] (p : Matching S) : BalancedCounts S :=
  fun T => Fintype.card_congr (restrict p T)

/-- No ordering of the pairs is counted. -/
def classify (S : J -> Finset L) (z : L) : Equiv (Choices S z) (Matching S) where
  toFun m := ofPairs (assemble m) (complementary m)
  invFun p T := restrict p T.val
  left_inv m := by
    funext T
    apply Equiv.ext
    intro j
    apply Subtype.ext
    exact flip (assemble m) (complementary m) (Sigma.mk T j) false
  right_inv p := by
    let m : Choices S z := fun T => restrict p T.val
    apply Subtype.ext
    funext j
    cases (assemble m).surjective j with
    | intro x hx =>
      subst j
      cases x with
      | mk i b =>
        change (ofPairs (assemble m) (complementary m)).val _ = _
        rw [flip]
        cases b
        case false => rfl
        case true => exact (p.property.1 i.2.val).symm

theorem iff_balanced [Fintype J] (z : L) : Nonempty (Matching S) <-> BalancedCounts S :=
  Iff.intro (fun a => a.elim balanced)
    (fun h => Nonempty.intro (classify S z (h.choose z)))

theorem count [Fintype J] (h : BalancedCounts S) (z : L) :
    Nat.card (Matching S) =
      Finset.univ.prod (fun T : Front z => Nat.factorial (Fintype.card (PatternFiber S T.val))) := by
  classical
  rw [Nat.card_congr (classify S z).symm]
  unfold Choices
  rw [Nat.card_pi]
  exact Finset.prod_congr rfl fun T _ =>
    (Nat.card_eq_fintype_card).trans (Fintype.card_equiv (h.choose z T))

end Matching
end Young
