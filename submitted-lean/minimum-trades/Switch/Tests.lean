module

public import Switch.Odd

/-! Row test and the number of summands needed in the Gram calculations. -/
@[expose] public section
open Matrix Finset Relation
namespace Switch.Repair
variable {n : Nat} {X : Mat n} {R C : Finset (Fin n)}

theorem row_test (h : Signs X) (R C : Finset (Fin n)) :
    (turn X R C).IsHadamard <->
      (forall i j, Ne i j -> (Membership.mem R i <-> Membership.mem R j) ->
        dot X i j univ = 0) /\
      (forall i j, Membership.mem R i -> Not (Membership.mem R j) ->
        dot X i j univ = 2 * dot X i j C) := by
  constructor
  . intro g
    refine And.intro (fun _ _ => forced g) ?_
    intro i j hi hj
    have ij : Ne i j := fun e => hj (e.subst hi)
    have z := dot_univ g i j
    rw [across X C hi hj, ite_eq_right ij] at z
    omega
  . intro b
    apply had_of_dot (turn_sign h R C)
    intro i j ij
    by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
    . have e := iff_of_true hi hj
      rw [same X C e,b.1 i j ij e]
    . rw [across X C hi hj,b.2 i j hi hj,sub_self]
    . rw [dot_swap,across X C hj hi,b.2 j i hj hi,sub_self]
    . have e := iff_of_false hi hj
      rw [same X C e,b.1 i j ij e]

/-- Count terms of the two restricted dot products for all ordered column pairs. -/
def splitTerms (R : Finset (Fin n)) : Nat :=
  (univ : Finset (Fin n)).sum fun _ =>
    (univ : Finset (Fin n)).sum fun _ => R.card + (compl R).card

theorem split_terms (R : Finset (Fin n)) : splitTerms R = n ^ 3 := by
  have c : R.card + (compl R).card = n := by
    rw [card_compl,Fintype.card_fin]
    have h := card_le_univ R
    rw [Fintype.card_fin] at h
    omega
  simp [splitTerms,c]
  ring

theorem search_terms (X : Mat n) (roots : Finset (Fin n)) (a : Fin n)
    (ha : Membership.mem roots a)
    (cover : forall i, exists j, Membership.mem roots j /\ EqvGen (rowEdge X) i j) :
    LE.le ((candidates X a).sum splitTerms) (2 ^ (roots.card - 1) * n ^ 3) := by
  simp_rw [split_terms]
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (candidate_bound X roots a ha cover)

/-- All inner product terms when one row and one column are used as references. -/
theorem reference_terms (n : Nat) :
    Fintype.card (Prod Bool (Prod (Fin n) (Fin n))) = 2 * n ^ 2 := by
  simp [sq]

end Switch.Repair
