module

public import Switch.Propagation

/-! Candidate row sets and a single column test for each. -/
@[expose] public section
open Finset Relation Matrix
namespace Switch.Repair
open Twenty
variable {n : Nat} {X : Mat n} {R S C D : Finset (Fin n)} {i j p q : Fin n}

def colEdge (X : Mat n) (R : Finset (Fin n)) (p q : Fin n) :=
  Ne p q /\ Ne (dot X.transpose p q R) 0

def colLabel (X : Mat n) (R : Finset (Fin n)) (p q : Fin n) : Int :=
  if dot X.transpose p q R = dot X.transpose p q (compl R) then -1 else 1

theorem colSpans (X : Mat n) (R) : exists C, Spans (colEdge X R) (colLabel X R) C := by
  apply spanning
  intro p q
  unfold colLabel
  split <;> simp [Sign]

theorem solves_col (h : Signs X) (g : (turn X R C).IsHadamard) :
    Solves (colEdge X R) (colLabel X R) C := by
  intro p q pq
  have e : product C p q * dot X.transpose p q R + dot X.transpose p q (compl R) = 0 :=
    (test h R C).mp g p q pq.1
  have u : Sign (product C p q) := (unit_mult C p).mul (unit_mult C q)
  have a := pq.2
  unfold colLabel
  rcases u with v|v <;> rw [v] at e <;> rw [v] <;> split <;> omega

theorem column_solutions (h : Signs X) (g : (turn X R C).IsHadamard) (D) :
    (turn X R D).IsHadamard <-> forall p q, EqvGen (colEdge X R) p q ->
      multiplier C p * multiplier D p = multiplier C q * multiplier D q := by
  constructor
  . intro d p q r
    exact constant_ratio (fun i j a =>
      (solves_col h g i j a).trans (solves_col h d i j a).symm) r
  . intro e
    apply (test h R D).mpr
    intro p q pq
    have z := (test h R C).mp g p q pq
    by_cases a : dot X.transpose p q R = 0
    . simpa [a] using z
    have eq := e p q (.rel _ _ (And.intro pq a))
    have same : multiplier C p * multiplier C q = multiplier D p * multiplier D q := by
      calc
        _ = (multiplier C p * multiplier D p) * (multiplier C q * multiplier D p) := by
          rw [mul_mul_mul_comm, (unit_mult D p).sq, mul_one]
        _ = _ := by rw [eq, mul_mul_mul_comm, (unit_mult C q).sq, one_mul, mul_comm]
    rwa [<- same]

theorem one_test (h : Signs X) (s : Spans (colEdge X R) (colLabel X R) C) :
    (exists D, (turn X R D).IsHadamard) <-> (turn X R C).IsHadamard := by
  refine Iff.intro ?_ (fun g => Exists.intro C g)
  intro ex
  refine ex.elim fun D g => ?_
  have d := solves_col h g
  have c := (propagated s).mp (Exists.intro D d)
  exact (column_solutions h g C).mpr fun _ _ r =>
    constant_ratio (fun i j a => (d i j a).trans (c i j a).symm) r

def rowEdge (X : Mat n) (i j : Fin n) := Ne i j /\ Ne (dot X i j univ) 0

def Colour (X : Mat n) (R : Finset (Fin n)) :=
  Solves (rowEdge X) (fun _ _ => -1) R

theorem colour (g : (turn X R C).IsHadamard) : Colour X R := by
  intro i j ij
  have cut : Not (Membership.mem R i <-> Membership.mem R j) := fun e => ij.2 (forced g ij.1 e)
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j <;>
    simp [hi,hj] at cut <;> simp [hi,hj,product,multiplier]

def candidates (X : Mat n) (a : Fin n) : Finset (Finset (Fin n)) :=
  univ.filter fun R => Not (Membership.mem R a) /\ forall i j, Ne i j /\ Ne (dot X i j univ) 0 -> product R i j = -1

theorem mem_candidates {a : Fin n} : Membership.mem (candidates X a) R <-> Not (Membership.mem R a) /\ Colour X R := by
  simp [candidates,Colour,Solves,rowEdge]

theorem search (h : Signs X) (a : Fin n) (choose : Finset (Fin n) -> Finset (Fin n))
    (s : forall R, Spans (colEdge X R) (colLabel X R) (choose R)) :
    (exists R C, (turn X R C).IsHadamard) <->
      exists R, Membership.mem (candidates X a) R /\ (turn X R (choose R)).IsHadamard := by
  constructor
  . intro ex
    refine ex.elim fun R t => t.elim fun C g => ?_
    by_cases b : Membership.mem R a
    . have g' := compl_rows h g
      exact Exists.intro (compl R) (And.intro (mem_candidates.mpr (And.intro (by simp [b]) (colour g')))
        ((one_test h (s _)).mp (Exists.intro C g')))
    . exact Exists.intro R (And.intro (mem_candidates.mpr (And.intro b (colour g)))
        ((one_test h (s _)).mp (Exists.intro C g)))
  . intro ex
    refine ex.elim fun R v => ?_
    have g := v.2
    exact Exists.intro _ (Exists.intro _ g)

theorem candidate_bound (X : Mat n) (roots : Finset (Fin n)) (a : Fin n)
    (ha : Membership.mem roots a) (cover : forall i, exists j, Membership.mem roots j /\ EqvGen (rowEdge X) i j) :
    (candidates X a).card <= 2 ^ (roots.card - 1) := by
  rw [<- card_erase_of_mem ha, <- card_powerset]
  apply card_le_card_of_injOn (fun R => (roots.erase a).filter (fun i => Membership.mem R i))
  . intro R _
    exact mem_powerset.mpr (filter_subset _ _)
  intro R hr S hs eq
  cases mem_candidates.mp hr
  rename_i ar r
  cases mem_candidates.mp hs
  rename_i as' s
  ext i
  refine (cover i).elim fun j aux => ?_
  have hj := aux.1
  have t := aux.2
  have je : Membership.mem R j <-> Membership.mem S j := by
    by_cases e : j = a
    . simp [e,ar,as']
    have := Finset.ext_iff.mp eq j
    simpa [e,hj] using this
  have u : multiplier R j = multiplier S j := by simp [multiplier,je]
  have v : multiplier R i * multiplier S i = 1 := by
    rw [constant_ratio (E := rowEdge X)
      (fun k l b => (r k l b).trans (s k l b).symm) t,u,(unit_mult S j).sq]
  by_cases x : Membership.mem R i <;> by_cases y : Membership.mem S i <;> simp [multiplier,x,y] at v <;> simp [x,y]

end Switch.Repair
