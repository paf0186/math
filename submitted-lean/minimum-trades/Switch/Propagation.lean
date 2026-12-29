module

public import Switch.Repair

/-! Propagating signs on a graph. A spanning set of consistent edges suffices. -/
@[expose] public section
open Finset Relation
namespace Switch.Repair
open Twenty

variable {n : Nat} {E : Fin n -> Fin n -> Prop} {w : Fin n -> Fin n -> Int}
  {C D : Finset (Fin n)} {p q : Fin n}

def product (C : Finset (Fin n)) (p q : Fin n) := multiplier C p * multiplier C q

def Agrees (E : Fin n -> Fin n -> Prop) (w : Fin n -> Fin n -> Int) (C : Finset (Fin n))
    (p q : Fin n) := E p q /\ product C p q = w p q

def Spans (E : Fin n -> Fin n -> Prop) (w : Fin n -> Fin n -> Int) (C : Finset (Fin n)) :=
  forall p q, E p q -> EqvGen (Agrees E w C) p q

def Solves (E : Fin n -> Fin n -> Prop) (w : Fin n -> Fin n -> Int) (C : Finset (Fin n)) :=
  forall p q, E p q -> product C p q = w p q

theorem constant_ratio (e : forall p q, E p q -> product C p q = product D p q)
    (r : EqvGen E p q) :
    multiplier C p * multiplier D p = multiplier C q * multiplier D q := by
  induction r with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
  | rel i j a =>
    have h := e i j a
    unfold product at h
    calc
      _ = (multiplier C i * multiplier C j) * (multiplier D i * multiplier C j) := by
        rw [mul_mul_mul_comm, (unit_mult C j).sq, mul_one]
      _ = _ := by rw [h, mul_mul_mul_comm, (unit_mult D i).sq, one_mul, mul_comm]

theorem same_products (e : forall p q, E p q -> product C p q = product D p q)
    (r : EqvGen E p q) : product C p q = product D p q := by
  unfold product
  calc
    _ = (multiplier C p * multiplier D p) * (multiplier C q * multiplier D p) := by
      rw [mul_mul_mul_comm, (unit_mult D p).sq, mul_one]
    _ = _ := by rw [constant_ratio e r, mul_mul_mul_comm, (unit_mult C q).sq, one_mul, mul_comm]

theorem propagated (s : Spans E w C) : (exists D, Solves E w D) <-> Solves E w C := by
  refine Iff.intro ?_ (fun h => Exists.intro C h)
  intro hex
  refine hex.elim fun D d p q a => ?_
  have e : forall i j, Agrees E w C i j -> product C i j = product D i j :=
    fun i j b => b.2.trans (d i j b.1).symm
  exact (same_products e (s p q a)).trans (d p q a)

/-- A choice obtained by propagating signs along spanning trees always exists.
For a direct existence proof, maximize the number of satisfied edges. -/
theorem spanning (E : Fin n -> Fin n -> Prop) (w : Fin n -> Fin n -> Int)
    (u : forall i j, Sign (w i j)) : exists C, Spans E w C := by
  classical
  let good (C : Finset (Fin n)) := univ.filter fun t : Prod (Fin n) (Fin n) => Agrees E w C t.1 t.2
  refine (exists_max_image univ (fun C => (good C).card) univ_nonempty).elim fun C aux => ?_
  have maxi := aux.2
  refine Exists.intro C (fun p q pq => ?_)
  by_contra bad
  let P := EqvGen (Agrees E w C) p
  let D := univ.filter fun j => if P j then Not (Membership.mem C j) else Membership.mem C j
  have m (j) : multiplier D j = if P j then -multiplier C j else multiplier C j := by
    by_cases a : P j <;> by_cases b : Membership.mem C j <;> simp [D,multiplier,a,b]
  have imp (i j) (a : Agrees E w C i j) : Agrees E w D i j := by
    have r := EqvGen.rel i j a
    have ij : P i <-> P j :=
      Iff.intro (fun h => .trans _ _ _ h r) (fun h => .trans _ _ _ h (.symm _ _ r))
    refine And.intro a.1 ?_
    rw [<- a.2,product,product,m,m,ij]
    split <;> simp
  have miss : Ne (product C p q) (w p q) := fun e => bad (.rel _ _ (And.intro pq e))
  have hit : product D p q = w p q := by
    have hp : P p := .refl _
    have hq : Not (P q) := bad
    rw [product,m,m,ite_eq_left hp,ite_eq_right hq,neg_mul]
    have y : Sign (product C p q) := (unit_mult C p).mul (unit_mult C q)
    change -(product C p q) = _
    have z := u p q
    unfold Sign at y z
    omega
  have sub : (forall {x}, Membership.mem (good C) x -> Membership.mem (good D) x) /\
      Not (forall {x}, Membership.mem (good D) x -> Membership.mem (good C) x) := by
    constructor
    . intro t ht
      exact mem_filter.mpr (And.intro (mem_univ _) (imp _ _ (mem_filter.mp ht).2))
    . intro back
      have a : Membership.mem (good D) (p,q) := mem_filter.mpr (And.intro (mem_univ _) (And.intro pq hit))
      exact miss (mem_filter.mp (back a)).2.2
  exact (not_lt_of_ge (maxi D (mem_univ _))) (card_lt_card sub)

end Switch.Repair
