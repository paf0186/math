import Eight.MixedBound

/- Young 2612.10047, Section 6.5. The mixed counts of an edge
are independent of the two chosen backgrounds. -/
namespace Young.Eight.Rows.Mixed
open Finset OddPart
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X] {k N : Nat}

def diff (a o x : X) : Int :=
  (if a = x then 1 else 0) - (if o = x then 1 else 0)

structure RowEntry (k : Nat) (o a b : X) (g : Table X) : Prop where
  pure : forall j, Pure k (g j)
  small : size g <= 4
  total : univ.sum g = 0
  change : forall x j, deg (g j) x = diff a o x * diff b o j

omit [Fintype X] in
theorem pure_basis (S : Finset X) (h : S.card = k) : Pure k (basis S) := by
  intro T ne
  by_cases e : S = T
  . subst T; exact h
  exact (ne (by simp [basis,e])).elim

theorem size_mark (b : X) (f : Vec X) : size (mark b f) = mass f := by
  unfold size
  rw [sum_eq_single_of_mem b (mem_univ _)]
  . simp [mark]
  . intro j _ ne
    simp [mark, Ne.symm ne]

theorem sum_mark (b : X) (f : Vec X) : univ.sum (mark b f) = f := by
  unfold mark
  simp

theorem deg_basis (S : Finset X) (x : X) :
    deg (basis S) x = if Membership.mem S x then 1 else 0 := by
  unfold deg
  rw [sum_eq_single_of_mem S (mem_univ _)]
  . simp [basis]
  . intro T _ ne
    simp [basis, Ne.symm ne]

theorem deg_mark (b : X) (f : Vec X) (j x : X) :
    deg (mark b f j) x = deg f x * (if b = j then 1 else 0) := by
  by_cases e : b = j
  . simp [mark,e]
  . simp [mark,e,deg]

theorem row_entry (o a b : X) (U : Finset X) (card : U.card+1 = k)
    (hu : Exchange.Avoid U [a,o]) : RowEntry k o a b (joint U a o b o) := by
  have ha := hu a (by simp)
  have ho := hu o (by simp)
  let f := basis (insert a U) - basis (insert o U)
  have pure : Pure k f := pure_sub (pure_basis _ ((card_insert_of_notMem ha).trans card))
    (pure_basis _ ((card_insert_of_notMem ho).trans card))
  have small : mass f <= 2 :=
    (mass_sub _ _).trans (by simp)
  have step (x : X) : deg f x = diff a o x := by
    unfold f diff
    rw [deg_sub, deg_basis, deg_basis]
    by_cases e : Membership.mem U x
    . have ax : a <> x := fun h => ha (by rw [h]; exact e)
      have ox : o <> x := fun h => ho (by rw [h]; exact e)
      simp [e, ax, ox]
    . simp [e,eq_comm]
  change RowEntry k o a b (mark b f - mark o f)
  constructor
  . intro j
    change Pure k (mark b f j - mark o f j)
    apply pure_sub <;> unfold mark <;> split <;> first | exact pure | exact Pure.zero
  . exact (size_sub _ _).trans (by rw [size_mark,size_mark]; omega)
  . change (univ.sum fun j => mark b f j - mark o f j) = 0
    rw [sum_sub_distrib, sum_mark, sum_mark, sub_self]
  . intro x j
    rw [Pi.sub_apply, deg_sub, deg_mark, deg_mark, step, <- mul_sub]
    rfl

theorem edges (hk : 3 <= k) (room : k + 3 <= Fintype.card X)
    {P : Nat -> Arrays X -> Prop} (p : Moves k P) (o a b : X) :
    Exists fun g : Arrays X => Both P 3 g /\
      RowEntry k o a b (g false) /\ RowEntry k o b a (g true) := by
  cases Exchange.chooseSet (k-1) [a,o] (by simp; omega) with | intro U hu =>
  cases Exchange.chooseSet (k-1) [b,o] (by simp; omega) with | intro V hv =>
  have cu : U.card + 1 = k := by have := hu.1; omega
  have cv : V.card + 1 = k := by have := hv.1; omega
  let g : Arrays X := fun s => if s then joint V b o a o else joint U a o b o
  refine Exists.intro g (And.intro ?_ (And.intro
    (row_entry o a b U cu hu.2) (row_entry o b a V cv hv.2)))
  have zero (e : a = o \/ b = o) : g = 0 := by
    funext s j
    cases s <;> rcases e with e | e <;> simp [g, joint, mark, e]
  by_cases e : a = o \/ b = o
  . rw [zero e, Both, neg_zero]
    have t := p.mono (Nat.zero_le 3) p.zero
    exact And.intro t t
  exact p.edge U V a o b o cu cv
    (And.intro (by simp [(not_or.mp e).1]) hu.2)
    (And.intro (by simp [(not_or.mp e).2]) hv.2)

end Young.Eight.Rows.Mixed
