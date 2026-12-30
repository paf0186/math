import Eight.InitCounts
import Eight.InitLabels
import Eight.RowEmbedding

/- Young 2612.10047, Sections 4.5 and 7.1. Keep the exceptional
rows as actual patterns when collecting the ordinary differences. -/
noncomputable section
namespace Young.Eight.Rows.Start
open Finset OddPart Matrix
open scoped Classical

variable {I X C : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype C] [DecidableEq C] {q L J R v n k d : Nat}

structure Marked (n : Nat) (lab : I -> X) (f : I -> X -> Prop) : Prop where
  pat : Pattern n f
  hits : forall x, (univ.filter fun i => f i x).card =
    (univ.filter fun j => lab j = x).card * n

theorem rowCard {f : I -> X -> Prop} (p : Pattern n f) (i : I) :
    (univ.filter (f i)).card = n := by
  cases p with | intro W h =>
  cases h with | intro lab h =>
  have e := congrArg (fun g : X -> Real => univ.sum g) (funext (h.2.2 i))
  rw [sum_comm] at e
  have g := congrArg (fun M : Second.Mat I => M i i) h.1
  simp [Matrix.mul_apply, <- sq] at g
  simp only [sum_ite_eq, mem_univ, ite_true, g, <- sum_filter, sum_const,
    nsmul_eq_mul, mul_one] at e
  exact_mod_cast e.symm

structure Part (n k : Nat) (rev : Bool) (lab : Index q L R C -> Label q L v) where
  S : Fin q -> Family (Fin L) C
  regular : forall i, Regular k (S i)
  f : Index q L R C -> Label q L v -> Prop
  marked : Marked n lab f
  ord : forall i s b c, f (s,.inl (i,b),c) =
    if rev then (fun x => Not (ordinary i s b (S i s b c) x))
    else ordinary i s b (S i s b c)
  exc : forall s a c, Exists fun t =>
    forall u i b, f (s,.inr a,c) (.inl (u,i,b)) <-> u = t

abbrev Ordinary (q L : Nat) (C : Type) := Prod (Fin q) (Prod Bool (Prod (Fin L) C))
abbrev Special (R : Nat) (C : Type) := Prod Bool (Prod (Fin R) C)

def partition : Equiv (Sum (Ordinary q L C) (Special R C)) (Index q L R C) where
  toFun
    | .inl (i,s,b,c) => (s,.inl (i,b),c)
    | .inr (s,a,c) => (s,.inr a,c)
  invFun
    | (s,.inl (i,b),c) => .inl (i,s,b,c)
    | (s,.inr a,c) => .inr (s,a,c)
  left_inv := by rintro (x|x) <;> rfl
  right_inv := by
    intro x
    cases x with | mk s h =>
    cases h with | mk a c =>
    cases a <;> rfl

omit [DecidableEq C] in
theorem groups_count (S : Fin q -> Family (Fin L) C) :
    (groups (fun i => counts (S i)) : Counts (Label q L v)) =
    univ.sum fun p : Ordinary q L C =>
      atom (ordinary p.1 p.2.1 p.2.2.1 (S p.1 p.2.1 p.2.2.1 p.2.2.2)) := by
  simp only [groups, counts, freq, Finset.sum_apply, scale_eq, sum_smul,
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp [basis, ite_smul]

theorem exceptional (total : q*L+v = n) (f : Label q L v -> Prop)
    (card : (univ.filter f).card = n)
    (side : Exists fun t => forall u i b, f (.inl (u,i,b)) <-> u = t) :
    Exists fun h : Vec (Fin (2*v)) => Pure v h /\ mass h = 1 /\ atom f = extra h := by
  have pure (S : Finset (Fin (2*v))) (sz : S.card = v) : Pure v (basis S) := by
    intro U ne
    by_cases e : S = U
    . rwa [<- e]
    exact (ne (by simp [basis, e])).elim
  cases side with | intro t ht =>
  cases t
  . let S := univ.filter fun a => f (.inr a)
    have e : f = special S := by
      funext x
      cases x with
      | inr a => simp [special, S]
      | inl p =>
        cases p with | mk u p =>
        cases p with | mk i b =>
        simp [ht, special]
    have sz : S.card = v := by
      rw [e] at card
      have eq := (grow_card (q:=q) (L:=L) S).symm.trans card
      omega
    exact Exists.intro (basis S) (And.intro (pure S sz)
      (And.intro (mass_basis S) (by rw [e, extra_basis])))
  . let S := univ.filter fun a => Not (f (.inr a))
    have e : (fun x => Not (f x)) = special S := by
      funext x
      cases x with
      | inr a => simp [special, S]
      | inl p =>
        cases p with | mk u p =>
        cases p with | mk i b =>
        simp [ht, special]
    have sz : S.card = v := by
      have eq := grow_card (q:=q) (L:=L) S
      unfold grow at eq
      rw [<- e] at eq
      have both := card_filter_add_card_filter_not (s := univ) f
      rw [card, card_univ, card_label total] at both
      have fix : (univ.filter fun a => Not (f a)).card = q*L + S.card := by
        convert eq using 3
      rw [fix] at both
      omega
    refine Exists.intro (0-basis S) (And.intro ?_ (And.intro ?_ ?_))
    . intro U ne
      exact pure S sz U (by simpa using ne)
    . simpa [mass] using mass_basis S
    . rw [extra_sub, extra_zero, extra_basis, <- e, atom_neg, zero_sub, neg_neg]

theorem Part.collect {rev : Bool} {lab : Index q L R C -> Label q L v}
    (p : Part n k rev lab) (total : q*L+v = n) :
    Exists fun h : Vec (Fin (2*v)) => Pure v h /\ mass h <= 2*R*Fintype.card C /\
      defect p.f =
      (if rev then -groups (fun i => counts (p.S i)) else groups (fun i => counts (p.S i))) +
        extra h := by
  have ex (j : Special R C) := exceptional total (p.f (partition (.inr j)))
    (rowCard p.marked.pat _) (p.exc j.1 j.2.1 j.2.2)
  let g (j : Special R C) := (ex j).choose
  refine Exists.intro (univ.sum g) (And.intro
    (pure_sum g (fun j => (ex j).choose_spec.1)) (And.intro ?_ ?_))
  . have mg (j) : mass (g j) = 1 := (ex j).choose_spec.2.1
    apply le_trans (mass_sum g)
    simp [mg, Special, mul_assoc]
  rw [defect_atoms, <- partition.sum_comp (fun i => atom (p.f i)), Fintype.sum_sum_type,
    extra_sum, groups_count]
  congr 1
  . have ord (j : Ordinary q L C) : p.f (partition (.inl j)) =
        if rev then (fun x => Not (ordinary j.1 j.2.1 j.2.2.1 (p.S j.1 j.2.1 j.2.2.1 j.2.2.2) x))
        else ordinary j.1 j.2.1 j.2.2.1 (p.S j.1 j.2.1 j.2.2.1 j.2.2.2) :=
      p.ord _ _ _ _
    cases rev <;> simp only [ord, Bool.false_eq_true, ite_false, ite_true, atom_neg,
      sum_neg_distrib]
  . exact sum_congr rfl (fun j _ => (ex j).choose_spec.2.2)

set_option synthInstance.maxSize 512 in
theorem assemble (r : Layout L J v) (total : q*L+v = n) (nc : Fintype.card C = 2*d)
    (A : Part n k false (r.firstCol (q := q) (C := C)))
    (B : Part n k true (r.secondCol (q := q) (C := C))) :
    Exists fun f : Fin q -> Arrays (Fin L) =>
      (forall i, Good k (8*d*L) (f i)) /\ Supply n (8*n*d) (8*d*L) f v := by
  cases A.collect total with | intro a ha =>
  cases B.collect total with | intro b hb =>
  refine Exists.intro (fun i => counts (A.S i) - counts (B.S i)) (And.intro ?_
    (Exists.intro (a+b) (And.intro (ha.1.add hb.1) (And.intro ?_ ?_))))
  . intro i
    simpa only [Fintype.card_fin] using good (A.regular i) (B.regular i) nc
  . apply (mass_add _ _).trans
    apply (Nat.add_le_add ha.2.1 hb.2.1).trans
    rw [nc]
    have le := Nat.mul_le_mul_right d r.small
    nlinarith
  refine fair (I := Sum (Index q L L C) (Index q L J C)) (X := Label q L v)
    (A.marked.pat.directSum B.marked.pat) ?_ ?_ ?_
  . simp only [Index, Place, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, nc]
    have t := r.total
    rw [<- total]
    rw [show 2*((q*L+L)*(2*d)) + 2*((q*L+J)*(2*d)) =
      4*d*(2*(q*L)+(L+J)) by ring, t]
    ring
  . rw [defect_add, ha.2.2, hb.2.2, extra_add]
    simp only [Bool.false_eq_true, ite_false, ite_true, groups_eq, groupAt_sub,
      sum_sub_distrib]
    abel
  . intro x
    have cnt {Y : Type} [Fintype Y] (f : Y -> Label q L v -> Prop) :
        (univ.filter fun i => f i x).card = univ.sum fun i => if f i x then (1 : Nat) else 0 :=
      by rw [<- sum_filter]; simp
    have parts : (univ.filter fun i => Sum.elim A.f B.f i x).card =
        (univ.filter fun i => A.f i x).card + (univ.filter fun i => B.f i x).card := by
      rw [cnt, cnt, cnt, Fintype.sum_sum_type]
      rfl
    rw [parts, A.marked.hits, B.marked.hits, <- add_mul, r.multiplicity, nc]
    ring

end Young.Eight.Rows.Start
