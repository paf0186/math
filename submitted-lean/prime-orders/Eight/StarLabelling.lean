import Eight.StarMatrix
import Eight.RowSupply

/- Young 2612.10047, Section 6.2. -/
noncomputable section
namespace Young.Eight.Rows.Star
open Second OddPart Matrix Finset
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X] [Fintype X]
    {n q L R v : Nat} {E : I -> I -> Prop}

def Unique (E : I -> I -> Prop) (f : I -> X) : Prop :=
  forall i j k, E i j -> E i k -> f j = f k -> j = k

def sees (E : I -> I -> Prop) (f : I -> X) (i : I) (x : X) :=
  Exists fun j => E i j /\ f j = x

theorem realize {f : I -> X} (w : Witness n E) (u : Unique E f) (hn : 0 < n) :
    Pattern n (sees E f) /\
    (forall x, (univ.filter fun i => sees E f i x).card = (univ.filter fun j => f j = x).card*n) /\
    (forall i, (univ.filter (sees E f i)).card = n) := by
  cases w with | intro A a =>
  have sq (i j : I) : A i j ^ 2 = if E i j then 1 else 0 := by
    rw [<- a.2.2]
    rcases a.1 i j with z | h
    . simp [z]
    . rw [ite_eq_left (unit_ne h), pow_two]; simpa using h.1
  have inc (i : I) (x : X) :
      (univ.sum fun j => if f j = x then A i j ^ 2 else 0) =
        if sees E f i x then 1 else 0 := by
    by_cases h : sees E f i x
    . rw [ite_eq_left h]
      cases h with | intro j hj =>
      rw [sum_eq_single j]
      . simp [hj.2, sq, hj.1]
      . intro k _ ne
        by_cases eq : f k = x
        . have miss : Not (E i k) := fun hk => ne (u i k j hk hj.1 (eq.trans hj.2.symm))
          simp [sq, miss]
        . simp [eq]
      . simp
    . rw [ite_eq_right h]
      apply sum_eq_zero
      intro j _
      by_cases e : E i j
      . exact ite_eq_right (fun eq => h (Exists.intro j (And.intro e eq)))
      . simp [sq,e]
  refine And.intro (Exists.intro A (Exists.intro f (And.intro a.2.1 (And.intro a.1 inc))))
    (And.intro (hits_of_columns hn a.2.1 inc) ?_)
  intro i
  have g := congrArg (fun M : Mat I => M i i) a.2.1
  have sum := congrArg (fun h : X -> Real => univ.sum h) (funext (inc i))
  rw [sum_comm] at sum
  simp only [sum_ite_eq, mem_univ, ite_true, <- sum_filter, sum_const, nsmul_eq_mul,
    mul_one, pow_two] at sum
  have eq : ((univ.filter (sees E f i)).card : Real) = n := by
    rw [<- sum]; simpa [Matrix.mul_apply] using g
  exact_mod_cast eq

abbrev Names (q L : Nat) (I : Type) := Fin q -> Bool -> I -> Fin L -> Fin L
abbrev Ends (R v : Nat) (I : Type) := Bool -> I -> Fin R -> Fin (2*v)

variable (f : Names q L I) (g : Ends R v I)

def name (x : Row q L R I) : Label q L v :=
  match x.2.1 with
  | .inl (a,z) => .inl (x.1,a,f a x.1 x.2.2 z)
  | .inr z => .inr (g x.1 x.2.2 z)

structure Valid (N : I -> Finset I) : Prop where
  perm : forall a s i, Function.Bijective (f a s i)
  last : forall s i, Function.Injective (g s i)
  onStar : forall a s i z, Set.InjOn (fun j => f a s j z) (N i)
  onEnd : forall s i z, Set.InjOn (fun j => g s j z) (N i)

omit [Fintype I] [DecidableEq I] in
theorem tag {s t : Bool} {i j : I} {p r : Place q L R}
    (e : name f g (s,p,i) = name f g (t,r,j)) : group p = group r := by
  cases p <;> cases r <;> simp [name] at e
  . exact congrArg some e.2.1
  . rfl

variable {f g} {N : I -> Finset I}

omit [Fintype I] [DecidableEq I] in
theorem Valid.fixed (h : Valid f g N) (s : Bool) (i : I) {p r : Place q L R}
    (e : name f g (s,p,i) = name f g (s,r,i)) : p = r := by
  cases p <;> cases r <;> simp [name] at e
  . apply congrArg Sum.inl
    exact Prod.ext e.1 (by have a := e.2; rw [e.1] at a; exact (h.perm _ _ _).1 a)
  . exact congrArg Sum.inr (h.last _ _ e)

omit [Fintype I] [DecidableEq I] in
theorem Valid.star (h : Valid f g N) (s : Bool) (p : Place q L R) {i j k : I}
    (a : Membership.mem (N i) j) (b : Membership.mem (N i) k)
    (e : name f g (s,p,j) = name f g (s,p,k)) : j = k := by
  cases p <;> simp [name] at e
  . exact h.onStar _ _ _ _ a b e
  . exact h.onEnd _ _ _ a b e

omit [Fintype I] [DecidableEq I] in
theorem valid_thin (h : Valid f g N) (dis : forall s t, s <> t ->
    forall i j x y, g s i x <> g t j y) :
    Unique (layer dense (sparse N)) (name f g) := by
  intro (s,p,i) (t,r,j) (u,d,k) a b e
  by_cases tu : t = u
  . subst u
    by_cases st : s = t
    . simp [layer, st, dense] at a b
      rw [<- a.2, <- b.2] at e
      rw [<- a.2, <- b.2,h.fixed t i e]
    . simp [layer, st, sparse] at a b
      rw [<- a.1, <- b.1] at e
      rw [<- a.1, <- b.1,h.star t p a.2 b.2 e]
  . cases r <;> cases d <;> simp [name, tu] at e
    exact (dis _ _ tu _ _ _ _ e).elim

variable {G : Ends L v I}

omit [Fintype I] [DecidableEq I] in
theorem valid_wide (h : Valid f G N)
    (dis : forall s t i j x, Membership.mem (N i) j -> G s j x <> G t i x) :
    Unique (layer (wide N) Eq) (name f G) := by
  have cross (s t : Bool) (p r : Place q L L) (i j : I) (ne : s <> t)
      (a : wide N (p,i) (r,j)) (e : name f G (s,r,j) = name f G (t,p,i)) : False := by
    rcases a with a | a
    . exact a.1 (tag f G e).symm
    . have pr : p = r := a.1
      subst r
      cases p <;> simp [name,ne] at e
      exact dis s t i j _ a.2 e
  intro (s,p,i) (t,r,j) (u,d,k) a b e
  by_cases st : s = t <;> by_cases su : s = u
  all_goals simp only [layer, st, ite_true, ite_false, Prod.mk.injEq] at a
  all_goals simp only [layer, su, ite_true, ite_false, Prod.mk.injEq] at b
  . subst t; subst u
    have eq := tag f G e
    simp only [wide] at a b
    rcases a with a|a <;> rcases b with b|b
    . rw [<- a.2, <- b.2] at e
      rw [<- a.2, <- b.2,h.fixed s i e]
    . exact (a.1 ((congrArg group b.1).trans eq.symm)).elim
    . exact (b.1 ((congrArg group a.1).trans eq)).elim
    . rw [<- a.1, <- b.1] at e
      rw [<- a.1, <- b.1,h.star s p a.2 b.2 e]
  . subst t
    rw [<- b.1, <- b.2] at e
    exact (cross _ _ _ _ _ _ su a e).elim
  . subst u
    rw [<- a.1, <- a.2] at e
    exact (cross _ _ _ _ _ _ st b e.symm).elim
  . have tu : t = u := by revert st su; cases s <;> cases t <;> cases u <;> decide
    rw [tu, <- a.1, <- b.1, <- a.2, <- b.2]

omit [Fintype I] [DecidableEq I] in
theorem regular {D T : Prod (Place q L R) I -> Prod (Place q L R) I -> Prop}
    (s t : Bool) (p : Place q L R) (i : I) (a : Fin q) (y : Fin L) :
    sees (layer D T) (name f g) (s,p,i) (.inl (t,a,y)) <->
    Exists fun z => Exists fun j =>
      (if s = t then D (p,i) (.inl (a,z),j) else T (p,i) (.inl (a,z),j)) /\ f a t j z = y := by
  constructor
  . intro h
    cases h with | intro k hk =>
    cases k with | mk u k =>
    cases k with | mk r j =>
    cases r with
    | inr z => cases hk.2
    | inl r =>
      cases r with | mk b z =>
      have eq := hk.2
      simp [name] at eq
      obtain e := eq.1
      obtain e' := eq.2.1
      subst u; subst b
      exact Exists.intro z (Exists.intro j (And.intro hk.1 eq.2.2))
  . intro h
    cases h with | intro z h =>
    cases h with | intro j hj =>
    exact Exists.intro (t,.inl (a,z),j) (And.intro hj.1 (by simp [name,hj.2]))

omit [Fintype I] [DecidableEq I] in
theorem special_hit {D T : Prod (Place q L R) I -> Prod (Place q L R) I -> Prop}
    (s : Bool) (p : Place q L R) (i : I) (y : Fin (2*v)) :
    sees (layer D T) (name f g) (s,p,i) (.inr y) <->
    Exists fun t => Exists fun z => Exists fun j =>
      (if s = t then D (p,i) (.inr z,j) else T (p,i) (.inr z,j)) /\ g t j z = y := by
  simp only [sees, Prod.exists, Sum.exists, name, layer, reduceCtorEq, and_false,
    exists_false, false_or, Sum.inr.injEq]

omit [Fintype I] [DecidableEq I] in
theorem end_wide (h : Valid f G N) (s : Bool) (x : Fin L) (i : I)
    (t : Bool) (a : Fin q) (y : Fin L) :
    sees (layer (wide N) Eq) (name f G) (s,.inr x,i) (.inl (t,a,y)) <-> t = s := by
  rw [regular]
  by_cases e : s = t
  . subst t
    simpa [wide, group] using (h.perm a s i).2 y
  . simp [e, Ne.symm e]

omit [Fintype I] [DecidableEq I] in
theorem end_thin (h : Valid f g N) (s : Bool) (x : Fin R) (i : I)
    (t : Bool) (a : Fin q) (y : Fin L) :
    sees (layer dense (sparse N)) (name f g) (s,.inr x,i) (.inl (t,a,y)) <-> t = s := by
  rw [regular]
  by_cases e : s = t
  . subst t
    simpa [dense] using (h.perm a s i).2 y
  . simp [sparse, e, Ne.symm e]

end Young.Eight.Rows.Star
