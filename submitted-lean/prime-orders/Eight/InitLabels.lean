import Eight.RowGroups

/- Young 2612.10047, Sections 4.1, 4.4 and 6.2. The shared labels
are the middle interval [J,L) of the exceptional group. -/
namespace Young.Eight.Rows.Start
open OddPart Finset
open scoped Classical

abbrev Place (q L J : Nat) := Sum (Prod (Fin q) (Fin L)) (Fin J)
abbrev Index (q L J : Nat) (C : Type) := Prod Bool (Prod (Place q L J) C)

structure Layout (L J v : Nat) : Prop where
  total : L+J = 2*v
  small : J <= L

namespace Layout
variable {L J q v : Nat} (r : Layout L J v)

def wide (s : Bool) (x : Fin L) : Fin (2*v) :=
  Fin.mk (if s = true /\ x.val < J then L+x.val else x.val)
    (by have := r.total; split <;> omega)

def thin (s : Bool) (x : Fin J) : Fin (2*v) :=
  Fin.mk (if s then L+x.val else x.val)
    (by have := r.total; split <;> omega)

theorem aligned {s t : Bool} {x y : Fin L} (h : r.wide s x = r.wide t y) : x = y := by
  apply Fin.ext
  have e := congrArg Fin.val h
  simp only [wide] at e
  split_ifs at e <;> omega

theorem wide_inj (s : Bool) : Function.Injective (r.wide s) := fun _ _ h => r.aligned h

theorem thin_eq {s t : Bool} {x y : Fin J} :
    r.thin s x = r.thin t y <-> s = t /\ x = y := by
  have := r.small
  cases s <;> cases t <;> simp [thin, Fin.ext_iff] <;> omega

theorem thin_inj (s : Bool) : Function.Injective (r.thin s) :=
  fun _ _ h => (r.thin_eq.mp h).2

theorem wide_range (s : Bool) (a : Fin (2*v)) :
    (Exists fun x => r.wide s x = a) <-> (if s then 2*v-L <= a.val else a.val < L) := by
  have := r.total
  have := r.small
  constructor
  . rintro h
    cases h with | intro x hx =>
    rw [<- hx]
    cases s <;> simp [wide]; split_ifs <;> omega
  . intro h
    cases s
    . exact Exists.intro (Fin.mk a.val h) (by simp [wide])
    . by_cases lt : a.val < L
      . exact Exists.intro (Fin.mk a.val lt) (by
          simp [wide, show Not (a.val < J) by simp at h; omega])
      . exact Exists.intro (Fin.mk (a.val-L) (by omega)) (by
          simp [wide, Fin.ext_iff, show a.val-L < J by omega]; omega)

theorem thin_range (s : Bool) (a : Fin (2*v)) :
    (Exists fun x => r.thin s x = a) <->
      Not (if !s then 2*v-L <= a.val else a.val < L) := by
  have := r.total
  constructor
  . rintro h
    cases h with | intro x hx =>
    rw [<- hx]
    cases s <;> simp [thin]; omega
  . intro h
    cases s <;> simp at h
    . exact Exists.intro (Fin.mk a.val (by omega)) (by simp [thin])
    . exact Exists.intro (Fin.mk (a.val-L) (by omega)) (by simp [thin, Fin.ext_iff]; omega)

def first (s : Bool) : Place q L L -> Label q L v :=
  Sum.elim (fun p => .inl (s,p)) (fun a => .inr (r.wide s a))

def second (s : Bool) : Place q L J -> Label q L v :=
  Sum.elim (fun p => .inl (s,p)) (fun a => .inr (r.thin s a))

theorem match_first {s t : Bool} {x y : Place q L L}
    (h : r.first s x = r.first t y) : x = y := by
  cases x <;> cases y <;> simp [first] at h
  . exact congrArg Sum.inl h.2
  . exact congrArg Sum.inr (r.aligned h)

theorem second_eq {s t : Bool} {x y : Place q L J} :
    r.second s x = r.second t y <-> s = t /\ x = y := by
  cases x <;> cases y <;> simp [second, r.thin_eq]

def firstCol {C : Type} (i : Index q L L C) : Label q L v := r.first i.1 i.2.1

def secondCol {C : Type} (i : Index q L J C) : Label q L v := r.second (!i.1) i.2.1

theorem once {I X : Type} [Fintype I] [DecidableEq X] (f : I -> X)
    (inj : Function.Injective f) (x : X) :
    (univ.sum fun i => if f i = x then (1 : Nat) else 0) =
      if Exists fun i => f i = x then 1 else 0 := by
  split
  next h =>
    cases h with | intro i hi =>
    simp [<- hi, inj.eq_iff]
  next h =>
    exact sum_eq_zero fun i _ => ite_eq_right (fun e => h (Exists.intro i e))

theorem columns (s : Bool) (x : Label q L v) :
    (univ.sum fun p => if r.first s p = x then (1 : Nat) else 0) +
    (univ.sum fun p => if r.second (!s) p = x then (1 : Nat) else 0) = 1 := by
  rw [once _ (fun _ _ h => r.match_first h),
    once _ (fun _ _ h => (r.second_eq.mp h).2)]
  cases x with
  | inl p =>
    cases p with | mk t a =>
    cases t <;> cases s <;> simp [first, second, Sum.exists]
  | inr a =>
    simp [first, second, Sum.exists, r.wide_range, r.thin_range]
    split_ifs <;> omega

theorem multiplicity {C : Type} [Fintype C] (x : Label q L v) :
    (univ.filter fun i : Index q L L C => r.firstCol i = x).card +
    (univ.filter fun i : Index q L J C => r.secondCol i = x).card = 2*Fintype.card C := by
  have cnt {I : Type} [Fintype I] (f : I -> Label q L v) :
      (univ.filter fun i => f i = x).card =
        univ.sum fun i => if f i = x then (1 : Nat) else 0 := by
    rw [<- sum_filter]
    simp
  rw [cnt r.firstCol, cnt r.secondCol]
  have copies {I : Type} [Fintype I] (f : I -> Label q L v) :
      (univ.sum fun i : Prod I C => if f i.1 = x then (1 : Nat) else 0) =
        (univ.sum fun i => if f i = x then 1 else 0) * Fintype.card C := by
    rw [Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro i _
    change (univ.sum fun _ : C => if f i = x then (1 : Nat) else 0) = _
    rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, <- sum_add_distrib]
  have eq (s : Bool) :
      (univ.sum fun p : Prod (Place q L L) C => if r.firstCol (s,p) = x then 1 else 0) +
      (univ.sum fun p : Prod (Place q L J) C => if r.secondCol (s,p) = x then 1 else 0) =
      Fintype.card C := by
    change (univ.sum fun p : Prod (Place q L L) C => if r.first s p.1 = x then 1 else 0) +
      (univ.sum fun p : Prod (Place q L J) C => if r.second (!s) p.1 = x then 1 else 0) = _
    rw [copies, copies, <- add_mul, r.columns, one_mul]
  simp_rw [eq]
  simp

end Layout
end Young.Eight.Rows.Start
