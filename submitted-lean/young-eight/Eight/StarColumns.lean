import Eight.StarOrdinary

/- Young 2612.10047, Section 6.2. -/
noncomputable section
namespace Young.Eight.Rows.Star
open OddPart Finset
open scoped Classical

variable {I : Type} {q L J v k R : Nat} {N M : I -> Finset I}
  (r : Start.Layout L J v)

def ends (e : Bool -> Fin R -> Fin (2*v)) (o : I -> Fin R) : Ends R v I :=
  fun s i z => e s (o i + z)

def original (G : StarGraph L k I) (e : Fin q -> Bool -> Equiv.Perm (Fin L)) : Names q L I :=
  fun a s i z => e a s (G.orig i z)

theorem shiftedRange [NeZero R] (e : Bool -> Fin R -> Fin (2*v)) (o : I -> Fin R)
    (s : Bool) (i : I) (x : Fin (2*v)) :
    (Exists fun z => ends e o s i z = x) <-> Exists fun y => e s y = x := by
  constructor
  . intro h
    cases h with | intro z hz =>
    exact Exists.intro (o i+z) hz
  . intro h
    cases h with | intro y hy =>
    exact Exists.intro (y-o i) (by simp [ends,hy])

theorem shiftedValid [NeZero R] (e : Bool -> Fin R -> Fin (2*v)) (he : forall s, Function.Injective (e s))
    (o : I -> Fin R) (inj : forall i, Set.InjOn o (N i)) (f : Names q L I)
    (perm : forall a s i, Function.Bijective (f a s i))
    (star : forall a s i z, Set.InjOn (fun j => f a s j z) (N i)) :
    Valid f (ends e o) N := by
  refine Valid.mk perm (fun s i => (he s).comp (add_right_injective (o i))) star ?_
  intro s i z j hj k hk eq
  exact inj i hj hk (add_right_cancel (he s eq))

theorem valid_original [NeZero L] (G : StarGraph L k I)
    (inj : forall i, Set.InjOn G.off (M i))
    (e : Fin q -> Bool -> Equiv.Perm (Fin L)) :
    Valid (original G e) (ends r.wide G.off) M := by
  apply shiftedValid _ r.wide_inj _ inj
  . intro a s i
    exact (e a s).bijective.comp (Equiv.addLeft (G.off i)).bijective
  . intro a s i z j hj k hk eq
    exact inj i hj hk (add_right_cancel ((e a s).injective eq))

theorem covers_original [NeZero L] (G : StarGraph L k I)
    (cov : forall i z, Membership.mem ((M i).image G.off) z <->
      Not (Membership.mem ((G.N i).image G.off) z))
    (e : Fin q -> Bool -> Equiv.Perm (Fin L)) : Covers G M (original G e) := by
  intro a s i z x
  have key (S : Finset I) : Membership.mem (S.image fun j => original G e a s j z) x <->
      Membership.mem (S.image G.off) ((e a s).symm x-z) := by
    simp only [original, StarGraph.orig, mem_image, Equiv.eq_symm_apply, eq_sub_iff_add_eq]
  rw [key, key, cov]

variable [Fintype I]

omit [Fintype I] in
theorem col_count [NeZero R] {f : Names q L I} (perm : forall a s i, Function.Bijective (f a s i))
    (e : Bool -> Fin R -> Fin (2*v)) (o : I -> Fin R) (x : Label q L v) (s : Bool) (i : I) :
    (univ.sum fun p : Place q L R => if name f (ends e o) (s,p,i) = x then (1 : Nat) else 0) =
    univ.sum fun p : Place q L R =>
      if Sum.elim (fun u => Sum.inl (s,u)) (fun z => Sum.inr (e s z)) p = x then 1 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  . apply sum_congr rfl
    intro a _
    apply Fintype.sum_equiv (Equiv.ofBijective _ (perm a s i))
    intro z
    rfl
  . apply Fintype.sum_equiv (Equiv.addLeft (o i))
    intro z
    rfl

theorem columns [NeZero L] [NeZero J] {f h : Names q L I}
    (pf : forall a s i, Function.Bijective (f a s i))
    (ph : forall a s i, Function.Bijective (h a s i))
    (o : I -> Fin L) (u : I -> Fin J) (x : Label q L v) :
    (univ.filter fun i => name f (ends r.wide o) i = x).card +
    (univ.filter fun i => name h (ends r.thin u) i = x).card = 2*Fintype.card I := by
  have cnt {Y : Type} [Fintype Y] (lab : Y -> Label q L v) :
      (univ.filter fun i => lab i = x).card =
      univ.sum fun i => if lab i = x then (1 : Nat) else 0 := by
    rw [<- sum_filter]; simp
  rw [cnt, cnt, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have pair (s : Bool) :
      (univ.sum fun p : Prod (Place q L L) I =>
        if name f (ends r.wide o) (s,p) = x then (1 : Nat) else 0) +
      (univ.sum fun p : Prod (Place q L J) I =>
        if name h (ends r.thin u) (!s,p) = x then (1 : Nat) else 0) = Fintype.card I := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (s:=univ) (t:=univ)
      (f:=fun p i => if name h (ends r.thin u) (!s,p,i) = x then (1 : Nat) else 0),
      <- sum_add_distrib]
    have one (i : I) :
        (univ.sum fun p => if name f (ends r.wide o) (s,p,i) = x then (1 : Nat) else 0) +
        (univ.sum fun p => if name h (ends r.thin u) (!s,p,i) = x then (1 : Nat) else 0) = 1 := by
      rw [col_count pf, col_count ph]
      exact r.columns s x
    simp only [one, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have t := pair true
  have a := pair false
  simp only [Bool.not_true, Bool.not_false] at t a
  omega

end Young.Eight.Rows.Star
