import Obstructions.Rules

/-! The first two values of a state and the lower bound for positive slopes. -/

namespace Obstructions.System
variable {S : Type} {G : System S} {s t : S} {q c : Real}

structure Levels (G : System S) where
  lo : S -> Real
  hi : S -> Real
  nonneg : forall s, 0 <= lo s
  lt : forall s, lo s < hi s
  first : forall {s x}, Membership.mem (G.vals s) x ->
    Membership.mem (G.vals s) (lo s) /\ lo s <= x
  second : forall {s x}, Membership.mem (G.vals s) x -> lo s < x ->
    Membership.mem (G.vals s) (hi s) /\ hi s <= x

private theorem first_nat (D : Set Real)
    (hn : forall x, Membership.mem D x -> exists k : Nat, x = k) (he : D.Nonempty) :
    exists y, Membership.mem D y /\ forall x, Membership.mem D x -> y <= x := by
  classical
  have hp : exists n : Nat, Membership.mem D (n : Real) := by
    refine Exists.elim he ?_
    intro x hx
    refine Exists.elim (hn x hx) ?_
    intro n eq
    exact Exists.intro n (by rwa [<- eq])
  refine Exists.intro _ (And.intro (Nat.find_spec hp) ?_)
  intro x hx
  refine Exists.elim (hn x hx) ?_
  intro n eq
  subst x
  exact Nat.cast_le.mpr (Nat.find_min' hp hx)

private theorem bounds (hG : G.Valid) (s : S) :
    exists a b : Real, 0 <= a /\ a < b /\
    (forall x, Membership.mem (G.vals s) x -> Membership.mem (G.vals s) a /\ a <= x) /\
    (forall x, Membership.mem (G.vals s) x -> a < x -> Membership.mem (G.vals s) b /\ b <= x) := by
  by_cases he : (G.vals s).Nonempty
  . refine Exists.elim (first_nat _ (fun _ => nat_val hG) he) ?_
    intro a ha
    have hmin := fun x hx => And.intro ha.1 (ha.2 x hx)
    let D := {x | Membership.mem (G.vals s) x /\ a < x}
    by_cases hd : D.Nonempty
    . refine Exists.elim (first_nat D (fun _ h => nat_val hG h.1) hd) ?_
      intro b hb
      refine Exists.intro a (Exists.intro b (And.intro (val_nonneg hG ha.1)
        (And.intro hb.1.2 (And.intro hmin ?_))))
      exact fun x hx ax => And.intro hb.1.1 (hb.2 x (And.intro hx ax))
    refine Exists.intro a (Exists.intro (a+1) (And.intro (val_nonneg hG ha.1)
      (And.intro (lt_add_one _) (And.intro hmin ?_))))
    exact fun x hx ax => (hd (Exists.intro x (And.intro hx ax))).elim
  refine Exists.intro 0 (Exists.intro 1 (And.intro le_rfl (And.intro zero_lt_one ?_)))
  exact And.intro (fun x hx => (he (Exists.intro x hx)).elim)
    (fun x hx => (he (Exists.intro x hx)).elim)

theorem levels_exist (hG : G.Valid) : Nonempty (Levels G) := by
  choose a b h using bounds hG
  exact Nonempty.intro {
    lo := a
    hi := b
    nonneg := fun s => (h s).1
    lt := fun s => (h s).2.1
    first := fun {s x} => (h s).2.2.1 x
    second := fun {s x} => (h s).2.2.2 x
  }

theorem bounded_sparse (L : CountLemmas) (hG : G.Valid) (hb : BddAbove (G.vals s)) :
    Sparse (G.vals s) := by
  refine Exists.elim hb ?_
  intro b h
  refine Exists.elim (exists_nat_gt b) ?_
  intro k hk
  apply L.finite
  refine (Set.finite_range (fun i : Fin k => (i.val : Real))).subset ?_
  intro x hx
  refine Exists.elim (nat_val hG hx) ?_
  intro n eq
  subst x
  exact Exists.intro (Fin.mk n (Nat.cast_lt.mp (lt_of_le_of_lt (h hx) hk))) rfl

theorem slope_nonneg (hG : G.Valid) (h : Not (BddAbove (G.vals s))) (p : G.Arrow s t q c) :
    0 <= q := by
  by_contra! hq
  apply h
  refine Exists.intro (c / (-q)) ?_
  intro n hn
  apply le_of_mul_le_mul_right _ (neg_pos.mpr hq)
  have hnq := hq.ne
  have eq : c / (-q) * (-q) = c := by field_simp
  rw [eq]
  linarith [val_nonneg hG (p.maps hn)]

theorem nat_gap (hG : G.Valid) {x y} (hx : Membership.mem (G.vals t) x)
    (hy : Membership.mem (G.vals t) y) (hlt : x < y) : x + 1 <= y := by
  refine Exists.elim (nat_val hG hx) ?_
  intro a ha
  refine Exists.elim (nat_val hG hy) ?_
  intro b hb
  subst x y
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp hlt)

theorem Levels.representatives (A : Levels G) (hG : G.Valid) (s : S) :
    exists K : Real, 1 <= K /\ forall (t : S) (q c x : Real),
      G.Arrow s t q c -> Membership.mem (G.vals s) x ->
      exists y, Membership.mem (G.vals s) y /\ (y = x \/ y = A.lo s) /\
        q * y + c = q * x + c /\ y <= K * (1 + (q * x + c)) := by
  by_cases hb : BddAbove (G.vals s)
  . refine Exists.elim hb ?_
    intro b h
    refine Exists.intro (max 1 b) (And.intro (le_max_left _ _) ?_)
    intro t q c x p hx
    have h0 := val_nonneg hG (p.maps hx)
    refine Exists.intro x (And.intro hx (And.intro (Or.inl rfl) (And.intro rfl ?_)))
    exact le_trans (le_trans (h hx) (le_max_right _ _))
      (le_mul_of_one_le_right (le_trans zero_le_one (le_max_left _ _)) (le_add_of_nonneg_right h0))
  have hlo := A.nonneg s
  have hhi := A.lt s
  refine Exists.intro (1 + A.hi s) (And.intro (by linarith) ?_)
  intro t q c x p hx
  have h0 := val_nonneg hG (p.maps hx)
  have h1 := A.first hx
  have low : A.lo s <= (1 + A.hi s) * (1 + (q * x + c)) :=
    le_trans (by linarith : A.lo s <= 1 + A.hi s)
      (le_mul_of_one_le_right (by linarith) (le_add_of_nonneg_right h0))
  rcases (slope_nonneg hG hb p).eq_or_lt with hz | hq
  . refine Exists.intro (A.lo s) (And.intro h1.1 (And.intro (Or.inr rfl) (And.intro ?_ low)))
    simp [<- hz]
  refine Exists.intro x (And.intro hx (And.intro (Or.inl rfl) (And.intro rfl ?_)))
  rcases h1.2.eq_or_lt with e | hl
  . exact le_trans (le_of_eq e.symm) low
  have h2 := A.second hx hl
  have gap := nat_gap hG (p.maps h1.1) (p.maps h2.1)
    (add_lt_add_left (mul_lt_mul_of_pos_left hhi hq) _)
  have grow : 1 <= q * (A.hi s - A.lo s) := by linarith
  have hmin := val_nonneg hG (p.maps h1.1)
  have a := mul_le_mul_of_nonneg_right grow (sub_nonneg.mpr h1.2)
  have b := mul_nonneg (sub_nonneg.mpr hhi.le) hmin
  have d := mul_nonneg hlo h0
  linarith

end Obstructions.System
