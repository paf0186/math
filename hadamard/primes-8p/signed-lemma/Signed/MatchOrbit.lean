import Signed.Basic

/-! The permutation of complementary rows is chosen on each orbit
of the complement and label exchange. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open OddPart
open scoped Classical

def orbitPairs {I : Type} (s : Equiv.Perm I) (p : I -> Prop)
    (hp : forall i, p (s i) <-> Not (p i)) :
    Equiv (Prod {i // p i} Bool) I :=
  let restrict : Equiv {i // p i} {i // Not (p i)} :=
    s.subtypeEquiv (fun i => by
      constructor
      . intro h hn
        exact (hp i).mp hn h
      . intro h
        exact not_not.mp (fun hn => h ((hp i).mpr hn)))
  (Equiv.prodComm _ Bool).trans ((Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr (Equiv.refl {i // p i}) restrict).trans (Equiv.sumCompl p)))

theorem orbitPairs_false {I : Type} (s : Equiv.Perm I) (p : I -> Prop)
    (hp : forall i, p (s i) <-> Not (p i)) (i : {i // p i}) :
    orbitPairs s p hp (i,false) = i.val := rfl

theorem orbitPairs_true {I : Type} (s : Equiv.Perm I) (p : I -> Prop)
    (hp : forall i, p (s i) <-> Not (p i)) (i : {i // p i}) :
    orbitPairs s p hp (i,true) = s i.val := rfl

private theorem even_card_of_free {I : Type} [Fintype I]
    (s : Equiv.Perm I) (inv : Function.Involutive s) (free : forall i, s i <> i) :
    Even (Fintype.card I) := by
  let rank := Fintype.equivFin I
  let p := fun i => rank i < rank (s i)
  have hp (i : I) : p (s i) <-> Not (p i) := by
    dsimp [p]
    rw [inv i, not_lt]
    exact lt_iff_le_and_ne.trans (and_iff_left (rank.injective.ne (free i)))
  have h := Fintype.card_congr (orbitPairs s p hp)
  rw [Fintype.card_prod, Fintype.card_bool] at h
  exact Exists.intro (Fintype.card {i // p i}) (by omega)

theorem odd_pattern_moved {X : Type} [Fintype X] (s : Equiv.Perm X)
    (free : Free s) (p : X -> Prop) (odd : Odd (Fintype.card {x // p x})) :
    (fun x => p (s x)) <> p := by
  intro h
  let t : Equiv.Perm {x // p x} := s.subtypeEquiv (fun x => Iff.of_eq (congrFun h x).symm)
  have hinv (x : {x // p x}) : t (t x) = x := Subtype.ext (free.1 x.val)
  have hfree (x : {x // p x}) : t x <> x :=
    fun hx => free.2 x.val (congrArg Subtype.val hx)
  exact (Nat.not_even_iff_odd.mpr odd) (even_card_of_free t hinv hfree)

private theorem equiv_symm_pattern {I P : Type} {c : P -> P} (hc : Function.Involutive c)
    {f : I -> P} (e : Equiv.Perm I) (he : forall i, f (e i) = c (f i)) (i : I) :
    f (e.symm i) = c (f i) := by
  have h := congrArg c (he (e.symm i))
  rw [hc, Equiv.apply_symm_apply] at h
  exact h.symm

/-- The given rotation matches rows on a two-pattern orbit. On a
four-pattern orbit we match one pair of fibres using e and transport
the matching to the other pair. -/
theorem equivariant_matching {I P : Type} [Fintype P] (f : I -> P)
    (c t : P -> P) (hc : Function.Involutive c) (ht : Function.Involutive t)
    (comm : forall p, c (t p) = t (c p))
    (hcn : forall i, c (f i) <> f i) (htn : forall i, t (f i) <> f i)
    (s e : Equiv.Perm I) (hs : Function.Involutive s)
    (rotate : forall i, f (s i) = t (f i))
    (pair : forall i, f (e i) = c (f i)) :
    Exists fun m : Equiv.Perm I => Function.Involutive m /\
      (forall i, f (m i) = c (f i)) /\ (forall i, m (s i) = s (m i)) := by
  let rank := Fintype.equivFin P
  let r := fun p => (rank p).val
  have ri : Function.Injective r := fun _ _ h => rank.injective (Fin.ext h)
  -- Choose one complement orbit in each four-pattern orbit using its
  -- least rank. The second comparison selects the matching direction.
  let a := fun p => min (r p) (r (c p)) < min (r (t p)) (r (t (c p)))
  let b := fun p => min (r p) (r (t p)) < min (r (c p)) (r (c (t p)))
  -- Here the label action itself goes to the complementary pattern.
  let d := fun p => t p = c p
  have dc (p : P) : d (c p) <-> d p := by
    change t (c p) = c (c p) <-> t p = c p
    rw [<- comm p]
    exact hc.injective.eq_iff
  have dt (p : P) : d (t p) <-> d p := by
    change t (t p) = c (t p) <-> t p = c p
    rw [comm]
    exact ht.injective.eq_iff
  have ac (p : P) : a (c p) <-> a p := by
    simp only [a, hc p, min_comm (r (c p)) (r p), min_comm (r (t (c p))) (r (t p))]
  have bt (p : P) : b (t p) <-> b p := by
    simp only [b, ht p, min_comm (r (t p)) (r p),
      min_comm (r (c (t p))) (r (c p))]
  have at' (i : I) (hd : Not (d (f i))) : a (t (f i)) <-> Not (a (f i)) := by
    dsimp [a]
    rw [comm, ht, ht]
    have h1 := ri.ne (htn i)
    have h2 := ri.ne (Ne.symm hd)
    have h3 : r (f i) <> r (t (c (f i))) := by
      intro h
      exact hd ((congrArg t (ri h)).trans (ht _))
    have h4 := ri.ne (fun h => htn i (hc.injective ((comm _).trans h.symm)))
    omega
  have bc (i : I) (hd : Not (d (f i))) : b (c (f i)) <-> Not (b (f i)) := by
    dsimp [b]
    rw [<- comm, hc, hc]
    have h1 := ri.ne (hcn i)
    have h2 : r (f i) <> r (t (c (f i))) := by
      intro h
      exact hd ((congrArg t (ri h)).trans (ht _))
    rw [<- comm (f i)] at h2
    have h3 := ri.ne hd
    have h4 : r (t (f i)) <> r (c (t (f i))) := by
      intro h
      exact hcn i (ht.injective ((comm (f i)).symm.trans (ri h).symm))
    omega
  let e' := fun p i => if b p then e i else e.symm i
  have ep (p : P) (i : I) : f (e' p i) = c (f i) := by
    by_cases h : b p <;> simp [e', h, pair, equiv_symm_pattern hc e pair]
  have et (p : P) (i : I) : e' (t p) i = e' p i := by
    simp only [e', bt]
  have ec (i j : I) (hd : Not (d (f i))) : e' (c (f i)) (e' (f i) j) = j := by
    by_cases h : b (f i) <;> simp [e', bc i hd, h]
  let m := fun i => if d (f i) then s i else
    if a (f i) then e' (f i) i else s (e' (f i) (s i))
  have m0 (i : I) (hd : d (f i)) : m i = s i := ite_eq_left hd
  have m1 (i : I) (hd : Not (d (f i))) (ha : a (f i)) : m i = e' (f i) i := by
    simp only [m, ite_eq_right hd, ite_eq_left ha]
  have m2 (i : I) (hd : Not (d (f i))) (ha : Not (a (f i))) :
      m i = s (e' (f i) (s i)) := by
    simp only [m, ite_eq_right hd, ite_eq_right ha]
  have mp (i : I) : f (m i) = c (f i) := by
    by_cases hd : d (f i)
    . rw [m0 i hd, rotate]
      exact hd
    . by_cases ha : a (f i)
      . rw [m1 i hd ha, ep]
      . rw [m2 i hd ha, rotate, ep, rotate, comm, ht (c (f i))]
  have mi (i : I) : m (m i) = i := by
    have jd : d (f (m i)) <-> d (f i) := by rw [mp, dc]
    have ja : a (f (m i)) <-> a (f i) := by rw [mp, ac]
    by_cases hd : d (f i)
    . rw [m0 _ (jd.mpr hd), m0 i hd, hs i]
    . have nhd := mt jd.mp hd
      by_cases ha : a (f i)
      . rw [m1 _ nhd (ja.mpr ha), mp, m1 i hd ha, ec i i hd]
      . rw [m2 _ nhd (mt ja.mp ha), mp, m2 i hd ha, hs (e' (f i) (s i)),
          ec i (s i) hd, hs i]
  have ms (i : I) : m (s i) = s (m i) := by
    have jd : d (f (s i)) <-> d (f i) := by rw [rotate, dt]
    by_cases hd : d (f i)
    . rw [m0 _ (jd.mpr hd), m0 i hd]
    . have nhd := mt jd.mp hd
      have ja : a (f (s i)) <-> Not (a (f i)) := by rw [rotate, at' i hd]
      by_cases ha : a (f i)
      . rw [m2 _ nhd (mt ja.mp (not_not.mpr ha)), m1 i hd ha, rotate, et, hs i]
      . rw [m1 _ nhd (ja.mpr ha), m2 i hd ha, rotate, et, hs (e' (f i) (s i))]
  exact Exists.intro (Function.Involutive.toPerm m mi) (And.intro mi (And.intro mp ms))

end Young.Eight.Rows.Signed
