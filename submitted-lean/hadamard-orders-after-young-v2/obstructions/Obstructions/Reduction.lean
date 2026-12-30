import Obstructions.Factors

/-! Each nonminimal output, after normalization, is a product of individual factors. -/

namespace Obstructions.System
variable {S : Type} {G : System S} {A : Levels G}

namespace Component
variable (P : Component A)

private theorem ratio {s t : S} {q c n : Real}
    (eq : q * P.mu s + c = P.mu t) :
    P.scale t (q * n + c) = P.scale t (q * A.hi s + c) * P.scale s n := by
  have h1 := (P.unit_pos s).ne'
  have h2 := (P.unit_pos t).ne'
  have e : A.hi s - P.mu s = P.unitAt s := rfl
  have f (x : Real) : q * x + c - P.mu t = q * (x - P.mu s) := by
    rw [<- eq]
    ring
  unfold scale
  rw [f, f, e]
  field_simp

private theorem extract (L : CountLemmas) (hG : G.Valid) {s t : S} {q c n : Real}
    (ht : P.inside t) (bad : Not (Sparse (G.vals s))) (p : G.Arrow s t q c)
    (hn : Membership.mem (G.vals s) n)
    (hi : P.inside s -> Membership.mem P.products (P.scale s n))
    (h : A.lo t < q * n + c)
    (rest : A.lo t < q * A.hi s + c ->
      Membership.mem P.products (P.scale t (q * A.hi s + c))) :
    Membership.mem P.products (P.scale t (q * n + c)) := by
  have hb : Not (BddAbove (G.vals s)) := fun b => bad (bounded_sparse L hG b)
  rcases (slope_nonneg hG hb p).eq_or_lt with hz | hq
  . subst q
    simpa using rest (by simpa using h)
  have edge := P.edge ht bad p hq
  have hmin := (A.first (p.maps (A.first hn).1)).2
  have hnew := lt_of_le_of_lt hmin (add_lt_add_left (mul_lt_mul_of_pos_left (A.lt s) hq) c)
  rw [P.ratio edge.2]
  exact (Submonoid.closure P.factors).mul_mem (rest hnew) (hi edge.1)

private theorem rule_products (L : CountLemmas) (hG : G.Valid) (j : Fin G.size)
    (ht : P.inside (G.rule j).dst) (I : Finset (Fin (G.rule j).arity))
    (x : Fin (G.rule j).arity -> Real)
    (hx : forall i, Membership.mem (G.vals ((G.rule j).src i)) (x i))
    (hs : forall i, Not (Membership.mem I i) -> Membership.mem (A.small ((G.rule j).src i)) (x i))
    (ih : forall i, Membership.mem I i -> P.inside ((G.rule j).src i) ->
      A.lo ((G.rule j).src i) < x i -> Membership.mem P.products (P.scale ((G.rule j).src i) (x i)))
    (h : A.lo (G.rule j).dst < (G.rule j).length x) :
    Membership.mem P.products (P.scale (G.rule j).dst ((G.rule j).length x)) := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    apply P.single (rule_val hG j hx) h
    exact Or.inr (Exists.intro j (Exists.intro x (And.intro rfl (fun i => hs i (by simp)))))
  | @insert i I hi ind =>
    have hsmall : forall k, Ne k i -> Not (Membership.mem I k) ->
        Membership.mem (A.small ((G.rule j).src k)) (x k) :=
      fun k e hk => hs k (by simpa [e] using hk)
    have hrest := fun k (hk : Membership.mem I k) => ih k (Finset.mem_insert_of_mem hk)
    by_cases small : Membership.mem (A.small ((G.rule j).src i)) (x i)
    . apply ind x hx _ hrest h
      intro k hk
      by_cases e : k = i
      . subst k
        exact small
      exact hsmall k e hk
    have bad : Not (Sparse (G.vals ((G.rule j).src i))) :=
      fun sp => small (And.intro (hx i) (fun nope => (nope sp).elim))
    have lt := lt_of_le_of_ne (A.first (hx i)).2
      (fun e => small (And.intro (hx i) (fun _ => Or.inl e.symm)))
    have hb := (A.second (hx i) lt).1
    refine Exists.elim (freeze hG j i hx) ?_
    intro q hq
    refine Exists.elim hq ?_
    intro c hc
    rw [hc.2.1] at h
    rw [hc.2.1]
    apply P.extract L hG ht bad hc.1 (hx i)
      (fun hin => ih i (Finset.mem_insert_self i I) hin lt) h
    rw [<- hc.2.2]
    intro hnew
    refine ind _ ?_ ?_ ?_ hnew
    . intro k
      by_cases e : k = i
      . subst k
        simpa
      rw [Function.update_of_ne e]
      exact hx k
    . intro k hk
      by_cases e : k = i
      . subst k
        rw [Function.update_self]
        exact And.intro hb (fun _ => Or.inr rfl)
      rw [Function.update_of_ne e]
      exact hsmall k e hk
    intro k hk
    have e : Ne k i := fun eq => hi (by rwa [<- eq])
    rw [Function.update_of_ne e]
    exact hrest k hk

theorem normalized (L : CountLemmas) (hG : G.Valid) {s : S} {v : Vec (G.dim s)}
    (hv : G.Reach s v) (ht : P.inside s) (h : A.lo s < G.h s v) :
    Membership.mem P.products (P.scale s (G.h s v)) := by
  induction hv with
  | base s x hx =>
    exact P.single (Exists.intro x (And.intro (.base s x hx) rfl)) h
      (Or.inl (Exists.intro s (Exists.intro x (And.intro hx rfl))))
  | step j v hv ih =>
    rw [hG.identity j v hv] at h
    rw [hG.identity j v hv]
    exact P.rule_products L hG j ht Finset.univ _
      (fun i => Exists.intro _ (And.intro (hv i) rfl))
      (fun i hi => (hi (Finset.mem_univ _)).elim) (fun i _ => ih i) h

theorem impossible [Fintype S] (L : CountLemmas) (hG : G.Valid) (hc : ProductsClaim) :
    IsEmpty (Component A) := by
  constructor
  intro Q
  refine Exists.elim Q.nonempty ?_
  intro s hs
  apply Q.bad hs
  refine L.mono (L.union (L.finite (Set.finite_singleton (A.lo s)))
    (L.linear Q.products _ (Q.mu s) (Q.products_sparse L hG hc) (Q.unit_pos s))) ?_
  intro x hx
  rcases (A.first hx).2.eq_or_lt with e | h
  . exact Or.inl e.symm
  have hm : Membership.mem Q.products (Q.scale s x) := by
    refine Exists.elim hx ?_
    intro v hv
    rw [<- hv.2] at h
    rw [<- hv.2]
    exact Q.normalized L hG hv.1 hs h
  refine Or.inr (Exists.intro _ (And.intro hm ?_))
  have hq := (Q.unit_pos s).ne'
  unfold scale
  field_simp
  ring

end Component

theorem sparse_of_inputs [Fintype S] (L : CountLemmas) (hc : CenterClaim)
    (hp : ProductsClaim) (hG : G.Valid) : Sparse G.lengths := by
  refine L.family G.vals ?_
  intro s
  by_contra h
  refine Nonempty.elim (levels_exist hG) ?_
  intro A
  exact (component_exists A L hc (Exists.intro s h)).elim
    (Component.impossible (A := A) L hG hp).false

end Obstructions.System
