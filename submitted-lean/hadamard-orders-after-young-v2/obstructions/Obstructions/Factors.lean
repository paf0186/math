import Obstructions.Transport

/-! Count the factors from rules with only two choices at each nonsparse input. -/

namespace Obstructions.System
variable {S : Type} {G : System S} (A : Levels G)

def Levels.small (s : S) : Set Real :=
  {x | Membership.mem (G.vals s) x /\
    (Not (Sparse (G.vals s)) -> Or (x = A.lo s) (x = A.hi s))}

def Levels.outputs (j : Fin G.size) : Set Real :=
  {y | exists x, (G.rule j).length x = y /\
    forall i, Membership.mem (A.small ((G.rule j).src i)) (x i)}

def Levels.pool : Set Real :=
  {y | Or (exists s, Membership.mem (Set.image (G.h s) (G.seed s)) y)
    (exists j, Membership.mem (A.outputs j) y)}

theorem Levels.small_sparse (L : CountLemmas) (s : S) : Sparse (A.small s) := by
  by_cases h : Sparse (G.vals s)
  . exact L.mono h (fun _ hx => hx.1)
  have hf : ({A.lo s, A.hi s} : Set Real).Finite :=
    (Set.finite_singleton _).insert _
  exact L.mono (L.finite hf) (fun _ hx => hx.2 h)

theorem Levels.outputs_sparse (L : CountLemmas) (hG : G.Valid) (j : Fin G.size) :
    Sparse (A.outputs j) := by
  choose K hk using A.representatives hG
  refine L.image (fun i => A.small ((G.rule j).src i)) _ (G.rule j).length
    (fun i => K ((G.rule j).src i)) (fun i => A.small_sparse L _) (fun i => (hk _).1) ?_
  intro y hy
  have claim : forall I : Finset (Fin (G.rule j).arity),
      exists x, (G.rule j).length x = y /\
      (forall i, Membership.mem (A.small ((G.rule j).src i)) (x i)) /\
      forall i, Membership.mem I i -> x i <= K ((G.rule j).src i) * (1 + y) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      refine Exists.elim hy ?_
      intro x hx
      exact Exists.intro x (And.intro hx.1 (And.intro hx.2 (by simp)))
    | @insert i I hi ih =>
      refine Exists.elim ih ?_
      intro x hx
      have hv := hx.2.1
      refine Exists.elim (freeze hG j i (x := x) (fun k => (hv k).1)) ?_
      intro q hq
      refine Exists.elim hq ?_
      intro c hc
      refine Exists.elim ((hk _).2 _ q c (x i) hc.1 (hv i).1) ?_
      intro u hu
      refine Exists.intro (Function.update x i u) (And.intro ?_ (And.intro ?_ ?_))
      . exact (hc.2.2 u).trans (hu.2.2.1.trans (hc.2.1.symm.trans hx.1))
      . intro k
        by_cases he : k = i
        . subst k
          rw [Function.update_self]
          refine And.intro hu.1 ?_
          intro hbad
          rcases hu.2.1 with e | e
          . rw [e]
            exact (hv i).2 hbad
          exact Or.inl e
        rw [Function.update_of_ne he]
        exact hv k
      intro k h
      rcases Finset.mem_insert.mp h with he | hmem
      . subst k
        rw [Function.update_self, <- hx.1, hc.2.1]
        exact hu.2.2.2
      have hn : Ne k i := fun e => hi (by rwa [<- e])
      rw [Function.update_of_ne hn]
      exact hx.2.2 k hmem
  refine Exists.elim (claim Finset.univ) ?_
  intro x hx
  exact Exists.intro x (And.intro hx.1
    (fun i => And.intro (hx.2.1 i) (hx.2.2 i (Finset.mem_univ _))))

theorem Levels.pool_sparse [Fintype S] (L : CountLemmas) (hG : G.Valid) :
    Sparse A.pool :=
  L.union (L.family (fun s => Set.image (G.h s) (G.seed s))
    (fun s => L.finite ((G.finite s).image _))) (L.family A.outputs (A.outputs_sparse L hG))

namespace Component
variable {A} (P : Component A)

noncomputable def unitAt (s : S) := A.hi s - P.mu s

noncomputable def scale (s : S) (x : Real) := (x - P.mu s) / P.unitAt s

theorem unit_pos (s : S) : 0 < P.unitAt s :=
  sub_pos.mpr (lt_of_le_of_lt (P.lower s) (A.lt s))

theorem scale_ge_one {s : S} {x} (hx : Membership.mem (G.vals s) x) (h : A.lo s < x) :
    1 <= P.scale s x := by
  have hp := P.unit_pos s
  have he := (A.second hx h).2
  unfold scale
  field_simp
  simpa [unitAt] using he

def factors : Set Real :=
  {z | 1 <= z /\ exists s x, Membership.mem A.pool x /\ P.scale s x = z}

theorem factors_sparse [Fintype S] (L : CountLemmas) (hG : G.Valid) :
    Sparse P.factors := by
  let U := fun s => Set.image (P.scale s) A.pool
  have h : forall s, Sparse (U s) := by
    intro s
    have he : P.scale s = fun x => (1 / P.unitAt s) * x + (-P.mu s / P.unitAt s) := by
      funext x
      unfold scale
      ring
    unfold U
    rw [he]
    exact L.linear _ _ _ (A.pool_sparse L hG) (one_div_pos.mpr (P.unit_pos s))
  exact L.mono (L.family U h) (fun _ hz => hz.2)

def products : Set Real := (Submonoid.closure P.factors : Set Real)

theorem products_sparse [Fintype S] (L : CountLemmas) (hG : G.Valid) (hc : ProductsClaim) :
    Sparse P.products := hc _ (fun _ h => h.1) (P.factors_sparse L hG)

theorem single {s : S} {x} (hx : Membership.mem (G.vals s) x)
    (h : A.lo s < x) (hpool : Membership.mem A.pool x) :
    Membership.mem P.products (P.scale s x) :=
  Submonoid.subset_closure (And.intro (P.scale_ge_one hx h)
    (Exists.intro s (Exists.intro x (And.intro hpool rfl))))

end Component
end Obstructions.System
