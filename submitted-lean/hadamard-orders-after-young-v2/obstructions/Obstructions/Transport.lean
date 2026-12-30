import Obstructions.Levels

/-! Transport a common fixed value between states in a minimal component. -/

namespace Obstructions.System
variable {S : Type} {G : System S} {s t r : S} {a b c q : Real}

structure Component (A : Levels G) where
  inside : S -> Prop
  nonempty : exists s, inside s
  bad : forall {s}, inside s -> Not (Sparse (G.vals s))
  mu : S -> Real
  lower : forall s, mu s <= A.lo s
  edge : forall {s t q c}, inside t -> Not (Sparse (G.vals s)) ->
    G.Arrow s t q c -> 0 < q -> inside s /\ q * mu s + c = mu t

private theorem minimal [Fintype S] (bad : exists s, Not (Sparse (G.vals s))) :
    exists r, Not (Sparse (G.vals r)) /\
      forall s, Not (Sparse (G.vals s)) -> G.Path s r -> G.Path r s := by
  classical
  let prev := fun r => Finset.univ.filter (fun s => G.Path s r)
  have he : exists n : Nat, exists r, Not (Sparse (G.vals r)) /\ (prev r).card = n :=
    bad.elim fun r hr => Exists.intro _ (Exists.intro r (And.intro hr rfl))
  refine Exists.elim (Nat.find_spec he) ?_
  intro r hr
  refine Exists.intro r (And.intro hr.1 ?_)
  intro s hs p
  have le : (prev r).card <= (prev s).card := by
    rw [hr.2]
    exact Nat.find_min' he (Exists.intro s (And.intro hs rfl))
  have eq : prev s = prev r := by
    refine Finset.eq_of_subset_of_card_le ?_ le
    intro u hu
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
      (((Finset.mem_filter.mp hu).2).trans p))
  have hm : Membership.mem (prev s) r := by
    rw [eq]
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Path.refl G r))
  exact (Finset.mem_filter.mp hm).2

private theorem anchor (L : CountLemmas) (hc : CenterClaim)
    (hr : Not (Sparse (G.vals r))) :
    exists m : Real, (forall x, Membership.mem (G.vals r) x -> m <= x) /\
      forall q c, 0 < q -> G.Arrow r r q c -> q * m + c = m := by
  let X := {x | G.Reach r x}
  have he : X.Nonempty := by
    by_contra h
    apply hr
    apply L.finite
    have eq : G.vals r = ({} : Set Real) := by
      ext n
      apply iff_of_false _ (Set.notMem_empty _)
      intro hn
      exact Exists.elim hn (fun x hx => h (Exists.intro x hx.1))
    rw [eq]
    exact Set.finite_empty
  refine Exists.elim (hc X (G.h r) he (G.quad r) (G.bounded r)) ?_
  intro m hm
  refine Exists.intro m (And.intro ?_ ?_)
  . intro x hx
    refine Exists.elim hx ?_
    intro v hv
    rw [<- hv.2]
    exact hm.1 _ hv.1
  intro q c hq p
  refine Exists.elim p ?_
  intro f hf
  exact hm.2 f q c hq (fun _ h => (hf _ h).1) (fun _ h => (hf _ h).2)

private theorem transport (A : Levels G) {m : Real}
    (hl : forall x, Membership.mem (G.vals r) x -> m <= x)
    (hf : forall q c, 0 < q -> G.Arrow r r q c -> q * m + c = m)
    (he : (G.vals r).Nonempty) (there : G.Path r s) (back : G.Path s r) :
    exists u, u <= A.lo s /\ forall q c, 0 < q -> G.Arrow r s q c -> q * m + c = u := by
  refine Exists.elim there ?_
  intro a ha
  refine Exists.elim ha ?_
  intro b hb
  refine Exists.elim back ?_
  intro d hd
  refine Exists.elim hd ?_
  intro e h
  have loop : forall q c, 0 < q -> G.Arrow r s q c -> d * (q * m + c) + e = m := by
    intro q c hq p
    rw [mul_add, <- mul_assoc, add_assoc]
    exact hf _ _ (mul_pos h.1 hq) (h.2.comp p)
  refine Exists.intro (a * m + b) (And.intro ?_ ?_)
  . refine Exists.elim he ?_
    intro n hn
    have lo := h.2.maps (A.first (hb.2.maps hn)).1
    have le : d * (a * m + b) + e <= d * A.lo s + e :=
      le_trans (loop _ _ hb.1 hb.2).le (hl _ lo)
    exact le_of_mul_le_mul_left (le_of_add_le_add_right le) h.1
  intro q c hq p
  have eq := (loop _ _ hq p).trans (loop _ _ hb.1 hb.2).symm
  have e1 := add_right_cancel eq
  exact le_antisymm (le_of_mul_le_mul_left e1.le h.1) (le_of_mul_le_mul_left e1.ge h.1)

theorem component_exists [Fintype S] (A : Levels G) (L : CountLemmas) (hc : CenterClaim)
    (bad : exists s, Not (Sparse (G.vals s))) : Nonempty (Component A) := by
  classical
  refine Exists.elim (minimal bad) ?_
  intro r hr
  refine Exists.elim (anchor L hc hr.1) ?_
  intro m hm
  let C := fun s => Not (Sparse (G.vals s)) /\ G.Path s r
  have he : (G.vals r).Nonempty := by
    by_contra h
    exact hr.1 (L.finite (by rw [Set.not_nonempty_iff_eq_empty.mp h]; exact Set.finite_empty))
  have chooseCenter : forall s, exists u, u <= A.lo s /\
      (C s -> forall q c, 0 < q -> G.Arrow r s q c -> q * m + c = u) := by
    intro s
    by_cases h : C s
    . refine Exists.elim (transport A hm.1 hm.2 he (hr.2 s h.1 h.2) h.2) ?_
      intro u hu
      exact Exists.intro u (And.intro hu.1 (fun _ => hu.2))
    exact Exists.intro (A.lo s) (And.intro le_rfl (fun h' => (h h').elim))
  choose mu hmu using chooseCenter
  refine Nonempty.intro {
    inside := C
    nonempty := Exists.intro r (And.intro hr.1 (Path.refl _ _))
    bad := fun h => h.1
    mu := mu
    lower := fun s => (hmu s).1
    edge := ?_
  }
  intro s t q c ht hs p hq
  have edge : G.Path s t := Exists.intro q (Exists.intro c (And.intro hq p))
  have mem : C s := And.intro hs (edge.trans ht.2)
  refine And.intro mem ?_
  refine Exists.elim (hr.2 s hs mem.2) ?_
  intro a ha
  refine Exists.elim ha ?_
  intro b hb
  rw [<- (hmu s).2 mem a b hb.1 hb.2, mul_add, <- mul_assoc, add_assoc]
  exact (hmu t).2 ht _ _ (mul_pos hq hb.1) (p.comp hb.2)

end Obstructions.System
