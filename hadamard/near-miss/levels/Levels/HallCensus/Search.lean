module

public import Levels.HallCensus.Equivalence
import Mathlib.Tactic

/-! A partial pattern that fails to embed excludes equivalence. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus

variable {X Y : M} {r : P}

theorem Matches.inverse (h : Matches X Y r) : Matches Y X r.symm := by
  constructor
  . intro i
    simpa using (h.sides (r.symm i)).symm
  . intro i
    apply r.injective
    rw [<- h.fields,r.apply_symm_apply,r.apply_symm_apply]
  intro i j
  simpa using (h.entries (r.symm i) (r.symm j)).symm

def fits (X Y : M) (i j : I) (p : Prod I I) : Bool :=
  decide (Iff (i = p.1) (j = p.2)) &&
  decide (Iff (field i = field p.1) (field j = field p.2)) &&
  (X i p.1 == Y j p.2) && (X p.1 i == Y p.2 j)

def search (X Y : M) : List I -> List (Prod I I) -> Bool
  | [], _ => true
  | i::is, seen => (List.finRange 20).any fun j =>
    decide (Iff (j.val < 4) (i.val < 4)) &&
      seen.all (fits X Y i j) && search X Y is ((i,j)::seen)

theorem Matches.search_ok (h : Matches X Y r) (xs : List I) (seen : List (Prod I I))
    (ok : forall x, Membership.mem seen x -> x.2 = r x.1) : search X Y xs seen = true := by
  induction xs generalizing seen with
  | nil => rfl
  | cons i is ih =>
    rw [search]
    apply List.any_eq_true.mpr
    refine Exists.intro (r i) (And.intro (by simp) ?_)
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine And.intro (And.intro (h.sides _) (List.all_eq_true.mpr ?_)) (ih _ ?_)
    . intro x hx
      simp [fits,ok x hx,h.entries,h.fields,r.injective.eq_iff]
    intro x hx
    rcases List.mem_cons.mp hx with a|b
    . subst x; rfl
    exact ok _ b

theorem distinct (hx : Aligned X) (hy : Aligned Y) {xs : List I}
    (no : search X Y xs [] = false) :
    And (Not (Equivalent X Y)) (Not (Equivalent Y X)) := by
  have e : Not (Exists fun r => Matches X Y r) := by
    intro h
    cases h with | intro r hr =>
      have ok := hr.search_ok xs [] (by simp)
      rw [no] at ok
      contradiction
  constructor
  . intro h
    cases equivalence hx hy h with | intro r hr =>
      exact e (Exists.intro _ hr.inverse)
  intro h
  exact e (equivalence hy hx h)

end NearMiss.Levels.HallCensus
