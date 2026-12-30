module

public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace Young

variable {J L : Type} [Fintype L] [DecidableEq L]

abbrev PatternFiber (S : J -> Finset L) (T : Finset L) := {j // S j = T}

def BalancedCounts [Fintype J] (S : J -> Finset L) : Prop :=
  forall T, Fintype.card (PatternFiber S T) = Fintype.card (PatternFiber S (compl T))

namespace BalancedCounts

variable {S : J -> Finset L} {z : L}

abbrev Front (z : L) := {T : Finset L // Membership.mem T z}

/-- Each pair is named by its row containing z, grouped by pattern. -/
abbrev Index (S : J -> Finset L) (z : L) :=
  Sigma fun T : Front z => PatternFiber S T.val

abbrev Choices (S : J -> Finset L) (z : L) :=
  (T : Front z) -> Equiv (PatternFiber S T.val) (PatternFiber S (compl T.val))

/-- Use each bijection in just one direction. Its inverse recovers the pair. -/
def assemble (m : Choices S z) : Equiv (Prod (Index S z) Bool) J :=
  let left : Equiv (Index S z) {j // Membership.mem (S j) z} :=
    Equiv.sigmaSubtypeFiberEquivSubtype S (fun _ => Iff.rfl)
  let right : Equiv (Index S z) {j // Not (Membership.mem (S j) z)} :=
    (Equiv.sigmaCongrRight (fun T : Front z =>
      (m T).trans (Equiv.subtypeEquivRight (q := fun j => compl (S j) = T.val)
        (fun _ => eq_comm.trans compl_eq_comm.symm)))).trans
      (Equiv.sigmaSubtypeFiberEquivSubtype (fun j => compl (S j))
        (q := fun T => Membership.mem T z) (fun _ => Finset.mem_compl.symm))
  (Equiv.prodComm _ _).trans ((Equiv.boolProdEquivSum _).trans
    ((Equiv.sumCongr left right).trans (Equiv.sumCompl _)))

theorem first (m : Choices S z) (i : Index S z) :
    assemble m (i, false) = i.2.val := rfl

theorem second (m : Choices S z) (i : Index S z) :
    assemble m (i, true) = (m i.1 i.2).val := rfl

theorem complementary (m : Choices S z) (i : Index S z) :
    S (assemble m (i, true)) = compl (S (assemble m (i, false))) := by
  rw [first, second, i.2.property]
  exact (m i.1 i.2).property

variable [Fintype J]

noncomputable def choose (h : BalancedCounts S) (z : L) : Choices S z :=
  fun T => Fintype.equivOfCardEq (h T.val)

theorem exists_pairs (h : BalancedCounts S) (z : L) {k : Nat}
    (rows : Fintype.card J = 2 * k) :
    Exists fun e : Equiv (Prod (Fin k) Bool) J =>
      forall i, And (Membership.mem (S (e (i, false))) z)
        (S (e (i, true)) = compl (S (e (i, false)))) := by
  let m := h.choose z
  have hc := Fintype.card_congr (assemble m)
  rw [Fintype.card_prod, Fintype.card_bool, rows, Nat.mul_comm 2] at hc
  let d := (Fintype.equivFinOfCardEq (Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hc)).symm
  refine Exists.intro ((Equiv.prodCongr d (Equiv.refl Bool)).trans (assemble m)) ?_
  intro i
  refine And.intro ?_ (complementary m (d i))
  change Membership.mem (S (d i).2.val) z
  rw [(d i).2.property]
  exact (d i).1.property

end BalancedCounts
end Young
