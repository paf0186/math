module

public import TwoPair.Interpolation
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle lengths, including fixed points

Use the quotient by the same-cycle relation. This keeps one-point
cycles, which matter to the counting formula.
-/

@[expose] public section

noncomputable section
namespace TwoPair.Bin.Cycles

open Finset Equiv Equiv.Perm
open scoped Classical

variable {X : Type} [Fintype X] (p : Equiv.Perm X)

def Idx := Quotient (SameCycle.setoid p)
instance : Fintype (Idx p) := by unfold Idx; exact Fintype.ofFinite _
def idx (x : X) : Idx p := Quotient.mk _ x
def rep (i : Idx p) : X := Quotient.out i
omit [Fintype X] in
theorem rep_eq (i : Idx p) : idx p (rep p i) = i := Quotient.out_eq i
omit [Fintype X] in
theorem idx_iff {x y : X} : idx p x = idx p y ↔ p.SameCycle x y := Quotient.eq
omit [Fintype X] in
theorem idx_apply (x : X) : idx p (p x) = idx p x :=
  (idx_iff p).mpr (SameCycle.rfl.apply_left)

def orbit (i : Idx p) : Finset X := univ.filter (fun x => idx p x = i)
def degree (i : Idx p) : ℕ := (orbit p i).card
theorem mem_iff (i : Idx p) (x : X) : x ∈ orbit p i ↔ idx p x = i := by simp [orbit]

theorem deg_pos (i : Idx p) : 0 < degree p i :=
  card_pos.mpr ⟨_, (mem_iff p i _).mpr (rep_eq p i)⟩

theorem partition : ∑ i, degree p i = Fintype.card X := by
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv (idx p))
  rw [Fintype.card_sigma] at e
  rw [← e]
  apply Fintype.sum_congr
  intro i
  exact (Fintype.card_subtype _).symm

theorem cyc (i : Idx p) : p.IsCycleOn (orbit p i) := by
  have h (x : X) : p x ∈ (orbit p i : Set X) ↔ x ∈ (orbit p i : Set X) := by
    simp [mem_iff, idx_apply]
  constructor
  · refine ⟨fun x hx => (h x).mpr hx, p.injective.injOn, ?_⟩
    intro y hy
    exact ⟨p.symm y,(h _).mp (by simpa),p.apply_symm_apply y⟩
  · intro x hx y hy
    exact (idx_iff p).mp (((mem_iff p i x).mp hx).trans ((mem_iff p i y).mp hy).symm)

theorem period (i : Idx p) : (p ^ degree p i) (rep p i) = rep p i :=
  (cyc p i).pow_card_apply ((mem_iff p i _).mpr (rep_eq p i))

theorem reach (x : X) : ∃ j : ℕ, (p ^ j) (rep p (idx p x)) = x :=
  ((idx_iff p).mp (rep_eq p (idx p x))).exists_nat_pow_eq

end TwoPair.Bin.Cycles
