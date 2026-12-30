import Masks.Basis
import Masks.Existence
import Mathlib.Data.Finset.Lattice.Fold

/-! The extremal quantities for all labelled targets. -/

namespace Masks
open Finset
open scoped Classical
noncomputable section

def U (n : Nat) : Nat :=
  (Finset.univ.filter (fun M : Mask n => Safe M)).sup Finset.card

def Umin (n : Nat) : Nat :=
  (Finset.univ.filter (fun M : Mask n => MinSafe M)).sup Finset.card

variable {n : Nat} {M : Mask n}

theorem safe_iff_visible :
    Safe M <-> forall H Y : Mat n, H.IsHadamard -> Y.IsHadamard ->
      (forall i j, Not (Membership.mem M (i,j)) -> H i j = Y i j) -> H = Y := by
  constructor
  . intro h H Y hH hY eq
    apply h H Y hH hY
    intro p hp
    by_contra he
    have hx := eq p.1 p.2 he
    exact mem_cells.mp hp (by simp [hx])
  . intro h H Y hH hY sub
    apply h H Y hH hY
    intro i j hij
    by_contra he
    apply hij
    exact sub (mem_cells.mpr (by simp [he, sub_eq_zero]))

theorem Safe.minSafe (h : Safe M) : MinSafe M := fun H Y a b _ => h H Y a b

theorem Safe.card_le (h : Safe M) : M.card <= U n :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr (And.intro (mem_univ M) h))

theorem U_le_Umin (n : Nat) : U n <= Umin n := by
  apply Finset.sup_mono
  intro M hm
  exact mem_filter.mpr (And.intro (mem_univ M) (Safe.minSafe (mem_filter.mp hm).2))

theorem Umin_attained (n : Nat) : exists M : Mask n, MinSafe M /\ Umin n = M.card := by
  let F := univ.filter (fun M : Mask n => MinSafe M)
  have hz : Safe (EmptyCollection.emptyCollection : Mask n) :=
    safe_iff_visible.mpr fun H Y _ _ he => Matrix.ext fun i j => he i j (by simp)
  have hf : F.Nonempty := Exists.intro _ (mem_filter.mpr (And.intro (mem_univ _) hz.minSafe))
  cases Finset.exists_mem_eq_sup F hf Finset.card
  rename_i M hm
  exact Exists.intro M (And.intro (mem_filter.mp hm.1).2 hm.2)

/-- The lower half of the theorem does not require existence at the given order. -/
theorem U_lower (hn : 2 <= n) :
    (n : Real)^2 / (4608 * (Real.log n)^2) <= U n := by
  cases lower_bound sparseRows hn
  rename_i M hm
  exact le_trans hm.2 (by exact_mod_cast hm.1.card_le)

/-- The finite form used before taking a floor. -/
theorem fixed_square {r : Nat} (hn : 0 < n) (hr : r <= n)
    (hlog : 3 * (r : Real) * Real.log (2 * (n : Real)^2 + 1) <= n * Real.log 2) :
    exists M : Mask n, Safe M /\ r^2 <= 2 * M.card :=
  half_square sparseRows hn hr hlog

theorem fixed_count {A : Type} [Fintype A] {d r : Nat} (hn : 0 < n)
    {R C : Finset (Fin n)} (hr : R.card = r) (hc : C.card = r)
    (f : A -> Mat n) (hf : Function.Injective f)
    (hd : forall i, IsDifference R C d (f i)) :
    Fintype.card A <= (2 * n^2 + 1) ^ (2 * (r * d / n)) :=
  count_differences sparseRows hn hr hc f hf hd

theorem fixed_bases {H Y : Mat n} (hn : 0 < n)
    (h : H.IsHadamard) (g : Y.IsHadamard) {R C : Finset (Fin n)}
    (hc : cells (delta H Y) <= R.product C) :
    (exists I, RowBasis (delta H Y) I /\
      n * (rowCells (delta H Y) I).card <= C.card * (cells (delta H Y)).card) /\
    (exists J, RowBasis (delta H Y).transpose J /\
      n * (rowCells (delta H Y).transpose J).card <= R.card * (cells (delta H Y)).card) :=
  sparse_bases sparseRows hn h g hc


/-- Count the full set of signed differences, including its finiteness. -/
theorem difference_count {d r : Nat} (hn : 0 < n)
    {R C : Finset (Fin n)} (hr : R.card = r) (hc : C.card = r) :
    Finite {D : Mat n // IsDifference R C d D} /\
    Nat.card {D : Mat n // IsDifference R C d D} <= (2*n^2+1)^(2*(r*d/n)) /\
    (0 < d -> (exists D, IsDifference R C d D) -> 1 <= r*d/n) := by
  let A := {D : Mat n // IsDifference R C d D}
  choose w hw using fun i : A => record_exists sparseRows hn hr hc i.property
  have hi : Function.Injective w := by
    intro i j h
    have a := hw i
    rw [h] at a
    exact Subtype.ext (a.unique (hw j))
  have hfinite : Finite A := Finite.of_injective w hi
  refine And.intro hfinite (And.intro ?_ ?_)
  . have : Fintype A := Fintype.ofFinite A
    change Nat.card A <= _
    rw [Nat.card_eq_fintype_card]
    exact fixed_count hn hr hc (fun i : A => i.val) Subtype.val_injective (fun i => i.property)
  . intro hd h
    cases h
    rename_i D hD
    exact (hw (Subtype.mk D hD)).pos (card_cells_pos.mp (by rw [hD.1]; exact hd))

end
end Masks
