module

public import Levels.HallNormal
import Mathlib.Tactic.Ring

/-! Hall sets at the positive complete bipartite defect level. -/

@[expose] public section
namespace Levels.Hall

open Finset Matrix NearMiss NearMiss.Cutoff

variable {n q : Nat}

/-- The chosen labels put the cut on the small part of the sum type. -/
def Selects (R : Finset (Fin n)) (e : Equiv (Index q) (Fin n)) : Prop :=
  And (forall i : Small, Membership.mem R (e (.inl i)))
    (forall i : Large q, Not (Membership.mem R (e (.inr i))))

private theorem labels_exist (R : Finset (Fin n)) (hR : R.card = 4)
    (hn : n = 4 + 4 * q) : Exists fun e : Equiv (Index q) (Fin n) => Selects R e := by
  let a : Equiv Small {i : Fin n // Membership.mem R i} :=
    Fintype.equivOfCardEq (by simp [hR])
  let b : Equiv (Large q) {i : Fin n // Membership.mem (compl R) i} :=
    Fintype.equivOfCardEq (by simp [hR, hn])
  let c : Equiv {i : Fin n // Membership.mem (compl R) i}
      {i : Fin n // Not (Membership.mem R i)} :=
    Equiv.subtypeEquivRight fun _ => mem_compl
  let e := (Equiv.sumCongr a (b.trans c)).trans (Equiv.sumCompl (Membership.mem R))
  exact Exists.intro e (And.intro (fun i => (a i).property) (fun i => (c (b i)).property))

private theorem Selects.card {R : Finset (Fin n)} {e : Equiv (Index q) (Fin n)}
    (h : Selects R e) : R.card = 4 := by
  let f : Function.Embedding Small (Fin n) := {
    toFun := fun i => e (.inl i)
    inj' := fun _ _ h => Sum.inl.inj (e.injective h) }
  have heq : R = univ.map f := by
    ext j
    constructor
    . intro hj
      cases e.surjective j with
      | intro k hk =>
        subst j
        cases k with
        | inl i => exact mem_map.mpr (Exists.intro i (And.intro (mem_univ _) rfl))
        | inr i => exact (h.2 i hj).elim
    . intro hj
      cases mem_map.mp hj with
      | intro i hi =>
        rw [<- hi.2]
        exact h.1 i
  simp [heq]

private theorem target_on_cut (hn : n = 4 + 4 * q) {R : Finset (Fin n)}
    {er : Equiv (Index q) (Fin n)} (hR : Selects R er) (v : Int) (i j : Index q) :
    target q v i j = (if er i = er j then (n : Int) else 0) +
      (if Iff (Membership.mem R (er i)) (Membership.mem R (er j)) then 0 else v) := by
  rw [target_apply]
  cases i with
  | inl i => cases j with
    | inl j => simp [cross, hn, er.injective.eq_iff, hR.1]
    | inr j => simp [cross, er.injective.eq_iff, hR.1, hR.2]
  | inr i => cases j with
    | inl j => simp [cross, er.injective.eq_iff, hR.1, hR.2]
    | inr j => simp [cross, hn, er.injective.eq_iff, hR.2]

private theorem row_on_cut (X : Mat n) (hn : n = 4 + 4 * q)
    (er ec : Equiv (Index q) (Fin n)) {R : Finset (Fin n)} (hR : Selects R er) (v : Int) :
    Iff (X.submatrix er ec * (X.submatrix er ec).transpose = target q v)
      (forall i j, defect X i j = if Iff (Membership.mem R i) (Membership.mem R j) then 0 else v) := by
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv]
  have h (i j : Index q) :
      Iff ((X * X.transpose).submatrix er er i j = target q v i j)
        (defect X (er i) (er j) =
          if Iff (Membership.mem R (er i)) (Membership.mem R (er j)) then 0 else v) := by
    rw [target_on_cut hn hR, Matrix.submatrix_apply, defect, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    omega
  constructor
  . intro hh i j
    simpa using (h (er.symm i) (er.symm j)).mp
      (congrFun (congrFun hh (er.symm i)) (er.symm j))
  . intro hh
    ext i j
    exact (h i j).mpr (hh _ _)

private theorem grams_on_cuts (X : Mat n) (hn : n = 4 + 4 * q)
    (er ec : Equiv (Index q) (Fin n)) {R C : Finset (Fin n)}
    (hR : Selects R er) (hC : Selects C ec) (v : Int) :
    Iff (Grams (X.submatrix er ec) v)
      (And (forall i j, defect X i j = if Iff (Membership.mem R i) (Membership.mem R j) then 0 else v)
        (forall i j, defect X.transpose i j =
          if Iff (Membership.mem C i) (Membership.mem C j) then 0 else v)) := by
  have hr := row_on_cut X hn er ec hR v
  have hc := row_on_cut X.transpose hn ec er hC v
  simp only [<- Matrix.transpose_submatrix, Matrix.transpose_transpose] at hc
  exact Iff.intro (fun h => And.intro (hr.mp h.row) (hc.mp h.col))
    (fun h => Grams.mk (hr.mpr h.1) (hc.mpr h.2))

private theorem signs_on_labels (X : Mat n) (er ec : Equiv (Index q) (Fin n)) :
    Iff (Signs (X.submatrix er ec)) (IsSign X) := by
  constructor
  . intro h i j
    simpa [Matrix.submatrix_apply] using h (er.symm i) (ec.symm j)
  . intro h i j
    exact h (er i) (ec j)

private theorem hadamard_on_labels (X : Mat n) (hn : n = 4 + 4 * q)
    (er ec : Equiv (Index q) (Fin n)) {R C : Finset (Fin n)}
    (hR : Selects R er) (hC : Selects C ec) :
    Iff (NearMiss.IsHadamard X) (And (Signs (X.submatrix er ec)) (Grams (X.submatrix er ec) 0)) := by
  rw [signs_on_labels, grams_on_cuts X hn er ec hR hC]
  constructor
  . intro h
    refine And.intro h.1 (And.intro ?_ ?_)
    . intro i j
      simp [defect, h.2]
    . intro i j
      simp [defect, h.transpose_mul]
  . intro h
    refine And.intro h.1 ?_
    ext i j
    have hij := h.2.1 i j
    simp only [ite_self, defect, Matrix.sub_apply] at hij
    exact sub_eq_zero.mp hij

private theorem unpack_pack (Y : Square q) (er ec : Equiv (Index q) (Fin n)) :
    (Y.submatrix er.symm ec.symm).submatrix er ec = Y := by
  ext i j
  simp [Matrix.submatrix_apply]

/-- A normalized Orrick Hadamard matrix and the block replacement of
question 5. The optional global sign accounts for the two orientations
which leave both positive Gram cuts unchanged. -/
structure OrrickWitness (X : Mat n) (R C : Finset (Fin n)) where
  q : Nat
  rowLabels : Equiv (Index q) (Fin n)
  colLabels : Equiv (Index q) (Fin n)
  sign : Int
  rowField : Large q -> Small
  colField : Large q -> Small
  largeBlock : LargeSquare q
  min_q : 2 <= q
  even_q : q % 2 = 0
  order : n = 4 + 4 * q
  selects_rows : Selects R rowLabels
  selects_cols : Selects C colLabels
  sign_spec : Or (sign = 1) (sign = -1)
  rows_balanced : Balanced rowField
  cols_balanced : Balanced colField
  field_sums : FieldSums rowField colField largeBlock
  hadamard : NearMiss.IsHadamard
    ((orrick rowField colField largeBlock).submatrix rowLabels.symm colLabels.symm)
  positive_eq : (HSMul.hSMul sign X).submatrix rowLabels colLabels =
    positive rowField colField largeBlock

def FromOrrick (X : Mat n) (R C : Finset (Fin n)) : Prop :=
  Nonempty (OrrickWitness X R C)

/-- The Hall block replacement gives exactly the two positive complete
bipartite cuts. -/
theorem from_orrick {X : Mat n} {R C : Finset (Fin n)} (h : FromOrrick X R C) :
    PositiveHallDefect X R C := by
  let w := Classical.choice h
  let er := w.rowLabels
  let ec := w.colLabels
  let Y := positive w.rowField w.colField w.largeBlock
  have hpack := (hadamard_on_labels _ w.order er ec w.selects_rows w.selects_cols).mp w.hadamard
  rw [unpack_pack] at hpack
  have hsignD : Signs w.largeBlock := fun i j => hpack.1 (.inr i) (.inr j)
  have hXpacked : X.submatrix er ec = HSMul.hSMul w.sign Y := by
    have hX : (HSMul.hSMul w.sign X).submatrix er ec = Y := w.positive_eq
    rcases w.sign_spec with hs | hs
    . simpa [hs] using hX
    . simpa [hs, Matrix.submatrix_neg] using congrArg Neg.neg hX
  have hp := (orrick_grams_iff w.rowField w.colField w.largeBlock
    w.rows_balanced w.cols_balanced w.field_sums).mp hpack.2
  have hpacked := scale_sign_grams Y (positive_signs w.rowField w.colField hsignD) hp w.sign_spec
  rw [<- hXpacked] at hpacked
  have hcuts := (grams_on_cuts X w.order er ec w.selects_rows w.selects_cols 2).mp hpacked.2
  have hn := w.order
  have hq := w.min_q
  have heven := w.even_q
  exact PositiveHallDefect.mk (signs_on_labels X er ec |>.mp hpacked.1)
    (by omega) (by omega) w.selects_rows.card w.selects_cols.card hcuts.1 hcuts.2

/-- Every matrix with the two positive cuts is obtained by the Hall
block replacement, up to the specified relabeling and global sign. -/
theorem to_orrick {X : Mat n} {R C : Finset (Fin n)} (h : PositiveHallDefect X R C) :
    FromOrrick X R C := by
  let q := (n - 4) / 4
  have hge := h.order_ge
  have hmod := h.order_mod
  have hn : n = 4 + 4 * q := by dsimp [q]; omega
  have hq : 2 <= q := by omega
  have heven : q % 2 = 0 := by omega
  have hrl := labels_exist R h.row_card hn
  have hcl := labels_exist C h.col_card hn
  let er := hrl.choose
  let ec := hcl.choose
  have hR : Selects R er := hrl.choose_spec
  have hC : Selects C ec := hcl.choose_spec
  let Y := X.submatrix er ec
  have hsY : Signs Y := (signs_on_labels X er ec).mpr h.sign
  have hgY : Grams Y 2 :=
    (grams_on_cuts X hn er ec hR hC 2).mpr (And.intro h.row_defect h.col_defect)
  let w := Classical.choice (normal_form Y hsY hgY hq)
  let ec' := (Equiv.sumCongr w.columns (Equiv.refl (Large q))).trans ec
  have hC' : Selects C ec' := And.intro (fun i => hC.1 (w.columns i)) (fun i => hC.2 i)
  refine Nonempty.intro {
    q := q
    rowLabels := er
    colLabels := ec'
    sign := w.sign
    rowField := w.rowField
    colField := w.colField
    largeBlock := w.largeBlock
    min_q := hq
    even_q := heven
    order := hn
    selects_rows := hR
    selects_cols := hC'
    sign_spec := w.sign_spec
    rows_balanced := w.rows_balanced
    cols_balanced := w.cols_balanced
    field_sums := w.field_sums
    hadamard := ?_
    positive_eq := w.positive_eq }
  apply (hadamard_on_labels _ hn er ec' hR hC').mpr
  rw [unpack_pack]
  exact And.intro (orrick_signs w.rowField w.colField w.block_signs) w.orrick_grams

theorem positive_defect_iff_orrick (X : Mat n) (R C : Finset (Fin n)) :
    Iff (PositiveHallDefect X R C) (FromOrrick X R C) :=
  Iff.intro to_orrick from_orrick

/-- The level is the square of the two on the ordered cross pairs. -/
theorem energy {X : Mat n} {R C : Finset (Fin n)} (h : PositiveHallDefect X R C) :
    E X = 32 * ((n : Int) - 4) := by
  let q := (n - 4) / 4
  have hge := h.order_ge
  have hmod := h.order_mod
  have hn : n = 4 + 4 * q := by dsimp [q]; omega
  have hrl := labels_exist R h.row_card hn
  let er := hrl.choose
  have hR : Selects R er := hrl.choose_spec
  rw [E_eq_gramError h.sign]
  change univ.sum (fun i => univ.sum (fun j => defect X i j ^ 2)) = _
  rw [<- er.sum_comp (fun i => univ.sum (fun j => defect X i j ^ 2))]
  simp_rw [<- er.sum_comp (fun j => defect X (er _) j ^ 2)]
  simp_rw [Fintype.sum_sum_type, h.row_defect]
  simp [hR.1, hR.2, hn]
  ring

end Levels.Hall
