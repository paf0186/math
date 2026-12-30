module

public import Levels.HallDefect
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Hall blocks of Orrick, arXiv:math/0507515v4, (3.3) and (3.4). -/

@[expose] public section
namespace Levels.Hall

open Finset Matrix
open scoped BigOperators

abbrev Small := Fin 4
abbrev Large (q : Nat) := Fin (4 * q)
abbrev Index (q : Nat) := Sum Small (Large q)
abbrev Square (q : Nat) := Matrix (Index q) (Index q) Int
abbrev LargeSquare (q : Nat) := Matrix (Large q) (Large q) Int

variable {q : Nat}

/-- The corner and four wing templates of the positive defect form. -/
def P : Matrix Small Small Int :=
  Matrix.of fun i j => if i = j then -1 else 1

/-- The four column templates of Orrick (3.4). -/
def W : Matrix Small Small Int :=
  !![1, 1, 1, -1; 1, -1, -1, -1; 1, -1, 1, 1; 1, 1, -1, 1]

/-- The lower wing templates are the upper templates with fields 1, 2 and 3
negated, with fields numbered from zero. -/
def WLower : Matrix Small Small Int :=
  Matrix.of fun i j => if j = 0 then W i j else -W i j

/-- The field label of a large row or column specifies its wing template. -/
def block (K U V : Matrix Small Small Int) (r c : Large q -> Small)
    (D : LargeSquare q) : Square q :=
  Matrix.of fun
    | .inl i, .inl j => K i j
    | .inl i, .inr j => U i (c j)
    | .inr i, .inl j => V j (r i)
    | .inr i, .inr j => D i j

def orrick (r c : Large q -> Small) (D : LargeSquare q) : Square q :=
  block (-P) W WLower r c D

def positive (r c : Large q -> Small) (D : LargeSquare q) : Square q :=
  block P P P r c D

def field (f : Large q -> Small) (j : Small) : Finset (Large q) :=
  univ.filter fun k => f k = j

def Balanced (f : Large q -> Small) : Prop :=
  forall j, (field f j).card = q

def FieldSums (r c : Large q -> Small) (D : LargeSquare q) : Prop :=
  And (forall i j, (field c j).sum (D i) = if j = r i then 2 else 0)
    (forall i j, (field r j).sum (fun k => D k i) = if j = c i then 2 else 0)

def Signs {a b : Type} (M : Matrix a b Int) : Prop :=
  forall i j, Or (M i j = 1) (M i j = -1)

def cross (v : Int) : Square q :=
  Matrix.of fun
    | .inl _, .inl _ | .inr _, .inr _ => 0
    | .inl _, .inr _ | .inr _, .inl _ => v

def target (q : Nat) (v : Int) : Square q :=
  HSMul.hSMul ((4 + 4 * q : Nat) : Int) (1 : Square q) + cross v

structure Grams (X : Square q) (v : Int) : Prop where
  row : X * X.transpose = target q v
  col : X.transpose * X = target q v

theorem target_apply (v : Int) (i j : Index q) :
    target q v i j = (if i = j then ((4 + 4 * q : Nat) : Int) else 0) + cross v i j := by
  rw [target, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp

@[simp] theorem target_small_large (v : Int) (i : Small) (j : Large q) :
    target q v (.inl i) (.inr j) = v := by simp [target_apply, cross]

@[simp] theorem target_large_small (v : Int) (i : Large q) (j : Small) :
    target q v (.inr i) (.inl j) = v := by simp [target_apply, cross]

theorem block_transpose (K U V : Matrix Small Small Int)
    (r c : Large q -> Small) (D : LargeSquare q) :
    (block K U V r c D).transpose = block K.transpose V U c r D.transpose := by
  ext (i | i) (j | j) <;> rfl

theorem positive_transpose (r c : Large q -> Small) (D : LargeSquare q) :
    (positive r c D).transpose = positive c r D.transpose := by
  unfold positive
  rw [block_transpose]
  congr 1
  ext i j
  simp [P, eq_comm]

theorem sum_by_field (f : Large q -> Small) (g : Large q -> Int) :
    univ.sum (fun j : Small => (field f j).sum g) = univ.sum g := by
  exact sum_fiberwise _ _ _

theorem weighted_field_sum (f : Large q -> Small)
    (a : Small -> Int) (b : Large q -> Int) :
    univ.sum (fun k => a (f k) * b k) =
      univ.sum (fun j : Small => a j * (field f j).sum b) := by
  rw [<- sum_by_field f (fun k => a (f k) * b k)]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [(mem_filter.mp hk).2]

theorem p_sign : Signs P := by
  intro i j
  by_cases h : i = j <;> simp [P, h]

theorem p_symmetric : P.transpose = P := by
  ext i j
  simp [P, eq_comm]

theorem p_mul_p (i j : Small) :
    univ.sum (fun k => P i k * P k j) = if i = j then 4 else 0 := by
  revert i j
  decide

private def OrthoRows (U : Matrix Small Small Int) : Prop :=
  forall i j, univ.sum (fun k => U i k * U j k) = if i = j then 4 else 0

private theorem p_ortho : OrthoRows P := by
  intro i j
  have h (k : Small) : P j k = P k j := congrFun (congrFun p_symmetric k) j
  simpa only [h] using p_mul_p i j

private theorem neg_p_ortho : OrthoRows (-P) := by
  intro i j
  simpa only [Matrix.neg_apply, neg_mul_neg] using p_ortho i j

private theorem w_ortho : OrthoRows W := by unfold OrthoRows; decide
private theorem w_lower_ortho : OrthoRows WLower := by unfold OrthoRows; decide
private theorem w_col_ortho : OrthoRows W.transpose := by unfold OrthoRows; decide
private theorem w_lower_col_ortho : OrthoRows WLower.transpose := by unfold OrthoRows; decide

private theorem dot_of_balanced (c : Large q -> Small) (hc : Balanced c)
    (U : Matrix Small Small Int) (i j : Small) :
    univ.sum (fun k => U i (c k) * U j (c k)) =
      (q : Int) * univ.sum (fun a => U i a * U j a) := by
  rw [<- sum_by_field c (fun k => U i (c k) * U j (c k)), mul_sum]
  apply sum_congr rfl
  intro a _
  calc
    _ = (field c a).sum (fun _ => U i a * U j a) := by
      apply sum_congr rfl
      intro k hk
      rw [(mem_filter.mp hk).2]
    _ = _ := by simp [hc a]

private theorem small_gram (K U V : Matrix Small Small Int)
    (r c : Large q -> Small) (D : LargeSquare q)
    (hK : OrthoRows K) (hU : OrthoRows U) (hc : Balanced c)
    (i j : Small) (v : Int) :
    let X := block K U V r c D
    (X * X.transpose) (.inl i) (.inl j) = target q v (.inl i) (.inl j) := by
  dsimp only
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change univ.sum (fun k => K i k * K j k) +
    univ.sum (fun k => U i (c k) * U j (c k)) = _
  rw [dot_of_balanced c hc U i j, hK i j, hU i j]
  by_cases hij : i = j <;> simp [target_apply, cross, hij]; ring

private theorem large_gram (K U V : Matrix Small Small Int)
    (r c : Large q -> Small) (D : LargeSquare q) (hV : OrthoRows V.transpose)
    (i j : Large q) :
    let X := block K U V r c D
    (X * X.transpose) (.inr i) (.inr j) =
      (if r i = r j then 4 else 0) + univ.sum (fun k => D i k * D j k) := by
  dsimp only
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change univ.sum (fun k => V k (r i) * V k (r j)) + _ = _
  rw [<- hV (r i) (r j)]
  rfl

private theorem mixed_gram (K U V : Matrix Small Small Int)
    (r c : Large q -> Small) (D : LargeSquare q)
    (hD : forall i j, (field c j).sum (D i) = if j = r i then 2 else 0)
    (i : Small) (j : Large q) :
    let X := block K U V r c D
    (X * X.transpose) (.inl i) (.inr j) =
      univ.sum (fun k => K i k * V k (r j)) + 2 * U i (r j) := by
  dsimp only
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  change univ.sum (fun k => K i k * V k (r j)) + univ.sum (fun k => U i (c k) * D j k) = _
  rw [weighted_field_sum c (U i) (D j)]
  simp [hD, mul_ite, mul_comm]

private theorem orrick_mixed (i j : Small) :
    univ.sum (fun k => (-P) i k * WLower k j) + 2 * W i j = 0 := by
  revert i j
  decide

private theorem orrick_col_mixed (i j : Small) :
    univ.sum (fun k => (-P.transpose) i k * W k j) + 2 * WLower i j = 0 := by
  revert i j
  decide

private theorem row_equivalence (K U V : Matrix Small Small Int)
    (hK : OrthoRows K) (hU : OrthoRows U) (hV : OrthoRows V.transpose)
    (hmix : forall i j, univ.sum (fun k => K i k * V k j) + 2 * U i j = 0)
    (r c : Large q -> Small) (D : LargeSquare q) (hc : Balanced c)
    (hD : forall i j, (field c j).sum (D i) = if j = r i then 2 else 0) :
    let X := positive r c D
    let H := block K U V r c D
    Iff (H * H.transpose = target q 0) (X * X.transpose = target q 2) := by
  dsimp only
  have hPcol : OrthoRows P.transpose := by rw [p_symmetric]; exact p_ortho
  have mixX (i : Small) (j : Large q) :
      (positive r c D * (positive r c D).transpose) (.inl i) (.inr j) = 2 := by
    rw [positive, mixed_gram _ _ _ _ _ _ hD, p_mul_p]
    by_cases h : i = r j <;> simp [P, h]
  have mixH (i : Small) (j : Large q) :
      (block K U V r c D * (block K U V r c D).transpose) (.inl i) (.inr j) = 0 := by
    rw [mixed_gram _ _ _ _ _ _ hD, hmix]
  have same (i j : Large q) :
      (block K U V r c D * (block K U V r c D).transpose) (.inr i) (.inr j) =
      (positive r c D * (positive r c D).transpose) (.inr i) (.inr j) := by
    rw [large_gram _ _ _ _ _ _ hV, positive, large_gram _ _ _ _ _ _ hPcol]
  have symm (Y : Square q) (i j : Index q) :
      (Y * Y.transpose) i j = (Y * Y.transpose) j i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  constructor
  . intro h
    ext (i | i) (j | j)
    . exact small_gram P P P r c D p_ortho p_ortho hc i j 2
    . rw [mixX]; simp
    . rw [symm, mixX]; simp
    . rw [<- same, h]; rfl
  . intro h
    ext (i | i) (j | j)
    . exact small_gram K U V r c D hK hU hc i j 0
    . rw [mixH]; simp
    . rw [symm, mixH]; simp
    . rw [same, h]; rfl

/-- Replacing the three Hall blocks of Orrick's form by the P blocks gives
exactly the two target Grams, and the operation is reversible with the
same field sums and the same large block. -/
theorem orrick_grams_iff (r c : Large q -> Small) (D : LargeSquare q)
    (hr : Balanced r) (hc : Balanced c) (hD : FieldSums r c D) :
    Iff (Grams (orrick r c D) 0) (Grams (positive r c D) 2) := by
  have rows := row_equivalence (-P) W WLower neg_p_ortho w_ortho
    w_lower_col_ortho orrick_mixed r c D hc hD.1
  have cols := row_equivalence (-P).transpose WLower W
    (by simpa [p_symmetric] using neg_p_ortho) w_lower_ortho w_col_ortho
    (by simpa using orrick_col_mixed) c r D.transpose hr hD.2
  have cols' :
      Iff ((orrick r c D).transpose * orrick r c D = target q 0)
        ((positive r c D).transpose * positive r c D = target q 2) := by
    have ht : (orrick r c D).transpose = block (-P).transpose WLower W c r D.transpose :=
      block_transpose (-P) W WLower r c D
    rw [<- ht, <- positive_transpose] at cols
    simpa only [transpose_transpose] using cols
  exact Iff.intro (fun h => Grams.mk (rows.mp h.row) (cols'.mp h.col))
    (fun h => Grams.mk (rows.mpr h.row) (cols'.mpr h.col))

theorem orrick_signs (r c : Large q -> Small) {D : LargeSquare q} (hD : Signs D) :
    Signs (orrick r c D) := by
  have hw : Signs W := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hv : Signs WLower := by intro i j; fin_cases i <;> fin_cases j <;> decide
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases p_sign i j with h | h <;> simp [orrick, block, h]
    | inr j => exact hw i (c j)
  | inr i =>
    cases j with
    | inl j => exact hv j (r i)
    | inr j => exact hD i j

theorem positive_signs (r c : Large q -> Small) {D : LargeSquare q} (hD : Signs D) :
    Signs (positive r c D) := by
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j => exact p_sign i j
    | inr j => exact p_sign i (c j)
  | inr i =>
    cases j with
    | inl j => exact p_sign j (r i)
    | inr j => exact hD i j

end Levels.Hall
