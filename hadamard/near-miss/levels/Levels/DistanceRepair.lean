module

public import Levels.Distance
public import Levels.Hall
import Mathlib.Tactic

/-! An explicit repair in the Hall normal form. -/

@[expose] public section

namespace Levels

open Finset NearMiss

namespace Hall

variable {n q : Nat} {X : Mat n} {R C : Finset (Fin n)}

/-- Replacement templates for the rows of the lower wing. -/
def repairWing : Mat 4 := Matrix.of fun i j =>
  if (#[0, 6, 12, 10][i.val]?.getD 0 : Nat).testBit j.val then -1 else 1

/-- The replacement corner negates column zero of the template matrix. -/
def repairCorner : Mat 4 := Matrix.of fun i j =>
  if j = 0 then -repairWing i j else repairWing i j

def repairedBlock (r c : Large q -> Small) (D : LargeSquare q) : Square q :=
  block repairCorner P repairWing.transpose r c D

/-- Keep the original labels and orientation when making the repair. -/
def OrrickWitness.repaired (w : OrrickWitness X R C) : Mat n :=
  HSMul.hSMul w.sign
    ((repairedBlock w.rowField w.colField w.largeBlock).submatrix
      w.rowLabels.symm w.colLabels.symm)

private theorem wing_sign : Signs repairWing := by
  intro i j
  simp only [repairWing, Matrix.of_apply]
  split <;> simp

private theorem corner_sign : Signs repairCorner := by
  intro i j
  by_cases hz : j = 0
  . subst j
    rcases wing_sign i 0 with h | h <;> simp [repairCorner, h]
  . simpa [repairCorner, hz] using wing_sign i j

private theorem corner_dot (i j : Small) : rowDot repairCorner i j = rowDot P i j := by
  revert i j
  decide +kernel

private theorem wing_dot (i j : Small) : rowDot repairWing i j = rowDot P i j := by
  revert i j
  decide +kernel

private theorem cross_dot (i j : Small) :
    (univ.sum fun k => repairCorner i k * repairWing j k) = -2 * P i j := by
  revert i j
  decide +kernel

private theorem wing_count (i : Small) :
    (univ.sum fun j => if Ne (P i j) (repairWing i j) then (1 : Int) else 0) = 1 := by
  revert i
  decide +kernel

private theorem corner_count :
    (univ.sum fun i => univ.sum fun j => if Ne (P i j) (repairCorner i j) then (1 : Int) else 0) = 6 := by
  decide +kernel

private theorem scalar_target (w : OrrickWitness X R C) :
    target w.q 0 = HSMul.hSMul (n : Int) (1 : Square w.q) := by
  have hz : (cross 0 : Square w.q) = 0 := by ext (i | i) (j | j) <;> rfl
  rw [target, hz, add_zero, <- w.order]

private theorem orrick_grams (w : OrrickWitness X R C) :
    Grams (orrick w.rowField w.colField w.largeBlock) 0 := by
  let Y := orrick w.rowField w.colField w.largeBlock
  let er := w.rowLabels
  let ec := w.colLabels
  have hr := congrArg (fun T : Mat n => T.submatrix er er) w.hadamard.2
  have hc := congrArg (fun T : Mat n => T.submatrix ec ec) w.hadamard.transpose_mul
  simp only [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_submatrix, Matrix.submatrix_smul] at hr hc
  refine Grams.mk (X := Y) (v := 0) ?_ ?_
  . rw [scalar_target w]
    ext i j
    have hij := congrFun (congrFun hr i) j
    simpa [er, Matrix.submatrix_apply, Function.comp_def, Matrix.one_apply] using hij
  . rw [scalar_target w]
    ext i j
    have hij := congrFun (congrFun hc i) j
    simpa [ec, Matrix.submatrix_apply, Function.comp_def, Matrix.one_apply] using hij

private theorem repaired_block_gram {r c : Large q -> Small} {D : LargeSquare q}
    (hg : Grams (positive r c D) 2) (hs : FieldSums r c D) :
    repairedBlock r c D * (repairedBlock r c D).transpose = target q 0 := by
  let H := repairedBlock r c D
  have symm (i j : Index q) : (H * H.transpose) i j = (H * H.transpose) j i := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have mixed (i : Small) (j : Large q) : (H * H.transpose) (.inl i) (.inr j) = 0 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change (univ.sum fun k => repairCorner i k * repairWing (r j) k) +
      (univ.sum fun k => P i (c k) * D j k) = 0
    rw [cross_dot, weighted_field_sum c (P i) (D j)]
    simp [hs.1, mul_comm]
  change H * H.transpose = target q 0
  ext (i | i) (j | j)
  . have h := congrFun (congrFun hg.row (.inl i)) (.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change rowDot repairCorner i j + _ = _
    rw [corner_dot]
    change rowDot P i j + (univ.sum fun k => P i (c k) * P j (c k)) =
      target q 0 (Sum.inl i) (Sum.inl j)
    change rowDot P i j + (univ.sum fun k => P i (c k) * P j (c k)) =
      target q 2 (Sum.inl i) (Sum.inl j) at h
    simpa [target_apply, cross] using h
  . rw [mixed]
    simp
  . rw [symm, mixed]
    simp
  . have h := congrFun (congrFun hg.row (.inr i)) (.inr j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type] at h
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    change rowDot repairWing (r i) (r j) + _ = _
    rw [wing_dot]
    change (univ.sum fun k => P (r i) k * P (r j) k) +
      (univ.sum fun k => D i k * D j k) = target q 0 (Sum.inr i) (Sum.inr j)
    simp only [positive, block, Matrix.of_apply, Matrix.transpose_apply] at h
    simpa [target_apply, cross, P, eq_comm] using h

/-- The displayed repair is Hadamard in the original labels. -/
theorem OrrickWitness.repaired_hadamard (w : OrrickWitness X R C) :
    IsHadamard w.repaired := by
  let B := repairedBlock w.rowField w.colField w.largeBlock
  let H : Mat n := B.submatrix w.rowLabels.symm w.colLabels.symm
  have hD : Signs w.largeBlock := fun i j => by
    simpa [orrick, block, Matrix.submatrix_apply] using
      w.hadamard.1 (w.rowLabels (.inr i)) (w.colLabels (.inr j))
  have hBs : Signs B := by
    intro i j
    cases i <;> cases j
    . exact corner_sign _ _
    . exact p_sign _ _
    . exact wing_sign _ _
    . exact hD _ _
  have hg := (orrick_grams_iff w.rowField w.colField w.largeBlock
    w.rows_balanced w.cols_balanced w.field_sums).mp (orrick_grams w)
  have hr := repaired_block_gram hg w.field_sums
  have hH : IsHadamard H := by
    refine And.intro (fun i j => hBs _ _) ?_
    change B.submatrix w.rowLabels.symm w.colLabels.symm * _ = _
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hr, scalar_target w]
    change HSMul.hSMul (n : Int)
      ((1 : Square w.q).submatrix w.rowLabels.symm w.rowLabels.symm) = _
    rw [Matrix.submatrix_one_equiv]
  change IsHadamard (HSMul.hSMul w.sign H)
  rcases w.sign_spec with h | h
  . simpa [h] using hH
  . rw [h, neg_one_smul]
    refine And.intro ?_ (by simpa using hH.2)
    intro i j
    rcases hH.1 i j with hs | hs <;> simp [hs]

/-- The explicit witness changes one cell per large row and six in the corner. -/
theorem OrrickWitness.repaired_distance (w : OrrickWitness X R C) :
    d X w.repaired = (n : Int) + 2 := by
  let er := w.rowLabels
  let ec := w.colLabels
  let Y := positive w.rowField w.colField w.largeBlock
  let B := repairedBlock w.rowField w.colField w.largeBlock
  have hd (X H : Mat n) :
      d X H = univ.sum (fun i => univ.sum fun j => if Ne (X i j) (H i j) then (1 : Int) else 0) := by
    apply sum_congr rfl
    intro i _
    exact (sum_boole _ _).symm
  have hentry (i j : Index w.q) :
      Iff (Ne (X (er i) (ec j)) (w.repaired (er i) (ec j))) (Ne (Y i j) (B i j)) := by
    have hy := congrFun (congrFun w.positive_eq i) j
    change w.sign * X (er i) (ec j) = Y i j at hy
    have hb : w.repaired (er i) (ec j) = w.sign * B i j := by
      simp [OrrickWitness.repaired, Matrix.submatrix_apply, er, ec, B]
    rw [hb, <- hy]
    rcases w.sign_spec with h | h <;> simp [h, neg_eq_iff_eq_neg]
  rw [hd, <- er.sum_comp]
  have hs (i : Index w.q) :
      (univ.sum fun j => if Ne (X (er i) j) (w.repaired (er i) j) then (1 : Int) else 0) =
      univ.sum fun j => if Ne (Y i j) (B i j) then (1 : Int) else 0 := by
    rw [<- ec.sum_comp]
    exact sum_congr rfl fun j _ => if_congr (hentry i j) rfl rfl
  simp_rw [hs, Fintype.sum_sum_type]
  change (univ.sum fun i : Small =>
        (univ.sum fun j : Small => if Ne (P i j) (repairCorner i j) then (1 : Int) else 0) +
        (univ.sum fun j : Large w.q =>
          if Ne (P i (w.colField j)) (P i (w.colField j)) then (1 : Int) else 0)) +
    (univ.sum fun i : Large w.q =>
        (univ.sum fun j : Small =>
          if Ne (P j (w.rowField i)) (repairWing (w.rowField i) j) then (1 : Int) else 0) +
        (univ.sum fun j : Large w.q =>
          if Ne (w.largeBlock i j) (w.largeBlock i j) then (1 : Int) else 0)) = _
  have hw (i : Small) :
      (univ.sum fun j => if Ne (P j i) (repairWing i j) then (1 : Int) else 0) = 1 := by
    have hp (j : Small) : P j i = P i j := by simp [P, eq_comm]
    simpa only [hp] using wing_count i
  simp only [ne_self_iff_false, ite_false, sum_const_zero, add_zero, corner_count, hw]
  simp [w.order]
  ring

end Hall

theorem PositiveHallDefect.distance_upper {X : Mat n} {R C : Finset (Fin n)}
    (h : PositiveHallDefect X R C) :
    Exists fun H => And (IsHadamard H) (d X H = (n : Int) + 2) := by
  let w := Classical.choice (Hall.to_orrick h)
  exact Exists.intro w.repaired (And.intro w.repaired_hadamard w.repaired_distance)

theorem PositiveHallDefect.nearest_bounds {X : Mat n} {R C : Finset (Fin n)}
    (h : PositiveHallDefect X R C) :
    And ((n : Int) - 4 <= minDist X) (minDist X <= (n : Int) + 2) := by
  cases h.distance_upper with
  | intro H hH =>
    have hs := minDist_spec X (Exists.intro H hH.1)
    have hm : Membership.mem (distances X) ((n : Int) + 2) := Exists.intro H hH
    have hu := hs.2 hm
    cases hs.1 with
    | intro Y hY =>
      exact And.intro (by rw [<- hY.2]; exact h.distance_lower hY.1) hu

end Levels
