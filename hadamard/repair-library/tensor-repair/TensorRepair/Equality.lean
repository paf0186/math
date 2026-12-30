import TensorRepair.Ascii
import TensorRepair.RealLP
import TensorRepair.Witness

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

def columnSlack (Y : Matrix (Fin 8) (Fin 8) Rat) : Rat :=
  sum j, (lineSum Y j - 2) * (lineSum Y j - 4)

def J8_equalityTile (Y : Matrix (Fin 8) (Fin 8) Rat) : Prop :=
  (forall j, lineSum Y j = 2 \/ lineSum Y j = 4) /\
  (forall i, lineSum Y^T i = 2 \/ lineSum Y^T i = 4)

instance (Y : Matrix (Fin 8) (Fin 8) Rat) : Decidable (J8_equalityTile Y) := by
  unfold J8_equalityTile
  infer_instance

private theorem columnSlack_nonneg {Y : Matrix (Fin 8) (Fin 8) Rat}
    (hY : ButsonTowers.IsSignMatrix Y) : 0 <= columnSlack Y := by
  exact Finset.sum_nonneg fun j _ => by linarith [lineSum_inequality hY j]

private theorem eight_le_columnSlack {Y : Matrix (Fin 8) (Fin 8) Rat}
    (hY : ButsonTowers.IsSignMatrix Y) (j : Fin 8)
    (hj : lineSum Y j <> 2 /\ lineSum Y j <> 4) : 8 <= columnSlack Y :=
  (lineSum_slack hY j hj).trans (Finset.single_le_sum
    (f := fun k => (lineSum Y k - 2) * (lineSum Y k - 4))
    (fun k _ => by linarith [lineSum_inequality hY k]) (Finset.mem_univ j))

theorem sum_lineSq (Y : Matrix (Fin 8) (Fin 8) Rat) :
    (sum j, (lineSum Y j)^2) = sum i, sum j, (Y * Y^T) i j := by
  simp only [lineSum, pow_two, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply,
    Matrix.transpose_apply]
  calc
    _ = sum j, sum i, sum k, Y i j * Y k j := Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = sum i, sum j, sum k, Y i j * Y k j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem columnSlack_eq (Y : Matrix (Fin 8) (Fin 8) Rat) :
    columnSlack Y = 12 * distance J8 Y - 320 + sum i, sum j, (Y * Y^T) i j := by
  have hdist : distance J8 Y = 32 - (sum j, lineSum Y j) / 2 := by
    simp only [distance, J8, one_mul, lineSum, <- Finset.sum_div, Finset.sum_sub_distrib]
    norm_num
    rw [<- Finset.sum_comm (f := fun j i => Y i j)]
    ring
  have h (j : Fin 8) :
      (lineSum Y j - 2) * (lineSum Y j - 4) = (lineSum Y j)^2 - 6 * lineSum Y j + 8 := by ring
  simp only [columnSlack, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, <- Finset.mul_sum,
    hdist, <- sum_lineSq]
  norm_num
  ring

private theorem realGramLaw_transpose {O : Type*} [Fintype O]
    {Y : O -> Matrix (Fin 8) (Fin 8) Rat} {w : O -> Real} (h : RealGramLaw Y w) :
    RealGramLaw (fun z => (Y z)^T) w := by
  refine ctor[h.nonneg, h.normalized, fun z i j => h.sign z j i, ?_, ?_]
  next =>
    simpa only [Matrix.transpose_transpose] using h.column
  next =>
    simpa only [Matrix.transpose_transpose] using h.row

private theorem J8_distance_transpose (Y : Matrix (Fin 8) (Fin 8) Rat) :
    distance J8 Y^T = distance J8 Y := by
  simp only [distance, J8, one_mul, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem J8_column_gap {O : Type*} [Fintype O] {Y : O -> Matrix (Fin 8) (Fin 8) Rat} {w : O -> Real}
    (h : RealGramLaw Y w) :
    (sum z, w z * (columnSlack (Y z) : Real)) =
      12 * (realExpectedDistance J8 Y w - 64 / 3) := by
  have hgram :
      (sum z, w z * sum i, sum j, ((Y z * (Y z)^T) i j : Real)) = 64 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = sum i, sum j, sum z, w z * ((Y z * (Y z)^T) i j : Real) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = sum i : Fin 8, sum j : Fin 8, if i = j then (8 : Real) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [h.row]
        by_cases hij : i = j <;> simp [order, Matrix.smul_apply, hij]
      _ = _ := by norm_num
  simp only [columnSlack_eq, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
    Rat.cast_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hgram]
  have hlin :
      (sum z, w z * (12 * (distance J8 (Y z) : Real))) = 12 * realExpectedDistance J8 Y w := by
    simp only [realExpectedDistance, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hlin, <- Finset.sum_mul, h.normalized]
  ring

theorem J8_row_gap {O : Type*} [Fintype O] {Y : O -> Matrix (Fin 8) (Fin 8) Rat} {w : O -> Real}
    (h : RealGramLaw Y w) :
    (sum z, w z * (columnSlack (Y z)^T : Real)) =
      12 * (realExpectedDistance J8 Y w - 64 / 3) := by
  simpa only [realExpectedDistance, J8_distance_transpose] using
    J8_column_gap (realGramLaw_transpose h)

theorem J8_inequalityTile_probability {O : Type*} [Fintype O]
    {Y : O -> Matrix (Fin 8) (Fin 8) Rat} {w : O -> Real} (h : RealGramLaw Y w) {eps : Real}
    (heps : realExpectedDistance J8 Y w <= 64 / 3 + eps) :
    (sum z in Finset.univ.filter (fun z => Not (J8_equalityTile (Y z))), w z) <= 3 * eps := by
  classical
  have hs (z : O) :
      (if Not (J8_equalityTile (Y z)) then (8 : Real) else 0) <=
        (columnSlack (Y z) : Real) + (columnSlack (Y z)^T : Real) := by
    have hcol := columnSlack_nonneg (h.sign z)
    have hrow : 0 <= columnSlack (Y z)^T := columnSlack_nonneg (fun i j => h.sign z j i)
    by_cases hz : J8_equalityTile (Y z)
    next =>
      simp only [hz, not_true_eq_false, ite_false]
      exact_mod_cast add_nonneg hcol hrow
    next =>
      simp only [hz, not_false_eq_true, ite_true]
      unfold J8_equalityTile at hz
      rw [not_and_or] at hz
      push Not at hz
      rcases hz with hbad | hbad
      next =>
        cases hbad
        rename_i j hj
        exact_mod_cast (eight_le_columnSlack (h.sign z) j hj).trans (le_add_of_nonneg_right hrow)
      next =>
        cases hbad
        rename_i i hi
        exact_mod_cast (eight_le_columnSlack (fun i j => h.sign z j i) i hi).trans
          (le_add_of_nonneg_left hcol)
  have hb := Finset.sum_le_sum (fun z (_ : z mem Finset.univ) =>
    mul_le_mul_of_nonneg_left (hs z) (h.nonneg z))
  simp only [mul_add, Finset.sum_add_distrib, J8_column_gap h, J8_row_gap h, mul_ite,
    mul_zero, mul_comm (b := (8 : Real)), <- Finset.sum_filter, <- Finset.mul_sum] at hb
  linarith

theorem J8_mixed_tile (p q : Fin 12) :
    tile J8_factor J8_mixed p q =
      if J8_outerA p q = 0 then J8_innerC else J8_innerA := by
  have hpos :
      (J8_outerA p q = J8_factor p q /\ J8_outerC p q = 0) \/
      (J8_outerA p q = 0 /\ J8_outerC p q = J8_factor p q) := by
    unfold J8_outerA J8_outerC
    split <;> simp_all
  have hf : J8_factor p q <> 0 := by
    rcases J8_factor_hadamard.2.1 p q with h | h <;> simp [h]
  rcases hpos with support | support <;> cases support <;> rename_i ha hc <;>
    ext i j <;>
    simp [tile, J8_mixed, tensor, ha, hc, hf, <- mul_assoc, <- pow_two,
      sign_sq (J8_factor_hadamard.2.1 p q)]

theorem J8_mixed_equalityTile (p q : Fin 12) :
    J8_equalityTile (tile J8_factor J8_mixed p q) := by
  have ha : J8_equalityTile J8_innerA := by unfold J8_equalityTile; decide +kernel
  have hc : J8_equalityTile J8_innerC := by unfold J8_equalityTile; decide +kernel
  rw [J8_mixed_tile]
  split <;> assumption

end TensorRepair
