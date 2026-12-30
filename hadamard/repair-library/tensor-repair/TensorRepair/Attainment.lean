import TensorRepair.Ascii
import TensorRepair.Mark
import TensorRepair.Witness
import Mathlib.Logic.Equiv.Fin.Basic

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem reindex_hadamard (e : Equiv I J) {H : Matrix I I Rat} (hH : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsHadamard (Matrix.reindex e e H) := by
  refine ctor[(by rw [<- Fintype.card_congr e]; exact hH.1), fun i j => hH.2.1 (e.symm i) (e.symm j), ?_]
  rw [Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hH.2.2]
  have hcard : (Fintype.card I : Rat) = (Fintype.card J : Rat) := by
    exact_mod_cast Fintype.card_congr e
  ext i j
  simp [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, hcard]

omit [DecidableEq I] [DecidableEq J] in
theorem reindex_distance (e : Equiv I J) (X Y : Matrix I I Rat) :
    distance (Matrix.reindex e e X) (Matrix.reindex e e Y) = distance X Y := by
  simp only [distance, Matrix.reindex_apply, Matrix.submatrix_apply]
  calc
    _ = sum i : J, sum j : I, (1 - X (e.symm i) j * Y (e.symm i) j) / 2 :=
      Finset.sum_congr rfl fun i _ => e.symm.sum_comp _
    _ = _ := e.symm.sum_comp (fun i => sum j : I, (1 - X i j * Y i j) / 2)

/-- Tensoring both input and repair by a Hadamard preserves the normalized cost. -/
theorem tensor_cost_multiple {u t : Nat} (X : Matrix I I Rat)
    {U : Matrix (Fin u) (Fin u) Rat} {B : Matrix (Fin t) (Fin t) Rat}
    {H : Matrix (Fin t >< I) (Fin t >< I) Rat}
    (hU : ButsonTowers.IsHadamard U) (hB : ButsonTowers.IsHadamard B)
    (hH : ButsonTowers.IsHadamard H) :
    exists B' : Matrix (Fin (u * t)) (Fin (u * t)) Rat,
      exists H' : Matrix (Fin (u * t) >< I) (Fin (u * t) >< I) Rat,
      ButsonTowers.IsHadamard B' /\ ButsonTowers.IsHadamard H' /\
      distance (tensor B' X) H' / order (Fin (u * t)) ^ 2 =
        distance (tensor B X) H / order (Fin t) ^ 2 := by
  let e : Equiv (Fin u >< Fin t) (Fin (u * t)) := finProdFinEquiv
  let f : Equiv (Fin u >< (Fin t >< I)) (Fin (u * t) >< I) :=
    (Equiv.prodAssoc (Fin u) (Fin t) I).symm.trans (Equiv.prodCongr e (Equiv.refl I))
  refine ctor[Matrix.reindex e e (tensor U B), Matrix.reindex f f (tensor U H),
    reindex_hadamard e (tensor_hadamard hU hB), reindex_hadamard f (tensor_hadamard hU hH), ?_]
  have hf : tensor (Matrix.reindex e e (tensor U B)) X =
      Matrix.reindex f f (tensor U (tensor B X)) := by
    ext i j
    simp [f, tensor, Matrix.reindex_apply, mul_assoc]
  rw [hf, reindex_distance, tensor_distance hU.2.1]
  have hu : (u : Rat) <> 0 := by
    exact_mod_cast (show u <> 0 by simpa [Fintype.card_fin] using hU.1.ne')
  have ht : (t : Rat) <> 0 := by
    exact_mod_cast (show t <> 0 by simpa [Fintype.card_fin] using hB.1.ne')
  simp only [order, Fintype.card_fin, Nat.cast_mul]
  field_simp

theorem J8_optimal_at_multiple_of_twelve {u : Nat} {U : Matrix (Fin u) (Fin u) Rat}
    (hU : ButsonTowers.IsHadamard U) :
    exists B : Matrix (Fin (u * 12)) (Fin (u * 12)) Rat,
      exists H : Matrix (Fin (u * 12) >< Fin 8) (Fin (u * 12) >< Fin 8) Rat,
      ButsonTowers.IsHadamard B /\ ButsonTowers.IsHadamard H /\
      distance (tensor B J8) H / order (Fin (u * 12)) ^ 2 = 64 / 3 := by
  have parts :=
    tensor_cost_multiple J8 hU J8_factor_hadamard J8_mixed_hadamard
  cases parts
  rename_i B parts
  cases parts
  rename_i H parts
  cases parts
  rename_i hB parts
  cases parts
  rename_i hH hc
  exact ctor[B, H, hB, hH, hc.trans (by norm_num [J8_mixed_distance, order])]

theorem mark_tensor_minimum {P : Type*} [Fintype P] [DecidableEq P]
    {B : Matrix P P Rat} (hB : ButsonTowers.IsHadamard B) :
    IsLeast {d : Rat | exists H : Matrix (P >< Fin 8) (P >< Fin 8) Rat, ButsonTowers.IsHadamard H /\
      d = distance (tensor B markInput) H} (7 * order P ^ 2) := by
  refine ctor[ctor[tensor B markRepair, tensor_hadamard hB markRepair_hadamard, ?_], ?_]
  next =>
    rw [tensor_distance hB.2.1, markRepair_distance, mul_comm]
  next =>
    intro c hc
    cases hc
    rename_i Y hYeq
    cases hYeq
    rename_i hY he
    subst c
    exact mark_tensor_distance hB hY

theorem mark_costs :
    sInf (fractionalCosts markInput) = 7 /\ sInf (stabilizedCosts markInput) = 7 /\
      sInf (repairCosts markInput) = 7 := by
  have hr : (7 : Real) mem repairCosts markInput := ctor[markRepair, markRepair_hadamard,
    by norm_num [markRepair_distance]]
  have hs := repair_subset_stabilized markInput hr
  have hf := stabilized_subset_fractional markInput hs
  have hlow : (7 : Real) mem lowerBounds (fractionalCosts markInput) := by
    intro c parts
    cases parts
    rename_i O parts
    cases parts
    rename_i inst parts
    cases parts
    rename_i Y parts
    cases parts
    rename_i w parts
    cases parts
    rename_i h parts
    rcases parts with rfl
    exact_mod_cast mark_fractional_lower h
  have hf' : IsLeast (fractionalCosts markInput) (7 : Real) := ctor[hf, hlow]
  have hs' : IsLeast (stabilizedCosts markInput) (7 : Real) :=
    ctor[hs, fun _ h => hlow (stabilized_subset_fractional markInput h)]
  have hr' : IsLeast (repairCosts markInput) (7 : Real) :=
    ctor[hr, fun _ h => hlow (stabilized_subset_fractional markInput (repair_subset_stabilized markInput h))]
  exact ctor[hf'.csInf_eq, hs'.csInf_eq, hr'.csInf_eq]

end TensorRepair
