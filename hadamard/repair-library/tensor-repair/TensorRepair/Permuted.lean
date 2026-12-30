import TensorRepair.Ascii
import TensorRepair.Equality

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

abbrev Permutation8 := Equiv.Perm (Fin 8)
abbrev PermutedTileIndex := Fin 2 >< Permutation8 >< Permutation8

private def permuteTile (A : Matrix (Fin 8) (Fin 8) Rat) (p q : Permutation8) :
    Matrix (Fin 8) (Fin 8) Rat := fun i j => A (p i) (q j)

def J8_permutedTiles (A C : Matrix (Fin 8) (Fin 8) Rat)
    (z : PermutedTileIndex) : Matrix (Fin 8) (Fin 8) Rat :=
  permuteTile (if z.1 = 0 then A else C) z.2.1 z.2.2

noncomputable def J8_permutedWeights (z : PermutedTileIndex) : Rat :=
  J8_twoWeight z.1 * Inv.inv (order Permutation8 ^ 2)

private noncomputable def permGram (G : Matrix (Fin 8) (Fin 8) Rat) (i j : Fin 8) : Rat :=
  Inv.inv (order Permutation8) * sum p : Permutation8, G (p i) (p j)

private theorem permOrder_ne_zero : order Permutation8 <> 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card Permutation8 <> 0)

private theorem permOrder_inv_mul : Inv.inv (order Permutation8) * order Permutation8 = 1 := by
  field_simp [permOrder_ne_zero]

private theorem permGram_apply (G : Matrix (Fin 8) (Fin 8) Rat) (p : Permutation8) (i j : Fin 8) :
    permGram G (p i) (p j) = permGram G i j := by
  unfold permGram
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight p) (fun q : Permutation8 => G (q i) (q j))

private theorem permGram_total (G : Matrix (Fin 8) (Fin 8) Rat) :
    (sum i, sum j, permGram G i j) = sum i, sum j, G i j := by
  have hperm (p : Permutation8) : (sum i, sum j, G (p i) (p j)) = sum i, sum j, G i j := by
    calc
      _ = sum i, sum j, G (p i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp p (G (p i))
      _ = _ := Equiv.sum_comp p (fun i => sum j, G i j)
  have hsum : (sum i, sum j, sum p : Permutation8, G (p i) (p j)) =
      sum p : Permutation8, sum i, sum j, G (p i) (p j) := by
    calc
      _ = sum i, sum p : Permutation8, sum j, G (p i) (p j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [permGram, <- Finset.mul_sum, hsum, hperm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [<- mul_assoc, permOrder_inv_mul, one_mul]

private theorem exists_pair_permutation {i j k l : Fin 8} (hij : i <> j) (hkl : k <> l) :
    exists e : Permutation8, e i = k /\ e j = l := by
  let p := Equiv.swap i k
  have hpi : p i = k := Equiv.swap_apply_left _ _
  have hpj : p j <> k := by rw [<- hpi]; exact p.injective.ne hij.symm
  refine ctor[p.trans (Equiv.swap (p j) l), ?_, ?_]
  next =>
    rw [Equiv.trans_apply, hpi, Equiv.swap_apply_of_ne_of_ne hpj.symm hkl]
  next =>
    exact Equiv.swap_apply_left _ _

private theorem permGram_identity (G : Matrix (Fin 8) (Fin 8) Rat)
    (hd : forall i, G i i = 8) (ht : (sum i, sum j, G i j) = 64) :
    forall i j, permGram G i j = (order (Fin 8) #* (1 : Matrix (Fin 8) (Fin 8) Rat)) i j := by
  have hdiag (i : Fin 8) : permGram G i i = 8 := by
    simp only [permGram, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [<- mul_assoc, permOrder_inv_mul, one_mul]
  let d := permGram G 0 1
  have hoff (i j : Fin 8) (hij : i <> j) : permGram G i j = d := by
    have parts := exists_pair_permutation (i := 0) (j := 1) (by decide) hij
    cases parts
    rename_i e parts
    cases parts
    rename_i hi hj
    simpa only [hi, hj, d] using permGram_apply G e 0 1
  have hrow (i : Fin 8) : (sum j, permGram G i j) = 8 + 7 * d := by
    rw [<- Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
    have h' : (sum j in Finset.univ.erase i, permGram G i j) = sum _j in Finset.univ.erase i, d :=
      Finset.sum_congr rfl fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [h']
    simp [Finset.card_erase_of_mem, nsmul_eq_mul]
    ring
  have h := (permGram_total G).trans ht
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hz : d = 0 := by norm_num at h; linarith
  intro i j
  by_cases hij : i = j
  next =>
    subst j
    simp [hdiag, Matrix.smul_apply, order]
  next =>
    simp [hoff i j hij, hz, hij, Matrix.smul_apply]

private theorem average_rowGram {A C : Matrix (Fin 8) (Fin 8) Rat}
    (hA : ButsonTowers.IsSignMatrix A) (hC : ButsonTowers.IsSignMatrix C)
    (hAcol : forall j, lineSum A j = 4) (hCcol : forall j, lineSum C j = 2) (i j : Fin 8) :
    (1 / 3 : Rat) * permGram (A * A^T) i j + (2 / 3 : Rat) * permGram (C * C^T) i j =
      (order (Fin 8) #* (1 : Matrix (Fin 8) (Fin 8) Rat)) i j := by
  let G := (1 / 3 : Rat) #* (A * A^T) + (2 / 3 : Rat) #* (C * C^T)
  have hdiag (Y : Matrix (Fin 8) (Fin 8) Rat) (hY : ButsonTowers.IsSignMatrix Y) (i : Fin 8) :
      (Y * Y^T) i i = 8 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, <- pow_two, fun k => sign_sq (hY i k)]
  have hd (i : Fin 8) : G i i = 8 := by
    norm_num [G, Matrix.add_apply, Matrix.smul_apply, hdiag A hA i, hdiag C hC i]
  have ht : (sum i, sum j, G i j) = 64 := by
    simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      <- Finset.mul_sum, <- sum_lineSq, hAcol, hCcol]
    norm_num
  have h := permGram_identity G hd ht i j
  simp only [permGram, G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, <- Finset.mul_sum, <- h]
  ring

private theorem sum_permuted_weight (k : Fin 2) (f : Permutation8 -> Rat) :
    (sum p : Permutation8, sum q : Permutation8, J8_permutedWeights (k, p, q) * f p) =
      J8_twoWeight k * (Inv.inv (order Permutation8) * sum p, f p) := by
  simp only [J8_permutedWeights, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, <- Finset.mul_sum]
  field_simp [permOrder_ne_zero]

private theorem permuteTile_grams (Y : Matrix (Fin 8) (Fin 8) Rat)
    (p q : Permutation8) (i j : Fin 8) :
    (permuteTile Y p q * (permuteTile Y p q)^T) i j = (Y * Y^T) (p i) (p j) /\
      ((permuteTile Y p q)^T * permuteTile Y p q) i j = (Y^T * Y) (q i) (q j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permuteTile]
  exact ctor[Equiv.sum_comp q (fun k => Y (p i) k * Y (p j) k),
    Equiv.sum_comp p (fun k => Y k (q i) * Y k (q j))]

theorem J8_permuted_regular_law {A C : Matrix (Fin 8) (Fin 8) Rat}
    (hA : ButsonTowers.IsSignMatrix A) (hC : ButsonTowers.IsSignMatrix C)
    (hAcol : forall j, lineSum A j = 4) (hCcol : forall j, lineSum C j = 2)
    (hArow : forall i, lineSum A^T i = 4) (hCrow : forall i, lineSum C^T i = 2) :
    GramLaw (J8_permutedTiles A C) J8_permutedWeights /\
      expectedDistance J8 (J8_permutedTiles A C) J8_permutedWeights = 64 / 3 := by
  let Y (k : Fin 2) := if k = 0 then A else C
  have hnorm : sum z, J8_permutedWeights z = 1 := by
    have h (k : Fin 2) : (sum p : Permutation8, sum q : Permutation8, J8_permutedWeights (k, p, q)) =
        J8_twoWeight k := by
      simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        permOrder_inv_mul] using sum_permuted_weight k (fun _ => 1)
    simp only [Fintype.sum_prod_type, h]
    norm_num [Fin.sum_univ_two, J8_twoWeight]
  refine ctor[ctor[?_, hnorm, ?_, ?_, ?_], ?_]
  next =>
    intro z
    have hw := J8_twoTile_law.nonneg z.1
    exact mul_nonneg hw (by positivity)
  next =>
    intro z i j
    unfold J8_permutedTiles permuteTile
    split
    next =>
      exact hA _ _
    next =>
      exact hC _ _
  next =>
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    change (sum k, sum p, sum q, J8_permutedWeights (k, p, q) *
      (permuteTile (Y k) p q * (permuteTile (Y k) p q)^T) i j) = _
    simp only [(permuteTile_grams _ _ _ _ _).1, sum_permuted_weight, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight]
    exact average_rowGram hA hC hAcol hCcol i j
  next =>
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    change (sum k, sum p, sum q, J8_permutedWeights (k, p, q) *
      ((permuteTile (Y k) p q)^T * permuteTile (Y k) p q) i j) = _
    simp only [(permuteTile_grams _ _ _ _ _).2]
    have hswap (k : Fin 2) : (sum p, sum q, J8_permutedWeights (k, p, q) *
        ((Y k)^T * Y k) (q i) (q j)) =
        sum p, sum q, J8_permutedWeights (k, p, q) * ((Y k)^T * Y k) (p i) (p j) :=
      Finset.sum_comm
    simp only [hswap, sum_permuted_weight, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight]
    simpa only [Matrix.transpose_transpose, permGram, Matrix.smul_apply, smul_eq_mul] using
      average_rowGram (A := A^T) (C := C^T) (fun i j => hA j i) (fun i j => hC j i)
        hArow hCrow i j
  next =>
    have hd (M : Matrix (Fin 8) (Fin 8) Rat) (n : Rat) (hM : forall j, lineSum M j = n) :
        distance J8 M = 32 - 4 * n := by
      simp only [distance, J8, one_mul, <- Finset.sum_div, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => M i j)]
      have hm : (sum j : Fin 8, sum i : Fin 8, M i j) = sum j, lineSum M j := rfl
      rw [hm]
      simp [hM]
      ring
    have hdp (k : Fin 2) (p q : Permutation8) :
        distance J8 (permuteTile (Y k) p q) = distance J8 (Y k) := by
      simp only [distance, J8, one_mul, permuteTile]
      calc
        _ = sum i, sum j, (1 - Y k (p i) j) / 2 := Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp q (fun j => (1 - Y k (p i) j) / 2)
        _ = _ := Equiv.sum_comp p (fun i => sum j, (1 - Y k i j) / 2)
    simp only [expectedDistance, Fintype.sum_prod_type]
    change (sum k, sum p, sum q, J8_permutedWeights (k, p, q) *
      distance J8 (permuteTile (Y k) p q)) = _
    simp only [hdp, sum_permuted_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      <- mul_assoc, permOrder_inv_mul, one_mul, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight, hd A 4 hAcol, hd C 2 hCcol]

end TensorRepair
