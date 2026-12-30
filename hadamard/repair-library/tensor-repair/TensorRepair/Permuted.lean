import TensorRepair.Equality

open Matrix
open scoped BigOperators

namespace TensorRepair

abbrev Permutation8 := Equiv.Perm (Fin 8)
abbrev PermutedTileIndex := Fin 2 × Permutation8 × Permutation8

private def permuteTile (A : Matrix (Fin 8) (Fin 8) ℚ) (p q : Permutation8) :
    Matrix (Fin 8) (Fin 8) ℚ := fun i j => A (p i) (q j)

def J8_permutedTiles (A C : Matrix (Fin 8) (Fin 8) ℚ)
    (z : PermutedTileIndex) : Matrix (Fin 8) (Fin 8) ℚ :=
  permuteTile (if z.1 = 0 then A else C) z.2.1 z.2.2

noncomputable def J8_permutedWeights (z : PermutedTileIndex) : ℚ :=
  J8_twoWeight z.1 * (order Permutation8 ^ 2)⁻¹

private noncomputable def permGram (G : Matrix (Fin 8) (Fin 8) ℚ) (i j : Fin 8) : ℚ :=
  (order Permutation8)⁻¹ * ∑ p : Permutation8, G (p i) (p j)

private theorem permOrder_ne_zero : order Permutation8 ≠ 0 := by
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card Permutation8 ≠ 0)

private theorem permGram_apply (G : Matrix (Fin 8) (Fin 8) ℚ) (p : Permutation8) (i j : Fin 8) :
    permGram G (p i) (p j) = permGram G i j := by
  unfold permGram
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight p) (fun q : Permutation8 => G (q i) (q j))

private theorem permGram_total (G : Matrix (Fin 8) (Fin 8) ℚ) :
    (∑ i, ∑ j, permGram G i j) = ∑ i, ∑ j, G i j := by
  have hperm (p : Permutation8) : (∑ i, ∑ j, G (p i) (p j)) = ∑ i, ∑ j, G i j := by
    calc
      _ = ∑ i, ∑ j, G (p i) j := Finset.sum_congr rfl fun i _ => Equiv.sum_comp p (G (p i))
      _ = _ := Equiv.sum_comp p (fun i => ∑ j, G i j)
  have hsum : (∑ i, ∑ j, ∑ p : Permutation8, G (p i) (p j)) =
      ∑ p : Permutation8, ∑ i, ∑ j, G (p i) (p j) := by
    calc
      _ = ∑ i, ∑ p : Permutation8, ∑ j, G (p i) (p j) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  simp only [permGram, ← Finset.mul_sum, hsum, hperm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ permOrder_ne_zero, one_mul]

private theorem exists_pair_permutation {i j k l : Fin 8} (hij : i ≠ j) (hkl : k ≠ l) :
    ∃ e : Permutation8, e i = k ∧ e j = l := by
  let p := Equiv.swap i k
  have hpi : p i = k := Equiv.swap_apply_left _ _
  have hpj : p j ≠ k := hpi ▸ p.injective.ne hij.symm
  refine ⟨p.trans (Equiv.swap (p j) l), ?_, ?_⟩
  · rw [Equiv.trans_apply, hpi, Equiv.swap_apply_of_ne_of_ne hpj.symm hkl]
  · exact Equiv.swap_apply_left _ _

private theorem permGram_identity (G : Matrix (Fin 8) (Fin 8) ℚ)
    (hd : ∀ i, G i i = 8) (ht : (∑ i, ∑ j, G i j) = 64) :
    ∀ i j, permGram G i j = (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) i j := by
  have hdiag (i : Fin 8) : permGram G i i = 8 := by
    simp only [permGram, hd, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ permOrder_ne_zero, one_mul]
  let d := permGram G 0 1
  have hoff (i j : Fin 8) (hij : i ≠ j) : permGram G i j = d := by
    obtain ⟨e, hi, hj⟩ := exists_pair_permutation (i := 0) (j := 1) (by decide) hij
    simpa only [hi, hj, d] using permGram_apply G e 0 1
  have hrow (i : Fin 8) : (∑ j, permGram G i j) = 8 + 7 * d := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
    have h' : (∑ j ∈ Finset.univ.erase i, permGram G i j) = ∑ _j ∈ Finset.univ.erase i, d :=
      Finset.sum_congr rfl fun j hj => hoff i j (Finset.ne_of_mem_erase hj).symm
    rw [h']
    simp [Finset.card_erase_of_mem, nsmul_eq_mul]
    ring
  have h := (permGram_total G).trans ht
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hz : d = 0 := by norm_num at h; linarith
  intro i j
  by_cases hij : i = j
  · subst j
    simp [hdiag, Matrix.smul_apply, order]
  · simp [hoff i j hij, hz, hij, Matrix.smul_apply]

private theorem average_rowGram {A C : Matrix (Fin 8) (Fin 8) ℚ}
    (hA : ButsonTowers.IsSignMatrix A) (hC : ButsonTowers.IsSignMatrix C)
    (hAcol : ∀ j, lineSum A j = 4) (hCcol : ∀ j, lineSum C j = 2) (i j : Fin 8) :
    (1 / 3 : ℚ) * permGram (A * Aᵀ) i j + (2 / 3 : ℚ) * permGram (C * Cᵀ) i j =
      (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) i j := by
  let G := (1 / 3 : ℚ) • (A * Aᵀ) + (2 / 3 : ℚ) • (C * Cᵀ)
  have hdiag (Y : Matrix (Fin 8) (Fin 8) ℚ) (hY : ButsonTowers.IsSignMatrix Y) (i : Fin 8) :
      (Y * Yᵀ) i i = 8 := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, ← pow_two, fun k => sign_sq (hY i k)]
  have hd (i : Fin 8) : G i i = 8 := by
    norm_num [G, Matrix.add_apply, Matrix.smul_apply, hdiag A hA i, hdiag C hC i]
  have ht : (∑ i, ∑ j, G i j) = 64 := by
    simp only [G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← sum_lineSq, hAcol, hCcol]
    norm_num
  have h := permGram_identity G hd ht i j
  simp only [permGram, G, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← h]
  ring

private theorem sum_permuted_weight (k : Fin 2) (f : Permutation8 → ℚ) :
    (∑ p : Permutation8, ∑ q : Permutation8, J8_permutedWeights (k, p, q) * f p) =
      J8_twoWeight k * ((order Permutation8)⁻¹ * ∑ p, f p) := by
  simp only [J8_permutedWeights, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [permOrder_ne_zero]

private theorem permuteTile_grams (Y : Matrix (Fin 8) (Fin 8) ℚ)
    (p q : Permutation8) (i j : Fin 8) :
    (permuteTile Y p q * (permuteTile Y p q)ᵀ) i j = (Y * Yᵀ) (p i) (p j) ∧
      ((permuteTile Y p q)ᵀ * permuteTile Y p q) i j = (Yᵀ * Y) (q i) (q j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permuteTile]
  exact ⟨Equiv.sum_comp q (fun k => Y (p i) k * Y (p j) k),
    Equiv.sum_comp p (fun k => Y k (q i) * Y k (q j))⟩

theorem J8_permuted_regular_law {A C : Matrix (Fin 8) (Fin 8) ℚ}
    (hA : ButsonTowers.IsSignMatrix A) (hC : ButsonTowers.IsSignMatrix C)
    (hAcol : ∀ j, lineSum A j = 4) (hCcol : ∀ j, lineSum C j = 2)
    (hArow : ∀ i, lineSum Aᵀ i = 4) (hCrow : ∀ i, lineSum Cᵀ i = 2) :
    GramLaw (J8_permutedTiles A C) J8_permutedWeights ∧
      expectedDistance J8 (J8_permutedTiles A C) J8_permutedWeights = 64 / 3 := by
  let Y (k : Fin 2) := if k = 0 then A else C
  have hnorm : ∑ z, J8_permutedWeights z = 1 := by
    have h (k : Fin 2) : (∑ p : Permutation8, ∑ q : Permutation8, J8_permutedWeights (k, p, q)) =
        J8_twoWeight k := by
      simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        inv_mul_cancel₀ permOrder_ne_zero] using sum_permuted_weight k (fun _ => 1)
    simp only [Fintype.sum_prod_type, h]
    norm_num [Fin.sum_univ_two, J8_twoWeight]
  refine ⟨⟨?_, hnorm, ?_, ?_, ?_⟩, ?_⟩
  · intro z
    have hw := J8_twoTile_law.nonneg z.1
    exact mul_nonneg hw (by positivity)
  · intro z i j
    unfold J8_permutedTiles permuteTile
    split
    · exact hA _ _
    · exact hC _ _
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    change (∑ k, ∑ p, ∑ q, J8_permutedWeights (k, p, q) *
      (permuteTile (Y k) p q * (permuteTile (Y k) p q)ᵀ) i j) = _
    simp only [(permuteTile_grams _ _ _ _ _).1, sum_permuted_weight, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight]
    exact average_rowGram hA hC hAcol hCcol i j
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
    change (∑ k, ∑ p, ∑ q, J8_permutedWeights (k, p, q) *
      ((permuteTile (Y k) p q)ᵀ * permuteTile (Y k) p q) i j) = _
    simp only [(permuteTile_grams _ _ _ _ _).2]
    have hswap (k : Fin 2) : (∑ p, ∑ q, J8_permutedWeights (k, p, q) *
        ((Y k)ᵀ * Y k) (q i) (q j)) =
        ∑ p, ∑ q, J8_permutedWeights (k, p, q) * ((Y k)ᵀ * Y k) (p i) (p j) :=
      Finset.sum_comm
    simp only [hswap, sum_permuted_weight, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight]
    simpa only [Matrix.transpose_transpose, permGram, Matrix.smul_apply, smul_eq_mul] using
      average_rowGram (A := Aᵀ) (C := Cᵀ) (fun i j => hA j i) (fun i j => hC j i)
        hArow hCrow i j
  · have hd (M : Matrix (Fin 8) (Fin 8) ℚ) (n : ℚ) (hM : ∀ j, lineSum M j = n) :
        distance J8 M = 32 - 4 * n := by
      simp only [distance, J8, one_mul, ← Finset.sum_div, Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun i j => M i j)]
      have hm : (∑ j : Fin 8, ∑ i : Fin 8, M i j) = ∑ j, lineSum M j := rfl
      rw [hm]
      simp [hM]
      ring
    have hdp (k : Fin 2) (p q : Permutation8) :
        distance J8 (permuteTile (Y k) p q) = distance J8 (Y k) := by
      simp only [distance, J8, one_mul, permuteTile]
      calc
        _ = ∑ i, ∑ j, (1 - Y k (p i) j) / 2 := Finset.sum_congr rfl fun i _ =>
          Equiv.sum_comp q (fun j => (1 - Y k (p i) j) / 2)
        _ = _ := Equiv.sum_comp p (fun i => ∑ j, (1 - Y k i j) / 2)
    simp only [expectedDistance, Fintype.sum_prod_type]
    change (∑ k, ∑ p, ∑ q, J8_permutedWeights (k, p, q) *
      distance J8 (permuteTile (Y k) p q)) = _
    simp only [hdp, sum_permuted_weight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ permOrder_ne_zero, one_mul, Fin.sum_univ_two]
    norm_num [Y, J8_twoWeight, hd A 4 hAcol, hd C 2 hCcol]

end TensorRepair
