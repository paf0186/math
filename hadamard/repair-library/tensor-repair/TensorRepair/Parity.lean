import TensorRepair.Excess

open Matrix
open scoped BigOperators

namespace TensorRepair

def negative (x : ℚ) : ℤ := if x = -1 then 1 else 0

theorem negative_cast {x : ℚ} (hx : x = 1 ∨ x = -1) :
    (negative x : ℚ) = (1 - x) / 2 := by
  rcases hx with rfl | rfl <;> norm_num [negative]

theorem negative_neg {x : ℚ} (hx : x = 1 ∨ x = -1) :
    negative (-x) + negative x = 1 := by
  rcases hx with rfl | rfl <;> norm_num [negative]

theorem J8_block_row_bound {P : Type*} [Fintype P] [DecidableEq P]
    {B : Matrix P P ℚ} {H : Matrix (P × Fin 8) (P × Fin 8) ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    (64 / 3) * order P ≤ ∑ q, distance J8 (tile B H p q) := by
  let Y := tile B H p
  have hsign (q : P) : ButsonTowers.IsSignMatrix (Y q) :=
    fun i j => sign_mul (hB p q) (hH.2.1 (p,i) (q,j))
  have h := Finset.sum_le_sum (fun q (_ : q ∈ Finset.univ) => excessDual_cert (hsign q))
  have hp := expected_pairing excessDual (fun q => Y q * (Y q)ᵀ) (fun _ => 1)
  simp only [one_mul, one_smul] at hp
  change ∑ q, gramPairing excessDual (Y q * (Y q)ᵀ) =
    gramPairing excessDual (∑ q, tile B H p q * (tile B H p q)ᵀ) at hp
  rw [tile_rowGram hB hH] at hp
  rw [Finset.sum_add_distrib, hp] at h
  have he (x : ℚ) :
      gramPairing excessDual (x • (1 : Matrix (Fin 8) (Fin 8) ℚ)) = -(2 * x / 3) := by
    simp [gramPairing, excessDual, Fin.sum_univ_succ, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  rw [he] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, order, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
  linarith

private abbrev Index16 := Fin 2 × Fin 8

private def rowNeg (H : Matrix Index16 Index16 ℚ) (i : Index16) : ℤ := ∑ j, negative (H i j)

private theorem rowNeg_same_parity {H : Matrix Index16 Index16 ℚ}
    (hH : ButsonTowers.IsHadamard H) (i k : Index16) :
    rowNeg H i % 2 = rowNeg H k % 2 := by
  by_cases hik : i = k
  · simp [hik]
  let both : ℤ := ∑ j, negative (H i j) * negative (H k j)
  have hd : ∑ j, H i j * H k j = 0 := by
    have he := congrArg (fun M : Matrix Index16 Index16 ℚ => M i k) hH.2.2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, hik] using he
  have he : ∑ j, H i j * H k j =
      16 - 2 * (((rowNeg H i + rowNeg H k - 2 * both) : ℤ) : ℚ) := by
    calc
      _ = ∑ j : Index16, (1 - 2 *
          (((negative (H i j) + negative (H k j) -
            2 * negative (H i j) * negative (H k j)) : ℤ) : ℚ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hH.2.1 i j with hi | hi <;> rcases hH.2.1 k j with hk | hk <;>
          norm_num [hi, hk, negative]
      _ = _ := by
        push_cast
        simp only [rowNeg, both, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Int.cast_sum, Int.cast_mul, Int.cast_ofNat, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat, mul_one]
        ring_nf
        rw [← Finset.sum_mul]
        ring
  have hf : (8 : ℚ) = (((rowNeg H i + rowNeg H k - 2 * both) : ℤ) : ℚ) := by
    linarith
  have hh : (8 : ℤ) = rowNeg H i + rowNeg H k - 2 * both := by exact_mod_cast hf
  omega

private def tileRowNeg (B : Matrix (Fin 2) (Fin 2) ℚ) (H : Matrix Index16 Index16 ℚ)
    (p : Fin 2) (i : Fin 8) : ℤ := ∑ q : Fin 2, ∑ j : Fin 8, negative (tile B H p q i j)

private theorem tileRowNeg_parity {B : Matrix (Fin 2) (Fin 2) ℚ} {H : Matrix Index16 Index16 ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H)
    (p : Fin 2) (i : Fin 8) :
    tileRowNeg B H p i % 2 = rowNeg H (p,i) % 2 := by
  have hp (q : Fin 2) :
      (∑ j : Fin 8, negative (tile B H p q i j)) % 2 =
        (∑ j : Fin 8, negative (H (p,i) (q,j))) % 2 := by
    rcases hB p q with h | h
    · simp [tile, h]
    · have hh : (∑ j : Fin 8, (negative (-(H (p,i) (q,j))) + negative (H (p,i) (q,j)))) = 8 := by
        calc
          _ = ∑ _j : Fin 8, (1 : ℤ) :=
            Finset.sum_congr rfl fun j _ => negative_neg (hH.2.1 (p,i) (q,j))
          _ = _ := by simp
      rw [Finset.sum_add_distrib] at hh
      simp only [tile, h, neg_mul, one_mul]
      omega
  unfold tileRowNeg rowNeg
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have h0 := hp 0
  have h1 := hp 1
  omega

theorem J8_factor_two_lower {B : Matrix (Fin 2) (Fin 2) ℚ} {H : Matrix Index16 Index16 ℚ}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) :
    88 ≤ distance (tensor B J8) H := by
  rw [tile_distance]
  have hb (p : Fin 2) : 44 ≤ ∑ q : Fin 2, distance J8 (tile B H p q) := by
    let E := ∑ i : Fin 8, tileRowNeg B H p i
    have hpar (i : Fin 8) : tileRowNeg B H p i % 2 = tileRowNeg B H p 0 % 2 := by
      rw [tileRowNeg_parity hB hH p i, tileRowNeg_parity hB hH p 0,
        rowNeg_same_parity hH (p,i) (p,0)]
    have he : E % 2 = 0 := by
      dsimp only [E]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
      change (tileRowNeg B H p 0 + (tileRowNeg B H p 1 + (tileRowNeg B H p 2 +
        (tileRowNeg B H p 3 + (tileRowNeg B H p 4 + (tileRowNeg B H p 5 +
        (tileRowNeg B H p 6 + (tileRowNeg B H p 7 + 0)))))))) % 2 = 0
      have h1 := hpar 1
      have h2 := hpar 2
      have h3 := hpar 3
      have h4 := hpar 4
      have h5 := hpar 5
      have h6 := hpar 6
      have h7 := hpar 7
      omega
    have hcost : (∑ q : Fin 2, distance J8 (tile B H p q)) = (E : ℚ) := by
      simp only [E, tileRowNeg, Int.cast_sum, distance, J8, one_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun j _ =>
          (negative_cast (sign_mul (hB p q) (hH.2.1 (p,i) (q,j)))).symm
    have hx := J8_block_row_bound hB hH p
    rw [hcost] at hx ⊢
    have hn : (128 : ℚ) ≤ 3 * (E : ℚ) := by norm_num [order] at hx; linarith
    have hh : 128 ≤ 3 * E := by exact_mod_cast hn
    exact_mod_cast (show (44 : ℤ) ≤ E by omega)
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => hb p
  norm_num at hsum ⊢
  exact hsum

end TensorRepair
