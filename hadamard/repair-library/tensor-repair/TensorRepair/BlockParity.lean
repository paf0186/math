import TensorRepair.Ascii
import TensorRepair.Parity
import Mathlib.Algebra.BigOperators.ModEq

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

variable {P : Type*} [Fintype P] [DecidableEq P]

private def rowNegative {I : Type*} [Fintype I] (H : Matrix I I Rat) (i : I) : Int :=
  sum j, negative (H i j)

private theorem rowNegative_modEq {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I Rat} (hH : ButsonTowers.IsHadamard H)
    (horder : Dvd.dvd (4 : Nat) (Fintype.card I)) (i k : I) :
    Int.ModEq 2 (rowNegative H i) (rowNegative H k) := by
  by_cases hik : i = k
  next =>
    subst k
    rfl
  let both : Int := sum j, negative (H i j) * negative (H k j)
  have hd : sum j, H i j * H k j = 0 := by
    have he := congrArg (fun M : Matrix I I Rat => M i k) hH.2.2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, hik] using he
  have he : (sum j, H i j * H k j) =
      order I - 2 * ((rowNegative H i + rowNegative H k - 2 * both : Int) : Rat) := by
    calc
      _ = sum j : I, (1 - 2 *
          (((negative (H i j) + negative (H k j) -
            2 * negative (H i j) * negative (H k j)) : Int) : Rat)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hH.2.1 i j with hi | hi <;> rcases hH.2.1 k j with hk | hk <;>
          norm_num [hi, hk, negative]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, <- Finset.mul_sum, Int.cast_sum, Int.cast_sub,
          Finset.sum_add_distrib, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          rowNegative, both, order]
        rw [Finset.mul_sum]
        congr 2
        ring_nf
  have hq : order I = 2 * ((rowNegative H i + rowNegative H k - 2 * both : Int) : Rat) := by
    linarith
  have hi : (Fintype.card I : Int) = 2 * (rowNegative H i + rowNegative H k - 2 * both) := by
    exact_mod_cast (show (Fintype.card I : Rat) = _ from hq)
  have parts := horder
  cases parts
  rename_i m hm
  have hm' : (Fintype.card I : Int) = 4 * (m : Int) := by exact_mod_cast hm
  change rowNegative H i % 2 = rowNegative H k % 2
  omega

def J8_blockRowNegatives (B : Matrix P P Rat) (H : Matrix (P >< Fin 8) (P >< Fin 8) Rat)
    (p : P) : Int :=
  sum q, sum i : Fin 8, sum j : Fin 8, negative (tile B H p q i j)

def J8_blockRowExcess (B : Matrix P P Rat) (H : Matrix (P >< Fin 8) (P >< Fin 8) Rat)
    (p : P) : Int :=
  64 * (Fintype.card P : Int) - 2 * J8_blockRowNegatives B H p

theorem J8_blockRowNegatives_even {B : Matrix P P Rat} {H : Matrix (P >< Fin 8) (P >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    Dvd.dvd 2 (J8_blockRowNegatives B H p) := by
  have hcard : Dvd.dvd 4 (Fintype.card (P >< Fin 8)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  have hline (i : Fin 8) : Int.ModEq 2 (sum q, sum j : Fin 8, negative (tile B H p q i j))
      (rowNegative H (p, 0)) := by
    apply Int.ModEq.trans _ (rowNegative_modEq hH hcard (p, i) (p, 0))
    unfold rowNegative
    rw [Fintype.sum_prod_type]
    apply Int.ModEq.sum
    intro q _
    rcases hB p q with hb | hb
    next =>
      simp [tile, hb]
    next =>
      have hh : (sum j : Fin 8, (negative (-(H (p,i) (q,j))) + negative (H (p,i) (q,j)))) = 8 := by
        calc
          _ = sum _j : Fin 8, (1 : Int) :=
            Finset.sum_congr rfl fun j _ => negative_neg (hH.2.1 (p,i) (q,j))
          _ = _ := by simp
      rw [Finset.sum_add_distrib] at hh
      simp only [Int.ModEq, tile, hb, neg_mul, one_mul]
      omega
  have hh := Int.ModEq.sum (s := (Finset.univ : Finset (Fin 8))) (fun i _ => hline i)
  unfold J8_blockRowNegatives
  rw [Finset.sum_comm]
  rw [Int.ModEq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  apply Int.modEq_zero_iff_dvd.mp
  change (sum i : Fin 8, sum q, sum j : Fin 8, negative (tile B H p q i j)) % 2 = 0 % 2
  omega

theorem J8_blockRowExcess_eq_sum {B : Matrix P P Rat} {H : Matrix (P >< Fin 8) (P >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    (J8_blockRowExcess B H p : Rat) = sum q, sum i : Fin 8, sum j : Fin 8, tile B H p q i j := by
  have hc : (J8_blockRowNegatives B H p : Rat) =
      sum q, sum i : Fin 8, sum j : Fin 8, (1 - tile B H p q i j) / 2 := by
    simp only [J8_blockRowNegatives, Int.cast_sum]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => negative_cast (sign_mul (hB p q) (hH.2.1 (p, i) (q, j)))
  push_cast [J8_blockRowExcess]
  rw [hc]
  simp only [<- Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem J8_blockRowExcess_dvd {B : Matrix P P Rat} {H : Matrix (P >< Fin 8) (P >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    Dvd.dvd 4 (J8_blockRowExcess B H p) := by
  have parts := J8_blockRowNegatives_even hB hH p
  cases parts
  rename_i m hm
  unfold J8_blockRowExcess
  omega

private theorem J8_blockRow_cost {B : Matrix P P Rat} {H : Matrix (P >< Fin 8) (P >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H) (p : P) :
    (sum q, distance J8 (tile B H p q)) = (J8_blockRowNegatives B H p : Rat) := by
  simp only [J8_blockRowNegatives, Int.cast_sum, distance, J8, one_mul]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => (negative_cast (sign_mul (hB p q) (hH.2.1 (p,i) (q,j)))).symm

theorem J8_factor_four_excess {B : Matrix (Fin 4) (Fin 4) Rat}
    {H : Matrix (Fin 4 >< Fin 8) (Fin 4 >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsHadamard H)
    (hgain : distance (tensor B J8) H < 352) :
    let e := sum p, J8_blockRowExcess B H p
    e = 324 \/ e = 328 \/ e = 332 \/ e = 336 := by
  let e := sum p, J8_blockRowExcess B H p
  have he : forall p, J8_blockRowExcess B H p <= 84 := by
    intro p
    have h := J8_block_row_bound hB hH p
    rw [J8_blockRow_cost hB hH] at h
    norm_num [order] at h
    have h' : (256 : Int) <= 3 * J8_blockRowNegatives B H p := by
      exact_mod_cast (show (256 : Rat) <= 3 * (J8_blockRowNegatives B H p : Rat) by linarith)
    have hd := J8_blockRowExcess_dvd hB hH p
    simp only [J8_blockRowExcess, Fintype.card_fin, Nat.cast_ofNat] at hd
    simp only [J8_blockRowExcess, Fintype.card_fin, Nat.cast_ofNat]
    omega
  have hemax : e <= 336 := by
    simpa [e] using Finset.sum_le_sum (fun p (_ : p mem Finset.univ) => he p)
  have he4 : Dvd.dvd 4 e :=
    Finset.dvd_sum fun p _ => J8_blockRowExcess_dvd hB hH p
  have hd : (e : Rat) = 1024 - 2 * distance (tensor B J8) H := by
    rw [tile_distance]
    simp only [J8_blockRow_cost hB hH]
    simp [e, J8_blockRowExcess, Finset.sum_sub_distrib, <- Finset.mul_sum]
  have he320 : 320 < e := by
    exact_mod_cast (show (320 : Rat) < (e : Rat) by linarith)
  change e = 324 \/ e = 328 \/ e = 332 \/ e = 336
  omega

end TensorRepair
