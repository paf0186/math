import TensorRepair.Costs

open Matrix
open scoped BigOperators

namespace TensorRepair

def J8 : Matrix (Fin 8) (Fin 8) ℚ := fun _ _ => 1

def lineSum (Y : Matrix (Fin 8) (Fin 8) ℚ) (j : Fin 8) := ∑ i, Y i j

theorem lineSum_even {Y : Matrix (Fin 8) (Fin 8) ℚ}
    (h : ButsonTowers.IsSignMatrix Y) (j : Fin 8) :
    ∃ k : ℤ, lineSum Y j = 2 * (k : ℚ) := by
  classical
  let m := (Finset.univ.filter fun i : Fin 8 => Y i j = -1).card
  have hh : ∀ i, Y i j = 1 - 2 * (if Y i j = -1 then (1 : ℚ) else 0) := by
    intro i
    rcases h i j with e | e <;> norm_num [e]
  have hsum : ∑ i : Fin 8, (if Y i j = -1 then (1 : ℚ) else 0) = m := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine ⟨4 - (m : ℤ), ?_⟩
  rw [show lineSum Y j = ∑ i : Fin 8, (1 - 2 * (if Y i j = -1 then (1 : ℚ) else 0)) from
    Finset.sum_congr rfl fun i _ => hh i]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  norm_num
  ring

theorem lineSum_inequality {Y : Matrix (Fin 8) (Fin 8) ℚ}
    (h : ButsonTowers.IsSignMatrix Y) (j : Fin 8) :
    6 * lineSum Y j ≤ (lineSum Y j)^2 + 8 := by
  obtain ⟨k, hk⟩ := lineSum_even h j
  rw [hk]
  have hm : k ≤ 1 ∨ 2 ≤ k := by omega
  rcases hm with hm | hm
  · have hh : (k : ℚ) ≤ 1 := by exact_mod_cast hm
    nlinarith [mul_nonneg (show 0 ≤ 1 - (k : ℚ) by linarith)
      (show 0 ≤ 2 - (k : ℚ) by linarith)]
  · have hh : 2 ≤ (k : ℚ) := by exact_mod_cast hm
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) - 1 by linarith)
      (show 0 ≤ (k : ℚ) - 2 by linarith)]

theorem lineSum_slack {Y : Matrix (Fin 8) (Fin 8) ℚ}
    (h : ButsonTowers.IsSignMatrix Y) (j : Fin 8)
    (he : lineSum Y j ≠ 2 ∧ lineSum Y j ≠ 4) :
    8 ≤ (lineSum Y j - 2) * (lineSum Y j - 4) := by
  obtain ⟨k, hk⟩ := lineSum_even h j
  have h1 : k ≠ 1 := by intro hk'; apply he.1; norm_num [hk, hk']
  have h2 : k ≠ 2 := by intro hk'; apply he.2; norm_num [hk, hk']
  rcases (show k ≤ 0 ∨ 3 ≤ k by omega) with hlo | hhi
  · have hlo' : (k : ℚ) ≤ 0 := by exact_mod_cast hlo
    rw [hk]
    nlinarith [sq_nonneg (k : ℚ)]
  · have hhi' : 3 ≤ (k : ℚ) := by exact_mod_cast hhi
    rw [hk]
    nlinarith [mul_nonneg (show 0 ≤ (k : ℚ) by linarith)
      (show 0 ≤ (k : ℚ) - 3 by linarith)]

def excessDual : Matrix (Fin 8) (Fin 8) ℚ := fun _ _ => -(1 / 12)

theorem excessDual_cert {Y : Matrix (Fin 8) (Fin 8) ℚ} (h : ButsonTowers.IsSignMatrix Y) :
    80 / 3 + gramPairing excessDual (Y * Yᵀ) ≤ distance J8 Y := by
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => lineSum_inequality h j
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  norm_num at hs
  have hpair : gramPairing excessDual (Y * Yᵀ) =
      -(1 / 12) * ∑ j, (lineSum Y j)^2 := by
    simp only [gramPairing, excessDual, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8, Y i k * Y j k := by
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, Y i k * Y j k := Finset.sum_comm
      _ = _ := by
        simp only [lineSum, pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  have hd : distance J8 Y = 32 - (∑ j, lineSum Y j) / 2 := by
    simp only [distance, J8, one_mul, lineSum, ← Finset.sum_div, Finset.sum_sub_distrib]
    norm_num
    rw [← Finset.sum_comm (f := fun j i => Y i j)]
    ring
  rw [hpair, hd]
  linarith

theorem J8_lower {Ω : Type*} [Fintype Ω] {Y : Ω → Matrix (Fin 8) (Fin 8) ℚ}
    {w : Ω → ℚ} (h : GramLaw Y w) :
    64 / 3 ≤ expectedDistance J8 Y w := by
  have hd := weakDual h J8 excessDual 0 (80 / 3) (fun z => by
    simpa [gramPairing] using excessDual_cert (h.sign z))
  have he : gramPairing excessDual (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) =
      -(16 / 3) := by decide +kernel
  have hz : gramPairing (0 : Matrix (Fin 8) (Fin 8) ℚ)
      (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) = 0 := by simp [gramPairing]
  rw [he, hz] at hd
  linarith

def unpack8 (w : Array Nat) : Matrix (Fin 8) (Fin 8) ℚ := fun i j =>
  if (w[i.val]?.getD 0).testBit j.val then -1 else 1

def J8_repair : Matrix (Fin 8) (Fin 8) ℚ := unpack8 #[1, 84, 50, 152, 14, 164, 194, 104]

theorem unpack8_sign (w : Array Nat) : ButsonTowers.IsSignMatrix (unpack8 w) := by
  intro i j
  unfold unpack8
  split <;> simp

theorem J8_repair_hadamard : ButsonTowers.IsHadamard J8_repair := by
  refine ⟨by decide, unpack8_sign _, ?_⟩
  ext i j
  exact (by decide +kernel : ∀ i j, (J8_repair * J8_repairᵀ) i j =
    (order (Fin 8) • (1 : Matrix (Fin 8) (Fin 8) ℚ)) i j) i j

theorem J8_repair_cost : distance J8 J8_repair = 22 := by decide +kernel

theorem singleton_law {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℚ}
    (hH : ButsonTowers.IsHadamard H) :
    GramLaw (fun _ : Unit => H) (fun _ => 1) := by
  refine ⟨by intro z; norm_num, by simp, fun _ => hH.2.1, ?_, ?_⟩
  · simpa using hH.2.2
  · simpa using columnGram hH

theorem J8_original_lower {Y : Matrix (Fin 8) (Fin 8) ℚ}
    (h : ButsonTowers.IsHadamard Y) : 22 ≤ distance J8 Y := by
  have hb := J8_lower (singleton_law h)
  have hs : 64 / 3 ≤ distance J8 Y := by simpa [expectedDistance] using hb
  have hd : distance J8 Y = (((Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      J8 p.1 p.2 ≠ Y p.1 p.2).card : ℕ) : ℚ) := by
    calc
      _ = ∑ i, ∑ j, if J8 i j ≠ Y i j then (1 : ℚ) else 0 :=
        distance_eq (X := J8) (fun _ _ => Or.inl rfl) h.2.1
      _ = ∑ p : Fin 8 × Fin 8, if J8 p.1 p.2 ≠ Y p.1 p.2 then (1 : ℚ) else 0 :=
        (Fintype.sum_prod_type (fun p : Fin 8 × Fin 8 => if J8 p.1 p.2 ≠ Y p.1 p.2
          then (1 : ℚ) else 0)).symm
      _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hd] at hs ⊢
  have hh : 64 ≤ 3 * ((Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      J8 p.1 p.2 ≠ Y p.1 p.2).card : ℚ) := by linarith
  have hn : 64 ≤ 3 * (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
      J8 p.1 p.2 ≠ Y p.1 p.2).card := by exact_mod_cast hh
  exact_mod_cast (show 22 ≤ (Finset.univ.filter fun p : Fin 8 × Fin 8 =>
    J8 p.1 p.2 ≠ Y p.1 p.2).card by omega)

end TensorRepair
