import TensorRepair.Excess
import TensorRepair.Design

open Matrix
open scoped BigOperators

namespace TensorRepair

private def codes : Array (Array ℤ) :=
  #[#[1,2,3,4], #[-2,1,-8,7], #[-3,8,1,-6], #[-4,-7,6,1]]

/-- The signed source block and its cyclic argument in the order-twelve array. -/
private def position (p q : Fin 12) : ℚ × ℕ × ℕ :=
  let a := p.val / 3
  let b := q.val / 3
  let i := p.val % 3
  let j := q.val % 3
  let code := (codes[a]?.getD #[])[b]?.getD 1
  let k := if a = b then (j + 3 - i) % 3 else
    if code.natAbs ≤ 4 then (6 - i - j) % 3 else (i + j) % 3
  (if code < 0 then -1 else 1, (code.natAbs - 1) % 4, k)

/-- Four entries per row take the two-minus tile. -/
private def firstColor (p q : Fin 12) : Bool :=
  let (_, a, k) := position p q
  decide ((a < 2 ∧ k = 0) ∨ (2 ≤ a ∧ k = 1))

def J8_factor : Matrix (Fin 12) (Fin 12) ℚ := fun p q =>
  let (s, a, k) := position p q
  s * (if a ≠ 0 ∧ k = 0 then -1 else 1)

def J8_outerA : Matrix (Fin 12) (Fin 12) ℚ :=
  fun p q => if firstColor p q then J8_factor p q else 0

def J8_outerC : Matrix (Fin 12) (Fin 12) ℚ :=
  fun p q => if firstColor p q then 0 else J8_factor p q

private def circulant8 (mask : ℕ) : Matrix (Fin 8) (Fin 8) ℚ := fun i j =>
  if mask.testBit ((j.val + 8 - i.val) % 8) then -1 else 1

def J8_innerA : Matrix (Fin 8) (Fin 8) ℚ := circulant8 17

def J8_innerC : Matrix (Fin 8) (Fin 8) ℚ := circulant8 11

def J8_mixed : Matrix (Fin 12 × Fin 8) (Fin 12 × Fin 8) ℚ :=
  tensor J8_outerA J8_innerA + tensor J8_outerC J8_innerC

private theorem J8_outerA_gram :
    J8_outerA * J8_outerAᵀ = (4 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
  ext p q
  exact (by decide +kernel : ∀ p q, (J8_outerA * J8_outerAᵀ) p q =
    ((4 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ)) p q) p q

private theorem J8_outerC_gram :
    J8_outerC * J8_outerCᵀ = (8 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ) := by
  ext p q
  exact (by decide +kernel : ∀ p q, (J8_outerC * J8_outerCᵀ) p q =
    ((8 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ)) p q) p q

private theorem J8_outer_mixed :
    J8_outerC * J8_outerAᵀ = -(J8_outerA * J8_outerCᵀ) := by
  ext p q
  rw [Matrix.neg_apply]
  exact (by decide +kernel : ∀ p q, (J8_outerC * J8_outerAᵀ) p q =
    -(J8_outerA * J8_outerCᵀ) p q) p q

private theorem J8_inner_mixed : J8_innerC * J8_innerAᵀ = J8_innerA * J8_innerCᵀ := by
  ext i j
  exact (by decide +kernel : ∀ i j, (J8_innerC * J8_innerAᵀ) i j =
    (J8_innerA * J8_innerCᵀ) i j) i j

private theorem J8_inner_gram :
    (4 : ℚ) • (J8_innerA * J8_innerAᵀ) + (8 : ℚ) • (J8_innerC * J8_innerCᵀ) =
      (96 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (by decide +kernel : ∀ i j,
    4 * (J8_innerA * J8_innerAᵀ) i j + 8 * (J8_innerC * J8_innerCᵀ) i j =
      96 * (1 : Matrix (Fin 8) (Fin 8) ℚ) i j) i j

private theorem J8_factor_sign : ButsonTowers.IsSignMatrix J8_factor := by
  intro p q
  have hs : (position p q).1 = 1 ∨ (position p q).1 = -1 := by
    unfold position
    dsimp only
    split <;> simp
  unfold J8_factor
  generalize hp : position p q = z
  obtain ⟨s, a, k⟩ := z
  have hs' : s = 1 ∨ s = -1 := by simpa [hp] using hs
  have ht : (if a ≠ 0 ∧ k = 0 then (-1 : ℚ) else 1) = 1 ∨
      (if a ≠ 0 ∧ k = 0 then (-1 : ℚ) else 1) = -1 := by
    by_cases h : a ≠ 0 ∧ k = 0 <;> simp [h]
  exact sign_mul hs' ht

private theorem J8_innerA_sign : ButsonTowers.IsSignMatrix J8_innerA := by
  intro i j
  unfold J8_innerA circulant8
  split <;> simp

private theorem J8_innerC_sign : ButsonTowers.IsSignMatrix J8_innerC := by
  intro i j
  unfold J8_innerC circulant8
  split <;> simp

theorem J8_factor_hadamard : ButsonTowers.IsHadamard J8_factor := by
  refine ⟨by decide, J8_factor_sign, ?_⟩
  have h : J8_factor = J8_outerA + J8_outerC := by
    ext p q
    by_cases hc : firstColor p q <;> simp [J8_outerA, J8_outerC, hc]
  conv_lhs => rw [h]
  rw [Matrix.transpose_add, add_mul, mul_add, mul_add,
    J8_outerA_gram, J8_outerC_gram, J8_outer_mixed]
  ext p q
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
    order, Fintype.card_fin]
  ring

theorem J8_mixed_hadamard : ButsonTowers.IsHadamard J8_mixed := by
  refine design_lift (B := J8_factor) (by decide) (by decide) J8_factor_sign
    J8_innerA_sign J8_innerC_sign ?_ J8_outerA_gram J8_outerC_gram
    J8_outer_mixed J8_inner_mixed J8_inner_gram
  intro p q
  by_cases h : firstColor p q <;> simp [J8_outerA, J8_outerC, h]

def J8_twoTile (z : Fin 2) : Matrix (Fin 8) (Fin 8) ℚ :=
  if z = 0 then J8_innerA else J8_innerC

def J8_twoWeight (z : Fin 2) : ℚ := if z = 0 then 1/3 else 2/3

theorem J8_twoTile_law : GramLaw J8_twoTile J8_twoWeight := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [J8_twoTile, hz, J8_innerA_sign, J8_innerC_sign]
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (by decide +kernel : ∀ i j,
      (∑ z, J8_twoWeight z * (J8_twoTile z * (J8_twoTile z)ᵀ) i j) =
      order (Fin 8) * (1 : Matrix (Fin 8) (Fin 8) ℚ) i j) i j
  · ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact (by decide +kernel : ∀ i j,
      (∑ z, J8_twoWeight z * ((J8_twoTile z)ᵀ * J8_twoTile z) i j) =
      order (Fin 8) * (1 : Matrix (Fin 8) (Fin 8) ℚ) i j) i j

theorem J8_twoTile_cost : expectedDistance J8 J8_twoTile J8_twoWeight = 64 / 3 := by
  decide +kernel

theorem J8_mixed_distance : distance (tensor J8_factor J8) J8_mixed = 3072 := by
  rw [tile_distance]
  have ht (p q : Fin 12) :
      tile J8_factor J8_mixed p q = if firstColor p q then J8_innerA else J8_innerC := by
    ext i j
    simp only [tile, J8_mixed, Matrix.add_apply, tensor, J8_outerA, J8_outerC]
    cases hc : firstColor p q <;>
      simp [hc, ← mul_assoc, ← pow_two, sign_sq (J8_factor_sign p q)]
  simp_rw [ht]
  have ha : distance J8 J8_innerA = 16 := by decide +kernel
  have hc : distance J8 J8_innerC = 24 := by decide +kernel
  have hd (p q : Fin 12) :
      distance J8 (if firstColor p q then J8_innerA else J8_innerC) =
      if firstColor p q then 16 else 24 := by
    by_cases h : firstColor p q <;> simp [h, ha, hc]
  simp_rw [hd]
  decide +kernel

theorem J8_attains_fractional :
    sInf (fractionalCosts J8) = (64 : ℝ) / 3 ∧
    sInf (stabilizedCosts J8) = (64 : ℝ) / 3 ∧
    sInf (repairCosts J8) = 22 := by
  have hX : ButsonTowers.IsSignMatrix J8 := fun _ _ => Or.inl rfl
  have hb := fractional_bddBelow hX
  have hrepair : (22 : ℝ) ∈ repairCosts J8 := ⟨J8_repair, J8_repair_hadamard, by
    norm_num [J8_repair_cost]⟩
  have hmixed : (64 : ℝ) / 3 ∈ stabilizedCosts J8 :=
    ⟨12, J8_factor, J8_mixed, J8_factor_hadamard, J8_mixed_hadamard, by
      norm_num [J8_mixed_distance, order]⟩
  have hf := stabilized_subset_fractional J8 hmixed
  have hl : (64 : ℝ) / 3 ≤ sInf (fractionalCosts J8) := by
    apply le_csInf ⟨_, hf⟩
    rintro c ⟨Ω, inst, Y, w, hY, rfl⟩
    have hc : (((64 / 3 : ℚ)) : ℝ) ≤ (expectedDistance J8 Y w : ℝ) := by
      exact_mod_cast (J8_lower hY)
    simpa using hc
  have hab := relaxation_bounds hX J8_repair_hadamard
  have hstable := csInf_le (hb.mono (stabilized_subset_fractional J8)) hmixed
  have hbr := (hb.mono (stabilized_subset_fractional J8)).mono (repair_subset_stabilized J8)
  refine ⟨le_antisymm (hab.1.trans hstable) hl, le_antisymm hstable (hl.trans hab.1),
    le_antisymm (csInf_le hbr hrepair) ?_⟩
  apply le_csInf ⟨_, hrepair⟩
  rintro c ⟨Y, hY, rfl⟩
  exact_mod_cast (J8_original_lower hY)

end TensorRepair
