import Identification.Walsh
import ListRepair.Coverage

/-! A family of rectangular trades with a single Walsh centre.
See Hexagon 2612.04791, Theorem 11.5. -/
open Finset Matrix Identification
namespace ListRepair

variable {a b : ℕ}
abbrev GraphMap (a b : ℕ) := Matrix (Fin b) (Fin a) (ZMod 2)

def shearRows (M : GraphMap a b) : Equiv.Perm (Labels a b) where
  toFun u := (u.1, u.2 - M *ᵥ u.1)
  invFun u := (u.1, u.2 + M *ᵥ u.1)
  left_inv u := by simp
  right_inv u := by simp

def shearCols (M : GraphMap a b) : Equiv.Perm (Labels a b) where
  toFun v := (v.1 + v.2 ᵥ* M, v.2)
  invFun v := (v.1 - v.2 ᵥ* M, v.2)
  left_inv v := by simp
  right_inv v := by simp

theorem shear_preserves (M : GraphMap a b) (u v : Labels a b) :
    walsh a b (shearRows M u) (shearCols M v) = walsh a b u v := by
  change bitSign (u.1 ⬝ᵥ (v.1 + v.2 ᵥ* M) + (u.2 - M *ᵥ u.1) ⬝ᵥ v.2) = _
  rw [dotProduct_add, sub_dotProduct, dotProduct_comm u.1 (v.2 ᵥ* M),
    ← dotProduct_mulVec, dotProduct_comm v.2 (M *ᵥ u.1)]
  unfold walsh
  congr 1
  abel

def graphTrade (M : GraphMap a b) : Matrix (Labels a b) (Labels a b) ℚ :=
  fun u v => blockWalsh a b true (shearRows M u) (shearCols M v)

theorem graphTrade_hadamard (M : GraphMap a b) :
    ButsonTowers.IsHadamard (graphTrade M) := by
  obtain ⟨hp, hs, hg⟩ := blockWalsh_hadamard a b true
  refine ⟨hp, fun u v => hs _ _, ?_⟩
  ext i k
  have h := congrArg (fun A : Matrix (Labels a b) (Labels a b) ℚ =>
      A (shearRows M i) (shearRows M k)) hg
  simp only [Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Equiv.apply_eq_iff_eq] at h ⊢
  rw [← h]
  exact Equiv.sum_comp (shearCols M) (fun j =>
    blockWalsh a b true (shearRows M i) j * blockWalsh a b true (shearRows M k) j)

theorem graphTrade_diff (M : GraphMap a b) (u v : Labels a b) :
    graphTrade M u v ≠ walsh a b u v ↔
      u.2 = M *ᵥ u.1 ∧ v.1 = -(v.2 ᵥ* M) := by
  unfold graphTrade blockWalsh
  rw [shear_preserves]
  change ((if true = true ∧ u.2 - M *ᵥ u.1 = 0 ∧ v.1 + v.2 ᵥ* M = 0
    then -1 else 1) * walsh a b u v ≠ _) ↔ _
  rcases walsh_sign u v with hv | hv <;> rw [hv] <;>
    simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, true_and] <;> split <;> norm_num <;> tauto

theorem graphTrade_distance (M : GraphMap a b) :
    size (fun i j => graphTrade M i j ≠ walsh a b i j) = (2 : ℚ) ^ (a+b) := by
  classical
  simp only [size, rowCount, indicator, graphTrade_diff, Fintype.sum_prod_type]
  have aux (x : Bits a) (y : Bits b) :
      (∑ z : Bits a, ∑ t : Bits b, if y = M *ᵥ x ∧ z = -(t ᵥ* M) then (1 : ℚ) else 0) =
        if y = M *ᵥ x then (Fintype.card (Bits b) : ℚ) else 0 := by
    rw [sum_comm]
    by_cases hy : y = M *ᵥ x <;> simp [hy]
  simp only [aux]
  simp [pow_add]

theorem graphTrade_injective (a b : ℕ) :
    Function.Injective (graphTrade (a := a) (b := b)) := by
  intro M N h
  have eq (x : Bits a) : M *ᵥ x = N *ᵥ x := by
    have hx := (graphTrade_diff M (x, M *ᵥ x) 0).mpr ⟨rfl, by simp⟩
    rw [h] at hx
    exact ((graphTrade_diff N _ _).mp hx).1
  ext i j
  have he := eq (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one] at he
  exact congrFun he i

theorem walsh_list_lower (k : ℕ) :
    let a := k / 2
    let b := k - a
    Fintype.card (Labels a b) = 2^k ∧ ButsonTowers.IsHadamard (walsh a b) ∧
    ∃ L : Finset (Matrix (Labels a b) (Labels a b) ℚ),
      L.card = 2 ^ (a*b) ∧ ∀ H ∈ L, ButsonTowers.IsHadamard H ∧
        size (fun i j => H i j ≠ walsh a b i j) = (2 : ℚ)^k := by
  classical
  intro a b
  have hk : a + b = k := by dsimp [a,b]; omega
  refine ⟨by rw [card_labels, hk], walsh_hadamard _ _, univ.image graphTrade, ?_, ?_⟩
  · rw [card_image_of_injective _ (graphTrade_injective a b), card_univ]
    change Fintype.card (Fin b → Fin a → ZMod 2) = _
    simp [ZMod.card, pow_mul]
  · intro H hH
    obtain ⟨M, _, rfl⟩ := mem_image.mp hH
    exact ⟨graphTrade_hadamard M, by rw [graphTrade_distance, hk]⟩

end ListRepair
