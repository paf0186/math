import ListRepair.Walsh
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Intersections of the Walsh graph trades and a count of low rank differences. -/

open Finset Matrix Identification

namespace ListRepair

noncomputable section

variable {a b : ℕ}

abbrev WalshCell (a b : ℕ) := Labels a b × Labels a b

/-- The cells that differ from the Walsh centre in the trade indexed by M. -/
def graphTradeSupport (M : GraphMap a b) : Finset (WalshCell a b) :=
  open Classical in
  univ.filter fun c => graphTrade M c.1 c.2 ≠ walsh a b c.1 c.2

private theorem mem_graphTradeSupport (M : GraphMap a b) (c : WalshCell a b) :
    c ∈ graphTradeSupport M ↔ c.1.2 = M *ᵥ c.1.1 ∧ c.2.1 = -(c.2.2 ᵥ* M) := by
  simp [graphTradeSupport, graphTrade_diff]

private theorem card_graph_kernel {i j : ℕ} (D : GraphMap i j) :
    Nat.card D.mulVecLin.ker = 2 ^ (i - D.rank) := by
  classical
  have h := D.mulVecLin.finrank_range_add_finrank_ker
  simp only [Matrix.finrank_range_mulVecLin, Module.finrank_pi_fintype,
    Module.finrank_self, sum_const_nat, card_univ, Fintype.card_fin, mul_one] at h
  have hd : Module.finrank (ZMod 2) D.mulVecLin.ker = i - D.rank := by
    omega
  refine (Nat.card_congr
    (Module.finBasisOfFinrankEq (ZMod 2) D.mulVecLin.ker hd).equivFun.toEquiv).trans
    (Nat.card_eq_fintype_card.trans (card_bits _))

/-- The simultaneous row and column conditions are the two kernel conditions. -/
theorem graphTrade_inter_card_mul (M M' : GraphMap a b) :
    (graphTradeSupport M ∩ graphTradeSupport M').card * 4 ^ (M - M').rank =
      2 ^ (a + b) := by
  classical
  let D := M - M'
  let e : ↥(graphTradeSupport M ∩ graphTradeSupport M') ≃
      D.mulVecLin.ker × D.transpose.mulVecLin.ker := {
    toFun := fun ⟨⟨u, v⟩, hc⟩ => by
      obtain ⟨⟨hu, hv⟩, ⟨hu', hv'⟩⟩ := (mem_inter.mp hc).imp
        (mem_graphTradeSupport M _).mp (mem_graphTradeSupport M' _).mp
      refine (⟨u.1, ?_⟩, ⟨v.2, ?_⟩)
      · change D *ᵥ u.1 = 0
        rw [show D = M - M' from rfl, sub_mulVec, ← hu, ← hu', sub_self]
      · change D.transpose *ᵥ v.2 = 0
        rw [show D = M - M' from rfl, transpose_sub, sub_mulVec,
          mulVec_transpose, mulVec_transpose]
        exact sub_eq_zero.mpr (neg_injective (hv.symm.trans hv'))
    invFun := fun ⟨x, y⟩ => by
      refine ⟨((x.val, M *ᵥ x.val), (-(y.val ᵥ* M), y.val)), mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (mem_graphTradeSupport M _).mpr ⟨rfl, rfl⟩
      · apply (mem_graphTradeSupport M' _).mpr
        have hx : (M - M') *ᵥ x.val = 0 := x.property
        have hy : (M - M').transpose *ᵥ y.val = 0 := y.property
        rw [sub_mulVec] at hx
        have hy' : y.val ᵥ* M - y.val ᵥ* M' = 0 := by
          simpa only [transpose_sub, sub_mulVec, mulVec_transpose] using hy
        exact ⟨sub_eq_zero.mp hx, congrArg Neg.neg (sub_eq_zero.mp hy')⟩
    left_inv := by
      rintro ⟨⟨u, v⟩, hc⟩
      obtain ⟨hu, hv⟩ := (mem_graphTradeSupport M _).mp (mem_inter.mp hc).1
      apply Subtype.ext
      exact Prod.ext (Prod.ext rfl hu.symm) (Prod.ext hv.symm rfl)
    right_inv := by
      rintro ⟨x, y⟩
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have he := Nat.card_congr e
  rw [Nat.card_prod, card_graph_kernel, card_graph_kernel, rank_transpose,
    Nat.card_eq_fintype_card, Fintype.card_coe] at he
  change _ * 4 ^ D.rank = _
  rw [he, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  have ha := D.rank_le_width
  have hb := D.rank_le_height
  omega

theorem graphTrade_inter_card (M M' : GraphMap a b) :
    (graphTradeSupport M ∩ graphTradeSupport M').card =
      2 ^ (a + b) / 4 ^ (M - M').rank := by
  rw [← graphTrade_inter_card_mul M M', Nat.mul_div_cancel _ (by positivity)]

@[simp] theorem graphTradeSupport_card (M : GraphMap a b) :
    (graphTradeSupport M).card = 2 ^ (a + b) := by
  simpa using graphTrade_inter_card_mul M M

theorem graphMap_card (a b : ℕ) : Fintype.card (GraphMap a b) = 2 ^ (a * b) := by
  change Fintype.card (Fin b → Fin a → ZMod 2) = _
  simp [ZMod.card, pow_mul]

theorem graphMap_rank_eq_zero (D : GraphMap a b) : D.rank = 0 ↔ D = 0 := by
  constructor
  · intro h
    apply Matrix.mulVecLin_injective
    rw [mulVecLin_zero]
    apply LinearMap.ext
    intro x
    have hr : Module.finrank (ZMod 2) D.mulVecLin.range = 0 :=
      (finrank_range_mulVecLin D).trans h
    exact congrArg Subtype.val
      ((finrank_zero_iff_forall_zero.mp hr) (D.mulVecLin.rangeRestrict x))
  · rintro rfl
    exact rank_zero

private theorem graphMap_factor {T : ℕ} (D : GraphMap a b) (h : D.rank ≤ T) :
    ∃ L : GraphMap T b, ∃ R : GraphMap a T, L * R = D := by
  classical
  let f := D.mulVecLin
  let e : f.range ≃ₗ[ZMod 2] Bits D.rank :=
    (Module.finBasisOfFinrankEq (ZMod 2) f.range (finrank_range_mulVecLin D)).equivFun
  let truncate : Bits T →ₗ[ZMod 2] Bits D.rank :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE h i)
  let pad : Bits D.rank →ₗ[ZMod 2] Bits T :=
    LinearMap.pi fun i => if hi : i.val < D.rank then LinearMap.proj ⟨i.val, hi⟩ else 0
  let l := f.range.subtype.comp (e.symm.toLinearMap.comp truncate)
  let r := pad.comp (e.toLinearMap.comp f.rangeRestrict)
  refine ⟨LinearMap.toMatrix' l, LinearMap.toMatrix' r, Matrix.mulVecLin_injective ?_⟩
  rw [mulVecLin_mul, LinearMap.mulVecLin_toMatrix', LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  have hp (z : Bits D.rank) : truncate (pad z) = z := by
    ext i
    simp [truncate, pad, i.isLt]
  change (l.comp r) x = f x
  simp only [l, r, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hp,
    LinearEquiv.symm_apply_apply]
  rfl

/-- Count pairs of factors through a binary vector space of dimension T. -/
theorem graphMap_low_rank_card (a b T : ℕ) :
    (univ.filter fun D : GraphMap a b => D.rank ≤ T).card ≤ 2 ^ ((a + b) * T) := by
  classical
  let mul : GraphMap T b × GraphMap a T → GraphMap a b := fun P => P.1 * P.2
  have hs : (univ.filter fun D : GraphMap a b => D.rank ≤ T) ⊆ univ.image mul := by
    intro D hD
    obtain ⟨L, R, hr⟩ := graphMap_factor D (mem_filter.mp hD).2
    exact mem_image.mpr ⟨(L, R), mem_univ _, hr⟩
  calc
    _ ≤ (univ.image mul).card := card_le_card hs
    _ ≤ (univ : Finset (GraphMap T b × GraphMap a T)).card := card_image_le
    _ = _ := by rw [card_univ, Fintype.card_prod, graphMap_card, graphMap_card,
                     ← pow_add, add_mul, mul_comm T b, add_comm]

end

end ListRepair
