import ListRepair.Growth

/-! The cubic-only list for targets with small products of row and column loads. -/
open Finset Matrix
noncomputable section
namespace ListRepair
open Classical

variable {I : Type*} [Fintype I] [DecidableEq I]

def smallLoad (X H : Matrix I I ℚ) :=
  ∀ i j, rowLoad (difference X H) i * colLoad (difference X H) j < order I / 8

abbrev CubicRecord (I : Type*) [Fintype I] (C : ℚ) :=
  SampleRecord I (cubicLength C (Fintype.card I)) 0 0

def cubicList (C : ℚ) (k : ℕ) (X : Matrix I I ℚ) :=
  (insert X ((univ : Finset (CubicRecord I C)).image (predictedSquare X))).filter
    fun H => ButsonTowers.IsHadamard H ∧ editCount X H ≤ k ∧ smallLoad X H

theorem cubicList_iff {X : Matrix I I ℚ} (hx : ButsonTowers.IsSignMatrix X)
    {C : ℚ} (hc : 1 ≤ C) {k : ℕ} (hk : (k:ℚ) ≤ C * order I) (H : Matrix I I ℚ) :
    H ∈ cubicList C k X ↔ ButsonTowers.IsHadamard H ∧ editCount X H ≤ k ∧ smallLoad X H := by
  rw [cubicList,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨hh,hd,hl⟩ := h
  by_cases ht : editCount X H = 0
  · rw [← (editCount_eq_zero_iff X H).mp ht]
    exact mem_insert_self _ _
  have ht' := (show (editCount X H:ℚ) ≤ k by exact_mod_cast hd).trans hk
  obtain ⟨s,hs⟩ := exists_cubic_record hx hc (Nat.pos_of_ne_zero ht) ht'
    (cubicLength_pos C _) (cubicLength_bound C hc hh.1)
  let a : CubicRecord I C :=
    (⟨editCount X H,Nat.lt_succ_of_le (editCount_le X H)⟩,
      fun i => (s i).val, Fin.elim0, Fin.elim0)
  refine mem_insert_of_mem (mem_image.mpr ⟨a,mem_univ _,?_⟩)
  have he (i j : I) : difference X H i j = 0 ∨ difference X H i j = X i j := by
    unfold difference
    split <;> simp
  ext i j
  have hpred : predicted X a i j ↔ difference X H i j ≠ 0 :=
    cubicRounding hh hx (split_difference hx hh.2.1) he hs i j (hl i j)
  simp only [predictedSquare,hpred,difference]
  rcases hx i j with e|e <;> rcases hh.2.1 i j with f|f <;> norm_num [e,f]

theorem cubicList_card (C : ℚ) (k : ℕ) (X : Matrix I I ℚ) :
    (cubicList C k X).card ≤ Fintype.card (CubicRecord I C) + 1 :=
  (card_filter_le _ _).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans_eq (card_univ)) 1))

theorem cubic_record_growth (C : ℚ) :
    Quasipolynomial (fun n => Fintype.card (CubicRecord (Fin n) C) + 1) := by
  refine Quasipolynomial.add (Quasipolynomial.mono (Quasipolynomial.records C) ?_)
    (Quasipolynomial.const 1)
  intro n hn
  simp only [CubicRecord,RepairRecord,sampleRecord_card,recordCount,mul_zero,pow_zero,mul_one,
    Fintype.card_fin]
  have h : 0 < n := by omega
  exact Nat.le_mul_of_pos_right _ (by positivity)

end ListRepair
