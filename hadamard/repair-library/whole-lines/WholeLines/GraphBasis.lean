import WholeLines.SignLines
import WholeLines.Search

/-! Canonical representatives of the orthogonal bases on a lost border. -/

open Finset Matrix

noncomputable section
namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Matrix I I ℚ} {R C : Finset I}

/-- A family of closed row sets contained in the lost rows. -/
@[ext] structure GraphSelection (H : Matrix I I ℚ) (R : Finset I) where
  blocks : Finset (Finset I)
  valid : ∀ Q ∈ blocks, Q ∈ closedSets H ∧ Q ⊆ R

namespace GraphSelection

private def block (S : GraphSelection H R) (i : I) : Finset I :=
  if h : ∃ Q ∈ S.blocks, i ∈ Q then h.choose else ∅

private theorem block_choice (S : GraphSelection H R) {i : I}
    (h : ∃ Q ∈ S.blocks, i ∈ Q) :
    S.block i ∈ S.blocks ∧ i ∈ S.block i := by
  rw [block, dite_eq_left h]
  exact h.choose_spec

private theorem block_eq_of_mem (S : GraphSelection H R) (hd : LostClosedDisjoint H R)
    {Q : Finset I} {i : I} (hQ : Q ∈ S.blocks) (hi : i ∈ Q) : S.block i = Q := by
  obtain ⟨hT, hiT⟩ := S.block_choice ⟨Q, hQ, hi⟩
  by_contra hne
  obtain ⟨hcQ, hsQ⟩ := S.valid Q hQ
  obtain ⟨hcT, hsT⟩ := S.valid (S.block i) hT
  exact Finset.disjoint_left.mp (hd _ hcT hsT Q hcQ hsQ hne) hiT hi

private theorem block_eq_empty (S : GraphSelection H R) {i : I}
    (hi : ¬∃ Q ∈ S.blocks, i ∈ Q) : S.block i = ∅ := by
  rw [block, dite_eq_right hi]

private def round (S : GraphSelection H R) (j : I) (hd : LostClosedDisjoint H R) :
    RowProducts.Round H where
  block := S.block
  field _ := j
  size i := by
    by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
    · exact Or.inr (mem_closedSets.mp (S.valid _ (S.block_choice h).1).1).1
    · exact Or.inl (S.block_eq_empty h)
  self i hi := by
    by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
    · exact (S.block_choice h).2
    · exact (hi (S.block_eq_empty h)).elim
  agree i k hk := by
    have h : ∃ Q ∈ S.blocks, i ∈ Q := by
      by_contra h
      simp [S.block_eq_empty h] at hk
    exact ⟨S.block_eq_of_mem hd (S.block_choice h).1 hk, rfl⟩
  closed i k := by
    by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
    · exact (mem_closedSets.mp (S.valid _ (S.block_choice h).1).1).2 j k
    · simp [S.block_eq_empty h]

end GraphSelection

/-- The representative reflecting each selected block in the field column
`j` by the closed quadruple switch of Orrick, arXiv:math/0507515v4,
Section 3.2, Proposition 3.2. -/
def graphBasis (j : I) (S : GraphSelection H R) : Matrix I I ℚ :=
  fun i k => (if i = k then 1 else 0) -
    if k ∈ S.block i then H i j * H k j / 2 else 0

/-- The canonical representative restricted to the lost axes. -/
def graphBasisRestr (j : I) (S : GraphSelection H R) : Matrix R R ℚ :=
  (graphBasis j S).submatrix Subtype.val Subtype.val

theorem graphBasis_row_reflection (j : I) (S : GraphSelection H R)
    (hd : LostClosedDisjoint H R) {Q : Finset I} (hQ : Q ∈ S.blocks)
    {i : I} (hi : i ∈ Q) (k : I) :
    graphBasis j S i k = (if i = k then 1 else 0) -
      if k ∈ Q then H i j * H k j / 2 else 0 := by
  rw [graphBasis, S.block_eq_of_mem hd hQ hi]

theorem graphBasis_row_coordinate (j : I) (S : GraphSelection H R)
    {i : I} (hi : ¬∃ Q ∈ S.blocks, i ∈ Q) (k : I) :
    graphBasis j S i k = if i = k then 1 else 0 := by
  simp [graphBasis, S.block_eq_empty hi]

theorem graphBasis_row_outside (j : I) (S : GraphSelection H R)
    {i : I} (hi : i ∉ R) (k : I) :
    graphBasis j S i k = if i = k then 1 else 0 :=
  graphBasis_row_coordinate j S (fun ⟨Q, hQ, hiQ⟩ => hi ((S.valid Q hQ).2 hiQ)) k

theorem graphBasis_apply_of_notMem (j : I) (S : GraphSelection H R)
    {i : I} (hi : i ∈ R) {k : I} (hk : k ∉ R) : graphBasis j S i k = 0 := by
  have hne : i ≠ k := fun e => hk (e ▸ hi)
  have hblock : k ∉ S.block i := by
    by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
    · exact fun hk' => hk ((S.valid _ (S.block_choice h).1).2 hk')
    · simp [S.block_eq_empty h]
  simp [graphBasis, hne, hblock]

private theorem graphBasis_row_double (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R)
    {Q : Finset I} (hQ : Q ∈ S.blocks) {i k : I} (hi : i ∈ Q) (hk : k ∈ Q) :
    2 * graphBasis j S i k = H i j * H k j * if i = k then 1 else -1 := by
  rw [graphBasis_row_reflection j S hd hQ hi, ite_eq_left hk]
  by_cases h : i = k
  · subst k
    norm_num [RowProducts.sign_sq hh]
  · simp only [ite_eq_right h]
    ring

theorem graphBasis_row_closed (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R)
    {Q : Finset I} (hQ : Q ∈ S.blocks) {i : I} (hi : i ∈ Q) :
    ClosedHalfSignLine H Q (graphBasis j S i) := by
  have hclosed := (S.valid Q hQ).1
  have hcard := (mem_closedSets.mp hclosed).1
  refine ⟨hclosed, ?_, ?_, ?_⟩
  · intro k hk
    have hne : i ≠ k := fun e => hk (e ▸ hi)
    simp [graphBasis_row_reflection j S hd hQ hi, hne, hk]
  · intro k hk
    by_cases e : i = k
    · subst k
      have he := graphBasis_row_double hh j S hd hQ hi hk
      rw [ite_eq_left rfl, mul_one, RowProducts.sign_sq hh] at he
      left
      linarith
    · have he := graphBasis_row_double hh j S hd hQ hi hk
      rcases hh.2.1 i j with ei | ei <;> rcases hh.2.1 k j with ek | ek <;>
        norm_num [ei, ek, e] at he <;> first | (left; linarith) | (right; linarith)
  · have hp : (∏ k ∈ Q, if i = k then (1 : ℚ) else -1) = -1 := by
      rw [← mul_prod_erase Q (fun k => if i = k then (1 : ℚ) else -1) hi, ite_eq_left rfl,
        one_mul]
      have he := card_erase_of_mem hi
      rw [hcard] at he
      rw [prod_congr rfl (fun k hk => ite_eq_right (Ne.symm (mem_erase.mp hk).1)), prod_const, he]
      norm_num
    rw [quartic_eq_column_product hh hclosed j,
      prod_congr rfl (fun k hk => graphBasis_row_double hh j S hd hQ hi hk),
      prod_mul_distrib, prod_mul_distrib, prod_const, hcard, hp]
    rcases hh.2.1 i j with e | e <;> norm_num [e]

theorem graphBasis_orth (hh : ButsonTowers.IsHadamard H) (j : I)
    (S : GraphSelection H R) (hd : LostClosedDisjoint H R) : Oracle.Orth (graphBasis j S) :=
  mul_eq_one_comm.mp ((S.round j hd).orthogonal hh)

theorem graphBasis_signs (hh : ButsonTowers.IsHadamard H) (j : I)
    (S : GraphSelection H R) (hd : LostClosedDisjoint H R) :
    Oracle.Signs (graphBasis j S * H) :=
  (S.round j hd).applied_sign hh

private theorem sum_lost_eq (R : Finset I) (f : I → ℚ)
    (hf : ∀ k ∉ R, f k = 0) : (∑ k : R, f k) = ∑ k : I, f k := by
  have hzero : (∑ k : {k // k ∉ R}, f k) = 0 :=
    sum_eq_zero (fun k _ => hf k k.property)
  simpa [hzero] using split_axes R f

theorem graphBasisRestr_orth (hh : ButsonTowers.IsHadamard H) (j : I)
    (S : GraphSelection H R) (hd : LostClosedDisjoint H R) :
    Oracle.Orth (graphBasisRestr j S) := by
  apply (Oracle.orth_rows_iff _).mpr
  intro a b
  change (∑ k : R, graphBasis j S a k * graphBasis j S b k) = _
  rw [sum_lost_eq R (fun k => graphBasis j S a k * graphBasis j S b k)
    (fun k hk => by rw [graphBasis_apply_of_notMem j S a.property hk, zero_mul])]
  simpa only [Subtype.ext_iff] using
    (Oracle.orth_rows_iff _).mp (graphBasis_orth hh j S hd) a.val b.val

theorem graphBasisRestr_mul_border (j : I) (S : GraphSelection H R) :
    graphBasisRestr j S * border H R C = border (graphBasis j S * H) R C := by
  ext a b
  change (∑ k : R, graphBasis j S a k * H k b) = ∑ k : I, graphBasis j S a k * H k b
  exact sum_lost_eq R (fun k => graphBasis j S a k * H k b)
    (fun k hk => by rw [graphBasis_apply_of_notMem j S a.property hk, zero_mul])

theorem graphBasisRestr_signs (hh : ButsonTowers.IsHadamard H) (j : I)
    (S : GraphSelection H R) (hd : LostClosedDisjoint H R) :
    Oracle.Signs (graphBasisRestr j S * border H R C) := by
  rw [graphBasisRestr_mul_border]
  exact fun i k => graphBasis_signs hh j S hd i k

end WholeLines
