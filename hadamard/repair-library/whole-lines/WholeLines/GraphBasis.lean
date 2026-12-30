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

private theorem support_coordinate {x : I → ℚ} {a : I} (hs : x a = 1 ∨ x a = -1)
    (hz : ∀ k, k ≠ a → x k = 0) : RowProducts.supportOf x = {a} := by
  ext k
  by_cases h : k = a
  · subst k
    rcases hs with hs | hs <;> simp [RowProducts.supportOf, hs]
  · simp [RowProducts.supportOf, h, hz k h]

private theorem support_closed {Q : Finset I} {x : I → ℚ}
    (hx : ClosedHalfSignLine H Q x) : RowProducts.supportOf x = Q := by
  ext k
  by_cases h : k ∈ Q
  · rcases hx.2.2.1 k h with hs | hs <;> norm_num [RowProducts.supportOf, h, hs]
  · simp [RowProducts.supportOf, h, hx.2.1 k h]

private theorem graphBasis_row_support (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R) (i : I) :
    (∃ Q ∈ S.blocks, i ∈ Q ∧ RowProducts.supportOf (graphBasis j S i) = Q) ∨
      RowProducts.supportOf (graphBasis j S i) = {i} := by
  by_cases h : ∃ Q ∈ S.blocks, i ∈ Q
  · obtain ⟨Q, hQ, hi⟩ := h
    exact Or.inl ⟨Q, hQ, hi, support_closed (graphBasis_row_closed hh j S hd hQ hi)⟩
  · apply Or.inr
    apply support_coordinate
    · exact Or.inl (by rw [graphBasis_row_coordinate j S h, ite_eq_left rfl])
    · intro k hk
      rw [graphBasis_row_coordinate j S h, ite_eq_right (Ne.symm hk)]

private theorem odd_pattern (f : Fin 4 → ℚ) (hf : ∀ k, f k = 1 ∨ f k = -1)
    (hp : (∏ k, f k) = -1) :
    ∃ a : Fin 4, ∃ t : ℚ, (t = 1 ∨ t = -1) ∧
      ∀ k, f k = t * (if a = k then 1 else -1) := by
  rw [Fin.prod_univ_four] at hp
  rcases hf 0 with h0 | h0 <;> rcases hf 1 with h1 | h1 <;>
    rcases hf 2 with h2 | h2 <;> rcases hf 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3] at hp
  · refine ⟨3, -1, Or.inr rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨2, -1, Or.inr rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨1, -1, Or.inr rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨0, 1, Or.inl rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨0, -1, Or.inr rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨1, 1, Or.inl rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨2, 1, Or.inl rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]
  · refine ⟨3, 1, Or.inl rfl, ?_⟩
    intro k
    fin_cases k <;> norm_num [h0, h1, h2, h3]

private theorem closedHalf_eq_signed_row (hh : ButsonTowers.IsHadamard H)
    (j : I) (S : GraphSelection H R) (hd : LostClosedDisjoint H R)
    {Q : Finset I} (hQ : Q ∈ S.blocks) {x : I → ℚ} (hx : ClosedHalfSignLine H Q x) :
    ∃ i ∈ Q, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ ∀ k, x k = s * graphBasis j S i k := by
  obtain ⟨hc, hz, hhalf, hprod⟩ := hx
  let e : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq
    (by simpa using (mem_closedSets.mp hc).1 : Fintype.card Q = 4)).symm
  let f (k : I) : ℚ := (2 * x k) * H k j
  have hf (k : Fin 4) : f (e k) = 1 ∨ f (e k) = -1 := by
    rcases hhalf (e k) (e k).property with h | h <;>
      rcases hh.2.1 (e k) j with h' | h' <;> norm_num [f, h, h']
  have hp : (∏ k : Fin 4, f (e k)) = -1 := by
    rw [Equiv.prod_comp e (fun k : Q => f k), prod_coe_sort]
    change (∏ k ∈ Q, (2 * x k) * H k j) = -1
    rw [prod_mul_distrib, hprod, quartic_eq_column_product hh hc j, neg_mul, ← prod_mul_distrib]
    rw [prod_eq_one fun k _ => RowProducts.sign_sq hh k j]
  obtain ⟨a, t, ht, hpat⟩ := odd_pattern (fun k => f (e k)) hf hp
  let i : I := e a
  let s : ℚ := t * H i j
  refine ⟨i, (e a).property, s, ?_, ?_⟩
  · rcases ht with ht | ht <;> rcases hh.2.1 i j with h | h <;> norm_num [s, ht, h]
  intro k
  by_cases hk : k ∈ Q
  · obtain ⟨b, hb⟩ := e.surjective ⟨k, hk⟩
    have hb' : (e b).val = k := congrArg Subtype.val hb
    have he : a = b ↔ i = k := by
      constructor
      · intro h
        exact congrArg Subtype.val ((congrArg e h).trans hb)
      · intro h
        exact e.injective ((Subtype.ext h).trans hb.symm)
    have hfk : (2 * x k) * H k j = t * (if i = k then 1 else -1) := by
      simpa only [f, hb', he] using hpat b
    calc
      x k = ((2 * x k) * H k j) * H k j / 2 := by
        rw [mul_assoc (2 * x k), RowProducts.sign_sq hh]
        ring
      _ = t * (if i = k then 1 else -1) * H k j / 2 := by rw [hfk]
      _ = s * (H i j * H k j * (if i = k then 1 else -1)) / 2 := by
        dsimp [s]
        linear_combination -(t * (if i = k then 1 else -1) * H k j / 2) *
          RowProducts.sign_sq hh i j
      _ = s * graphBasis j S i k := by
        rw [← graphBasis_row_double hh j S hd hQ (e a).property hk]
        ring
  · rw [hz k hk, (graphBasis_row_closed hh j S hd hQ (e a).property).2.1 k hk, mul_zero]

private def padRow (R : Finset I) (u : R → ℚ) (k : I) : ℚ :=
  if hk : k ∈ R then u ⟨k, hk⟩ else 0

omit [Fintype I] in
private theorem padRow_in (u : R → ℚ) (k : R) : padRow R u k = u k := by
  rw [padRow, dite_eq_left k.property]

omit [Fintype I] in
private theorem padRow_out (u : R → ℚ) {k : I} (hk : k ∉ R) : padRow R u k = 0 := by
  rw [padRow, dite_eq_right hk]

private def detectedSelection (H : Matrix I I ℚ) (R : Finset I) (U : Matrix R R ℚ) :
    GraphSelection H R where
  blocks := (closedSets H).filter fun Q =>
    Q ⊆ R ∧ ∃ i : R, RowProducts.supportOf (padRow R (U i)) = Q
  valid _ hQ := ⟨(mem_filter.mp hQ).1, (mem_filter.mp hQ).2.1⟩

private theorem detectedSelection_mem (U : Matrix R R ℚ) (Q : Finset I) :
    Q ∈ (detectedSelection H R U).blocks ↔ Q ∈ closedSets H ∧ Q ⊆ R ∧
      ∃ i : R, RowProducts.supportOf (padRow R (U i)) = Q := mem_filter

private theorem not_detected_of_coordinate (U : Matrix R R ℚ) (ho : Oracle.Orth U)
    {i : R} {a : I} (ha : a ∈ R) (hs : padRow R (U i) a = 1 ∨ padRow R (U i) a = -1)
    (hz : ∀ k, k ≠ a → padRow R (U i) k = 0) :
    ¬∃ Q ∈ (detectedSelection H R U).blocks, a ∈ Q := by
  rintro ⟨Q, hQ, haQ⟩
  obtain ⟨hclosed, _, l, hl⟩ := (detectedSelection_mem U Q).mp hQ
  have hil : i ≠ l := by
    intro e
    subst l
    have he := (support_coordinate hs hz).symm.trans hl
    have hc := (mem_closedSets.mp hclosed).1
    simp [← he] at hc
  let aR : R := ⟨a, ha⟩
  have hn : U l aR ≠ 0 := by
    have hm : a ∈ RowProducts.supportOf (padRow R (U l)) := hl.symm ▸ haQ
    have hpad := (mem_filter.mp hm).2
    rwa [padRow_in (U l) aR] at hpad
  have hsum : (∑ k : R, U i k * U l k) = U i aR * U l aR := by
    apply sum_eq_single aR
    · intro k _ hk
      have he : k.val ≠ a := fun e => hk (Subtype.ext e)
      rw [← padRow_in (U i) k, hz k he, zero_mul]
    · simp
  have hdot := (Oracle.orth_rows_iff U).mp ho i l
  rw [ite_eq_right hil, hsum] at hdot
  have hsign : U i aR = 1 ∨ U i aR = -1 := by
    rwa [padRow_in (U i) aR] at hs
  exact (mul_ne_zero (by rcases hsign with h | h <;> simp [h]) hn) hdot

/-- A signed permutation of the rows of the restricted representative. -/
def GraphBasisRelabel (j : I) (S : GraphSelection H R) (U : Matrix R R ℚ) : Prop :=
  ∃ (p : Equiv.Perm R) (s : R → ℚ), (∀ i, s i = 1 ∨ s i = -1) ∧
    U = Oracle.relabel p s * graphBasisRestr j S

private theorem detectedSelection_of_relabel (hh : ButsonTowers.IsHadamard H)
    {j : I} {S : GraphSelection H R} (hd : LostClosedDisjoint H R)
    {U : Matrix R R ℚ} (hu : GraphBasisRelabel j S U) : detectedSelection H R U = S := by
  obtain ⟨p, s, hs, rfl⟩ := hu
  let U := Oracle.relabel p s * graphBasisRestr j S
  have hpad (i : R) (k : I) : padRow R (U i) k = s i * graphBasis j S (p i) k := by
    by_cases hk : k ∈ R
    · let kR : R := ⟨k, hk⟩
      change padRow R (U i) kR = s i * graphBasis j S (p i) kR
      rw [padRow_in]
      exact Oracle.relabel_mul p s (graphBasisRestr j S) i kR
    · rw [padRow_out _ hk, graphBasis_apply_of_notMem j S (p i).property hk, mul_zero]
  have hsupp (i : R) :
      RowProducts.supportOf (padRow R (U i)) = RowProducts.supportOf (graphBasis j S (p i)) := by
    ext k
    simp only [RowProducts.supportOf, mem_filter, mem_univ, true_and, hpad]
    rcases hs i with h | h <;> simp [h]
  apply GraphSelection.ext
  ext Q
  change Q ∈ (detectedSelection H R U).blocks ↔ Q ∈ S.blocks
  rw [detectedSelection_mem]
  constructor
  · rintro ⟨hc, _, i, hi⟩
    rw [hsupp] at hi
    rcases graphBasis_row_support hh j S hd (p i).val with ⟨T, hT, _, hsupport⟩ | hsupport
    · exact (hsupport.symm.trans hi) ▸ hT
    · have he := hsupport.symm.trans hi
      have hcard := (mem_closedSets.mp hc).1
      simp [← he] at hcard
  · intro hQ
    have hpair := S.valid Q hQ
    have hcard := (mem_closedSets.mp hpair.1).1
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨i, hi⟩ := p.surjective ⟨a, hpair.2 ha⟩
    refine ⟨hpair.1, hpair.2, i, ?_⟩
    rw [hsupp, hi]
    exact support_closed (graphBasis_row_closed hh j S hd hQ ha)

private theorem relabel_refl (j : I) (S : GraphSelection H R) :
    GraphBasisRelabel j S (graphBasisRestr j S) := by
  refine ⟨Equiv.refl R, fun _ => 1, fun _ => Or.inl rfl, ?_⟩
  ext i k
  rw [Oracle.relabel_mul, Equiv.refl_apply, one_mul]

/-- Selected blocks are determined by the orthogonal basis up to signs and order. -/
theorem graphBasisRestr_relabel_iff (hh : ButsonTowers.IsHadamard H)
    (j : I) (S T : GraphSelection H R) (hd : LostClosedDisjoint H R) :
    GraphBasisRelabel j T (graphBasisRestr j S) ↔ S = T := by
  refine ⟨fun h => ?_, fun h => h ▸ relabel_refl j S⟩
  exact (detectedSelection_of_relabel hh hd (relabel_refl j S)).symm.trans
    (detectedSelection_of_relabel hh hd h)

private theorem basis_row_is_signed (hh : ButsonTowers.IsHadamard H)
    (j : I) (hd : LostClosedDisjoint H R) (hc : SignLineClassification H R C)
    (U : Matrix R R ℚ) (ho : Oracle.Orth U) (hb : Oracle.Signs (U * border H R C)) (i : R) :
    ∃ a : R, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧
      ∀ k : R, U i k = s * graphBasisRestr j (detectedSelection H R U) a k := by
  let x := padRow R (U i)
  have hsum (l : I) : (∑ k : I, x k * H k l) = ∑ k : R, U i k * H k l := by
    rw [← sum_lost_eq R (fun k => x k * H k l)
      (fun k hk => by rw [show x k = 0 from padRow_out _ hk, zero_mul])]
    apply sum_congr rfl
    intro k _
    rw [show x k = U i k from padRow_in (U i) k]
  have hx := (hc x (fun _ hk => padRow_out _ hk)).mp (fun l hl => by
    rw [hsum l]
    exact hb i ⟨l, hl⟩)
  rcases hx with ⟨a, ha, hs, hz⟩ | ⟨Q, hQR, hQ⟩
  · have ha' := not_detected_of_coordinate (H := H) U ho ha hs hz
    refine ⟨⟨a, ha⟩, x a, hs, ?_⟩
    intro k
    change U i k = x a * graphBasis j (detectedSelection H R U) a k
    rw [← padRow_in (U i) k, graphBasis_row_coordinate j _ ha']
    by_cases e : a = k.val
    · rw [ite_eq_left e, mul_one, e]
    · rw [ite_eq_right e, mul_zero]
      exact hz k (Ne.symm e)
  · have hm := (detectedSelection_mem U Q).mpr ⟨hQ.1, hQR, i, support_closed hQ⟩
    obtain ⟨a, ha, s, hs, he⟩ := closedHalf_eq_signed_row hh j _ hd hm hQ
    refine ⟨⟨a, hQR ha⟩, s, hs, fun k => ?_⟩
    exact (padRow_in (U i) k).symm.trans (he k)

/-- Every signed relabelling of a canonical representative is an admissible
orthogonal basis for the border. -/
theorem GraphBasisRelabel.admissible (hh : ButsonTowers.IsHadamard H)
    {j : I} {S : GraphSelection H R} (hd : LostClosedDisjoint H R)
    {U : Matrix R R ℚ} (h : GraphBasisRelabel j S U) :
    Oracle.Orth U ∧ Oracle.Signs (U * border H R C) := by
  obtain ⟨p, s, hs, rfl⟩ := h
  refine ⟨(Oracle.relabel_orth p hs).mul (graphBasisRestr_orth hh j S hd), ?_⟩
  rw [Matrix.mul_assoc]
  exact Oracle.relabel_signs p hs (graphBasisRestr_signs hh j S hd)

/-- Under sign line classification, an orthogonal sign border basis is a
signed relabelling of the reflections on a unique family of lost closed sets. -/
theorem graphBasis_classification (hh : ButsonTowers.IsHadamard H)
    (_hrc : R.card * C.card < Fintype.card I) (j : I)
    (hd : LostClosedDisjoint H R) (hc : SignLineClassification H R C)
    (U : Matrix R R ℚ) :
    (Oracle.Orth U ∧ Oracle.Signs (U * border H R C)) ↔
      ∃! S : GraphSelection H R, GraphBasisRelabel j S U := by
  constructor
  · rintro ⟨ho, hb⟩
    let S := detectedSelection H R U
    let W := graphBasisRestr j S
    choose a s hs he using basis_row_is_signed hh j hd hc U ho hb
    have ha : Function.Injective a := by
      intro i l hal
      by_contra hne
      have hdot := (Oracle.orth_rows_iff U).mp ho i l
      rw [ite_eq_right hne] at hdot
      have hw := (Oracle.orth_rows_iff W).mp (graphBasisRestr_orth hh j S hd) (a l) (a l)
      rw [ite_eq_left rfl] at hw
      have hsum : (∑ k, U i k * U l k) = s i * s l := by
        calc
          _ = ∑ k, (s i * s l) * (W (a l) k * W (a l) k) := by
            apply sum_congr rfl
            intro k _
            rw [he i k, he l k, hal]
            change (s i * W (a l) k) * (s l * W (a l) k) = _
            ring
          _ = _ := by rw [← mul_sum, hw, mul_one]
      rw [hsum] at hdot
      rcases hs i with hi | hi <;> rcases hs l with hl | hl <;> norm_num [hi, hl] at hdot
    let p := Equiv.ofBijective a ⟨ha, Finite.injective_iff_surjective.mp ha⟩
    refine ⟨S, ⟨p, s, hs, ?_⟩, ?_⟩
    · ext i k
      rw [Oracle.relabel_mul]
      exact he i k
    · intro T hT
      exact (detectedSelection_of_relabel hh hd hT).symm
  · rintro ⟨S, hS, _⟩
    exact hS.admissible hh hd

end WholeLines
