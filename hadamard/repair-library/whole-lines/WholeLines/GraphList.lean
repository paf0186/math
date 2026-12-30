import WholeLines.GraphBasisCorner

/-! The completion classes indexed by independent selections of closed sets. -/

open Finset Matrix Filter Topology

noncomputable section
namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H Y : Matrix I I ℚ} {R C : Finset I}

/-- An independent selection of vertices from both sides of the graph. -/
@[ext] structure GraphChoice (H : Matrix I I ℚ) (R C : Finset I) where
  rows : GraphSelection H R
  columns : GraphSelection H.transpose C
  independent : ∀ Q ∈ rows.blocks, ∀ P ∈ columns.blocks, ¬ GraphEdge H Q P

private def graphTransform (j k : I) (S : GraphSelection H R)
    (T : GraphSelection H.transpose C) : Matrix I I ℚ :=
  graphBasis j S * H * (graphBasis k T)ᵀ

/-- The simultaneous reflections associated to a graph choice, using
column `j` on the row side and row `k` on the column side. -/
def graphRepresentative (j k : I) (A : GraphChoice H R C) : Matrix I I ℚ :=
  graphTransform j k A.rows A.columns

private abbrev Surviving (R : Finset I) := {i : I // i ∉ R}

private def visibleLost (R : Finset I) : Surviving R ⊕ R ≃ I :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ R))

private def visibleRectangle (Z : Matrix I I ℚ) (R C : Finset I) :
    Matrix (Surviving R) (Surviving C) ℚ := fun i j => Z i j

private def lostCorner (Z : Matrix I I ℚ) (R C : Finset I) : Matrix R C ℚ :=
  fun i j => Z i j

omit [Fintype I] in
private theorem reindexed_blocks (Z : Matrix I I ℚ) (R C : Finset I) :
    Z.submatrix (visibleLost R) (visibleLost C) =
      fromBlocks (visibleRectangle Z R C) (border Zᵀ C R)ᵀ
        (border Z R C) (lostCorner Z R C) := by
  apply Matrix.ext
  rintro (i | i) (j | j) <;> rfl

private theorem reindexed_graphBasis (j : I) (S : GraphSelection H R) :
    (graphBasis j S).submatrix (visibleLost R) (visibleLost R) =
      fromBlocks (1 : Matrix (Surviving R) (Surviving R) ℚ) 0 0 (graphBasisRestr j S) := by
  apply Matrix.ext
  rintro (a | a) (b | b)
  · change graphBasis j S a b = (1 : Matrix (Surviving R) (Surviving R) ℚ) a b
    simp only [graphBasis_row_outside j S a.property, Matrix.one_apply, Subtype.ext_iff]
  · change graphBasis j S a b = 0
    have hne : (a : I) ≠ (b : I) := fun e => a.property (e.symm ▸ b.property)
    rw [graphBasis_row_outside j S a.property, ite_eq_right hne]
  · exact graphBasis_apply_of_notMem j S a.property b.property
  · rfl

private theorem graphTransform_data (j k : I) (S : GraphSelection H R)
    (T : GraphSelection Hᵀ C) :
    let Z := graphTransform j k S T
    Agrees H Z R C ∧
      border Z R C = graphBasisRestr j S * border H R C ∧
      border Zᵀ C R = graphBasisRestr k T * border Hᵀ C R ∧
      lostCorner Z R C = graphBasisRestr j S * lostCorner H R C * (graphBasisRestr k T)ᵀ := by
  let Z := graphTransform j k S T
  have h : Z.submatrix (visibleLost R) (visibleLost C) =
      fromBlocks (visibleRectangle H R C) ((border Hᵀ C R)ᵀ * (graphBasisRestr k T)ᵀ)
        (graphBasisRestr j S * border H R C)
        (graphBasisRestr j S * lostCorner H R C * (graphBasisRestr k T)ᵀ) := by
    change (graphBasis j S * H * (graphBasis k T)ᵀ).submatrix _ _ = _
    rw [← submatrix_mul_equiv _ _ (visibleLost R) (visibleLost C) (visibleLost C),
      ← submatrix_mul_equiv _ _ (visibleLost R) (visibleLost R) (visibleLost C),
      reindexed_graphBasis, reindexed_blocks H R C,
      show (graphBasis k T)ᵀ.submatrix (visibleLost C) (visibleLost C) =
        ((graphBasis k T).submatrix (visibleLost C) (visibleLost C))ᵀ from rfl,
      reindexed_graphBasis]
    simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_one, transpose_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [reindexed_blocks, fromBlocks_inj] at h
  refine ⟨fun i hi l hl => congrFun (congrFun h.1 ⟨i, hi⟩) ⟨l, hl⟩,
    h.2.2.1, ?_, h.2.2.2⟩
  simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose h.2.1

private theorem completion_factors (hh : ButsonTowers.IsHadamard H)
    (hy : ButsonTowers.IsHadamard Y) (ha : Agrees H Y R C)
    (hrc : R.card * C.card < Fintype.card I) :
    ∃ (U : Matrix R R ℚ) (V : Matrix C C ℚ), Oracle.Orth U ∧ Oracle.Orth V ∧
      border Y R C = U * border H R C ∧ border Yᵀ C R = V * border Hᵀ C R ∧
      lostCorner Y R C = U * lostCorner H R C * Vᵀ := by
  have hH := ((Oracle.gram_iff_hadamard hh.1 (visibleLost R) (visibleLost C) H).mpr hh).1
  have hY := ((Oracle.gram_iff_hadamard hh.1 (visibleLost R) (visibleLost C) Y).mpr hy).1
  have hvis : visibleRectangle Y R C = visibleRectangle H R C :=
    Matrix.ext fun i j => ha i i.property j j.property
  rw [reindexed_blocks] at hH
  rw [reindexed_blocks, hvis] at hY
  have hB := border_independent hh hrc
  have hX := border_independent (had_transpose hh) (R := C) (C := R)
    (by rwa [Nat.mul_comm])
  obtain ⟨U, V, hu, hv, hb, hx, hd⟩ :=
    (Oracle.basis_iff hH hB (by simpa only [transpose_transpose] using hX)).mp hY
  refine ⟨U, V, hu, hv, hb, ?_, hd⟩
  simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hx

omit [Fintype I] in
private theorem sameBorder_iff_relabel {Z : Matrix I I ℚ} (p : Equiv.Perm R) (s : R → ℚ) :
    SameBorder Z Y R C p s ↔ (∀ i, s i = 1 ∨ s i = -1) ∧
      border Y R C = Oracle.relabel p s * border Z R C := by
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, Matrix.ext fun i j => ?_⟩
    rw [Oracle.relabel_mul]
    exact hb i j j.property
  · rintro ⟨hs, hb⟩
    exact ⟨hs, fun i j hj => by
      have h := congrArg (fun (M : Matrix R (Surviving C) ℚ) => M i ⟨j, hj⟩) hb
      rwa [Oracle.relabel_mul] at h⟩

omit [Fintype I] in
private theorem mul_relabel_transpose (M : Matrix R C ℚ) (q : Equiv.Perm C) (t : C → ℚ)
    (i : R) (l : C) : (M * (Oracle.relabel q t)ᵀ) i l = M i (q l) * t l := by
  have h : (Oracle.relabel q t * Mᵀ)ᵀ = M * (Oracle.relabel q t)ᵀ := by
    rw [transpose_mul, transpose_transpose]
  rw [← h, transpose_apply, Oracle.relabel_mul, transpose_apply, mul_comm]

private theorem sign_of_sign_mul {a b : ℚ} (ha : a = 1 ∨ a = -1)
    (h : a * b = 1 ∨ a * b = -1) : b = 1 ∨ b = -1 := by
  rcases ha with e | e <;> rcases h with h | h <;> rw [e] at h <;>
    first | (left; linarith) | (right; linarith)

omit [Fintype I] in
private theorem source_signs_of_equivalent {Z : Matrix I I ℚ} (he : Equivalent Z Y R C)
    (hy : Oracle.Signs Y) : Oracle.Signs Z := by
  obtain ⟨hvis, p, s, q, t, hb, hx, hd⟩ := he
  intro i l
  by_cases hi : i ∈ R
  · let a := p.symm ⟨i, hi⟩
    have ha : p a = ⟨i, hi⟩ := p.apply_symm_apply _
    by_cases hl : l ∈ C
    · let b := q.symm ⟨l, hl⟩
      have hbb : q b = ⟨l, hl⟩ := q.apply_symm_apply _
      have h := hd a b
      rw [ha, hbb] at h
      apply sign_of_sign_mul (hx.1 b) (sign_of_sign_mul (hb.1 a) ?_)
      rw [← mul_assoc, ← h]
      exact hy a b
    · have h := hb.2 a l hl
      rw [ha] at h
      apply sign_of_sign_mul (hb.1 a)
      rw [← h]
      exact hy a l
  · by_cases hl : l ∈ C
    · let b := q.symm ⟨l, hl⟩
      have hbb : q b = ⟨l, hl⟩ := q.apply_symm_apply _
      have h := hx.2 b i hi
      rw [hbb] at h
      change Y i b = t b * Z i l at h
      apply sign_of_sign_mul (hx.1 b)
      rw [← h]
      exact hy i b
    · rw [← hvis i hi l hl]
      exact hy i l

/-- Every independent selection gives a Hadamard completion of the
visible rectangle. -/
theorem graphRepresentative_completion (hh : ButsonTowers.IsHadamard H)
    (hR : LostClosedDisjoint H R) (hC : LostClosedDisjoint Hᵀ C)
    (j k : I) (A : GraphChoice H R C) :
    ButsonTowers.IsHadamard (graphRepresentative j k A) ∧
      Agrees H (graphRepresentative j k A) R C := by
  have hgram : Oracle.Gram (order I) H := ⟨hh.2.2, (had_transpose hh).2.2⟩
  have hg := hgram.rotate (graphBasis_orth hh j A.rows hR)
    (graphBasis_orth (had_transpose hh) k A.columns hC)
  have hs := (graphBasis_signs_iff_no_graphEdge hh j k A.rows A.columns hR hC).mpr A.independent
  exact ⟨⟨hh.1, hs, hg.1⟩, (graphTransform_data j k A.rows A.columns).1⟩

private theorem relabel_of_sameBorder {Z : Matrix I I ℚ} {S : GraphSelection H R}
    {j : I} {U : Matrix R R ℚ} {p : Equiv.Perm R} {s : R → ℚ}
    (hb : LinearIndependent ℚ (border H R C).row)
    (hZ : border Z R C = graphBasisRestr j S * border H R C)
    (hY : border Y R C = U * border H R C) (he : SameBorder Z Y R C p s) :
    GraphBasisRelabel j S U := by
  obtain ⟨hs, h⟩ := (sameBorder_iff_relabel p s).mp he
  refine ⟨p, s, hs, Oracle.cancel_border hb ?_⟩
  rwa [Matrix.mul_assoc, ← hZ, ← hY]

/-- Every completion of the visible rectangle is equivalent to the
representative of exactly one independent selection. -/
theorem graph_completion_classes (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I)
    (hrow : SignLineClassification H R C) (hcol : SignLineClassification Hᵀ C R)
    (hR : LostClosedDisjoint H R) (hC : LostClosedDisjoint Hᵀ C)
    (j k : I) (hy : ButsonTowers.IsHadamard Y) (ha : Agrees H Y R C) :
    ∃! A : GraphChoice H R C, Equivalent (graphRepresentative j k A) Y R C := by
  obtain ⟨U, V, hu, hv, hb, hx, hd⟩ := completion_factors hh hy ha hrc
  have hcr : C.card * R.card < Fintype.card I := by rwa [Nat.mul_comm]
  obtain ⟨S, hS, huniqueS⟩ := (graphBasis_classification hh hrc j hR hrow U).mp
    ⟨hu, by rw [← hb]; exact fun i l => hy.2.1 i l⟩
  obtain ⟨T, hT, huniqueT⟩ :=
    (graphBasis_classification (had_transpose hh) hcr k hC hcol V).mp
      ⟨hv, by rw [← hx]; exact fun i l => hy.2.1 l i⟩
  obtain ⟨p, s, hs, hp⟩ := hS
  obtain ⟨q, t, ht, hq⟩ := hT
  let Z := graphTransform j k S T
  obtain ⟨hvis, hZb, hZx, hZd⟩ := graphTransform_data j k S T
  have he : Equivalent Z Y R C := by
    refine ⟨fun i hi l hl => (ha i hi l hl).trans (hvis i hi l hl).symm,
      p, s, q, t, (sameBorder_iff_relabel p s).mpr ⟨hs, ?_⟩,
      (sameBorder_iff_relabel q t).mpr ⟨ht, ?_⟩, ?_⟩
    · rw [hb, hp, Matrix.mul_assoc, hZb]
    · rw [hx, hq, Matrix.mul_assoc, hZx]
    · have hd' : lostCorner Y R C =
          Oracle.relabel p s * lostCorner Z R C * (Oracle.relabel q t)ᵀ := by
        rw [hd, hp, hq, hZd, transpose_mul]
        simp only [Matrix.mul_assoc]
      intro i l
      have h := congrArg (fun (M : Matrix R C ℚ) => M i l) hd'
      rw [mul_relabel_transpose, Oracle.relabel_mul] at h
      change Y i l = (s i * Z (p i) (q l)) * t l at h
      rw [h, mul_right_comm]
  have hi := (graphBasis_signs_iff_no_graphEdge hh j k S T hR hC).mp
    (source_signs_of_equivalent he hy.2.1)
  refine ⟨⟨S, T, hi⟩, he, ?_⟩
  intro A hA
  obtain ⟨_, p', s', q', t', hAb, hAx, _⟩ := hA
  obtain ⟨_, hAb', hAx', _⟩ := graphTransform_data j k A.rows A.columns
  apply GraphChoice.ext
  · exact huniqueS _ (relabel_of_sameBorder (border_independent hh hrc) hAb' hb hAb)
  · exact huniqueT _ (relabel_of_sameBorder (border_independent (had_transpose hh) hcr) hAx' hx hAx)

/-- The graph description holds for every pair of reflection labels. -/
def GraphCompletionList (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∀ j k : I,
    (∀ A : GraphChoice H R C, ButsonTowers.IsHadamard (graphRepresentative j k A) ∧
      Agrees H (graphRepresentative j k A) R C) ∧
    (∀ Y : Matrix I I ℚ, ButsonTowers.IsHadamard Y → Agrees H Y R C →
      ∃! A : GraphChoice H R C, Equivalent (graphRepresentative j k A) Y R C)

theorem graph_completion_list (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I)
    (hrow : SignLineClassification H R C) (hcol : SignLineClassification Hᵀ C R)
    (hR : LostClosedDisjoint H R) (hC : LostClosedDisjoint Hᵀ C) :
    GraphCompletionList H R C := by
  intro j k
  exact ⟨graphRepresentative_completion hh hR hC j k,
    fun _ => graph_completion_classes hh hrc hrow hcol hR hC j k⟩

/-- The probability of failure under independent fixed-size deletions. -/
def graphFailureProbability (H : Matrix I I ℚ) (r c : ℕ) : ℝ :=
  both r c (fun R C => ¬ GraphCompletionList H R C)

theorem finite_graph_completion_law (hh : ButsonTowers.IsHadamard H) {r c : ℕ} {x K : ℝ}
    (hx : 12 ≤ x) (hx' : K + 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card I : ℝ) = x^4)
    (hr : (r : ℝ) ≤ K * x) (hc : (c : ℝ) ≤ K * x) :
    graphFailureProbability H r c ≤ 2 * spanConstant K / Real.sqrt x := by
  obtain ⟨_, _, _, hrc⟩ := critical_sizes hx hx' hK hn hr hc
  have h := both_union (r := r) (c := c) (fun R C => ¬ GraphCompletionList H R C)
    (fun R C => ¬ (SignLineClassification H R C ∧ LostClosedDisjoint H R))
    (fun R C => ¬ (SignLineClassification Hᵀ C R ∧ LostClosedDisjoint Hᵀ C)) (by
      intro R C hR hC hbad
      by_contra! hgood
      apply hbad
      exact graph_completion_list hh (by rwa [hR, hC])
        hgood.1.1 hgood.2.1 hgood.1.2 hgood.2.2)
  rw [both_transpose r c (fun C R => ¬ (SignLineClassification Hᵀ C R ∧
    LostClosedDisjoint Hᵀ C))] at h
  rw [mul_div_assoc, two_mul]
  exact h.trans (add_le_add (sign_line_classification_rate hh hx hx' hK hn hr hc)
    (sign_line_classification_rate (had_transpose hh) hx hx' hK hn hc hr))

theorem graph_completion_law {J : ℕ → Type*} [∀ m, Fintype (J m)] [∀ m, DecidableEq (J m)]
    (G : ∀ m, Matrix (J m) (J m) ℚ) (r c : ℕ → ℕ)
    (hh : ∀ m, ButsonTowers.IsHadamard (G m)) {x : ℕ → ℝ} {K : ℝ}
    (hx : Tendsto x atTop atTop) (hK : 0 ≤ K)
    (hn : ∀ᶠ m in atTop, (Fintype.card (J m) : ℝ) = (x m)^4)
    (hr : ∀ᶠ m in atTop, (r m : ℝ) ≤ K * x m)
    (hc : ∀ᶠ m in atTop, (c m : ℝ) ≤ K * x m) :
    Tendsto (fun m => graphFailureProbability (G m) (r m) (c m)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => 2 * spanConstant K / Real.sqrt (x m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hx)
  refine squeeze_zero' (Eventually.of_forall fun _ => both_nonneg _ _ _) ?_ h
  filter_upwards [hx.eventually (eventually_ge_atTop 12),
    hx.eventually (eventually_ge_atTop (K + 1)), hn, hr, hc] with m ha hb hd he hf
  exact finite_graph_completion_law (hh m) ha hb hK hd he hf

end WholeLines
