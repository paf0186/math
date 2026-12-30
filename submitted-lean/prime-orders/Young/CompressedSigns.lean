import Young.Compressed
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
import Mathlib.Data.Real.Star

/-! Signs and supports for the product rule with block size two, and its
iteration over a list of conference factors. -/

open Matrix
open scoped Kronecker

namespace Young
variable {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- Zero diagonal and signs elsewhere. -/
structure ConferenceSigns (D : Matrix n n ℝ) : Prop where
  diag : ∀ i, D i i = 0
  off : ∀ i j, i ≠ j → D i j ∈ unitary ℝ

/-- Each row has a single nonzero entry, which is a sign. -/
def SignedRows (A : Matrix k k ℝ) : Prop :=
  ∀ i, ∃ j, ∃ s ∈ unitary ℝ, ∀ x, A i x = if x = j then s else 0

/-- `A` is a signed permutation matrix. -/
def SignedPerm (A : Matrix k k ℝ) : Prop :=
  ∃ (e : Equiv.Perm k) (s : k → ℝ), (∀ i, s i ∈ unitary ℝ) ∧
    ∀ i j, A i j = if j = e i then s i else 0

/-- A matrix of type `(m, s)` with `s = card k`: zero diagonal blocks, signs in all
other blocks, and Gram matrix `s (m - 1) I`. -/
structure BlockConference (U : Matrix (m × k) (m × k) ℝ) : Prop where
  diag : ∀ i x y, U (i, x) (i, y) = 0
  off : ∀ i j x y, i ≠ j → U (i, x) (j, y) ∈ unitary ℝ
  gram : U * Uᵀ = (Fintype.card k * (Fintype.card m - 1) : ℝ) • 1

/-- The full invariant for block size two: the Gram and commutation identities, `H`
full of signs, and `U` zero on diagonal blocks with signs elsewhere. -/
structure SignedState (H U : Matrix (m × Fin 2) (m × Fin 2) ℝ) : Prop where
  state : CompressedState (compressedJ m) H U (2 * Fintype.card m) (2 * (Fintype.card m - 1))
  full : ∀ i j, H i j ∈ unitary ℝ
  diag : ∀ i x y, U (i, x) (i, y) = 0
  off : ∀ i j x y, i ≠ j → U (i, x) (j, y) ∈ unitary ℝ

private theorem one_unit : (1 : ℝ) ∈ unitary ℝ := one_mem _

private theorem neg_one_unit : (-1 : ℝ) ∈ unitary ℝ := by
  constructor <;> simp

private theorem unit_sq {x : ℝ} (h : x ∈ unitary ℝ) : x * x = 1 := by
  simpa using h.1

omit [Fintype k] in
theorem SignedPerm.rows {A : Matrix k k ℝ} (h : SignedPerm A) : SignedRows A := by
  obtain ⟨e, s, hs, he⟩ := h
  exact fun i => ⟨e i, s i, hs i, he i⟩

/-- For an orthogonal matrix the row condition already gives a signed permutation. -/
theorem SignedRows.perm {A : Matrix k k ℝ} (h : SignedRows A) (ho : A * Aᵀ = 1) :
    SignedPerm A := by
  choose f s hs hf using h
  have inj : Function.Injective f := by
    intro i j hij
    by_contra ne
    have h0 := congrFun (congrFun ho i) j
    simp only [Matrix.mul_apply, transpose_apply, hf, hij, one_apply_ne ne, mul_ite, ite_mul,
      zero_mul, mul_zero] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · have := unit_sq (hs i)
      simp [h1] at this
    · have := unit_sq (hs j)
      simp [h1] at this
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), s, hs, hf⟩

omit [Fintype k] in
theorem SignedRows.one : SignedRows (1 : Matrix k k ℝ) :=
  fun i => ⟨i, 1, one_unit, fun x => by simp [Matrix.one_apply, eq_comm]⟩

omit [Fintype n] [Fintype k] in
theorem SignedRows.kronecker {A : Matrix n n ℝ} {B : Matrix k k ℝ} (hA : SignedRows A)
    (hB : SignedRows B) : SignedRows (A ⊗ₖ B) := by
  rintro ⟨a, i⟩
  obtain ⟨b, s, hs, h⟩ := hA a
  obtain ⟨j, t, ht, h'⟩ := hB i
  refine ⟨(b, j), s * t, mul_mem hs ht, ?_⟩
  rintro ⟨c, x⟩
  rw [kroneckerMap_apply, h, h']
  by_cases hc : c = b <;> by_cases hx : x = j <;> simp [hc, hx]

/-- Left multiplication by a matrix with signed rows keeps every entry a sign. -/
theorem SignedRows.mul_full {A : Matrix k k ℝ} (hA : SignedRows A) {M : Matrix k k ℝ}
    (hM : ∀ i j, M i j ∈ unitary ℝ) (i j : k) : (A * M) i j ∈ unitary ℝ := by
  obtain ⟨r, s, hs, h⟩ := hA i
  have : (A * M) i j = s * M r j := by simp [Matrix.mul_apply, h]
  rw [this]
  exact mul_mem hs (hM r j)

omit [Fintype m] in
/-- `B` only permutes and signs rows within a block. -/
theorem compressedB_rows (ε : ℝ) (i : m) (x : Fin 2) :
    ∃ y, ∃ s ∈ unitary ℝ, ∀ p, compressedB (compressedJ m) ε (i, x) p =
      if p = (i, y) then s else 0 := by
  unfold compressedB
  split_ifs
  · exact ⟨x, 1, one_unit, fun p => by simp [Matrix.one_apply, eq_comm]⟩
  · fin_cases x
    · refine ⟨1, 1, one_unit, ?_⟩
      rintro ⟨j, y⟩
      by_cases h : i = j
      · subst h; fin_cases y <;> simp [compressedJ]
      · simp [compressedJ, Matrix.one_apply, h, Ne.symm h]
    · refine ⟨0, -1, neg_one_unit, ?_⟩
      rintro ⟨j, y⟩
      by_cases h : i = j
      · subst h; fin_cases y <;> simp [compressedJ]
      · simp [compressedJ, Matrix.one_apply, h, Ne.symm h]

omit [Fintype m] in
theorem compressedB_signedRows (ε : ℝ) : SignedRows (compressedB (compressedJ m) ε) := by
  rintro ⟨i, x⟩
  obtain ⟨y, h⟩ := compressedB_rows ε i x
  exact ⟨(i, y), h⟩

theorem compressedB_mul (ε : ℝ) (i : m) (x : Fin 2) :
    ∃ y, ∃ s ∈ unitary ℝ, ∀ (M : Matrix (m × Fin 2) (m × Fin 2) ℝ) p,
      (compressedB (compressedJ m) ε * M) (i, x) p = s * M (i, y) p := by
  obtain ⟨y, s, hs, h⟩ := compressedB_rows ε i x
  exact ⟨y, s, hs, fun M p => by simp only [Matrix.mul_apply, h, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]⟩

omit [Fintype n] [Fintype k] [DecidableEq k] in
theorem conference_add_same {D : Matrix n n ℝ} (hD : ConferenceSigns D) (H X : Matrix k k ℝ)
    (a : n) (p r : k) : (D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ X) (a, p) (a, r) = X p r := by
  simp [hD.diag]

omit [Fintype n] [Fintype k] [DecidableEq k] in
theorem conference_add_ne (D : Matrix n n ℝ) (H X : Matrix k k ℝ) {a b : n} (h : a ≠ b)
    (p r : k) : (D ⊗ₖ H + (1 : Matrix n n ℝ) ⊗ₖ X) (a, p) (b, r) = D a b * H p r := by
  simp [one_apply_ne h]

/-- If `H` is full of signs, so is `H'`. -/
theorem compressedH_full {D R : Matrix n n ℝ} {B H : Matrix k k ℝ} (hD : ConferenceSigns D)
    (hR : SignedRows R) (hB : SignedRows B) (hH : ∀ i j, H i j ∈ unitary ℝ) (i j : n × k) :
    compressedH D R B H i j ∈ unitary ℝ := by
  refine (hR.kronecker hB).mul_full ?_ i j
  rintro ⟨a, p⟩ ⟨b, r⟩
  by_cases h : a = b
  · subst h
    rw [conference_add_same hD]
    exact hB.mul_full hH p r
  · rw [conference_add_ne _ _ _ h]
    exact mul_mem (hD.off a b h) (hH p r)

omit [Fintype n] in
theorem compressedU_diag {D : Matrix n n ℝ} {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ} (ε : ℝ)
    (hD : ConferenceSigns D) (hU : ∀ i x y, U (i, x) (i, y) = 0) (a : n) (i : m)
    (x y : Fin 2) : compressedU D (compressedB (compressedJ m) ε) H U (a, i, x) (a, i, y) = 0 := by
  obtain ⟨z, s, -, h⟩ := compressedB_mul ε i x
  rw [compressedU, conference_add_same hD, h, hU, mul_zero]

omit [Fintype n] in
theorem compressedU_off {D : Matrix n n ℝ} {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ} (ε : ℝ)
    (hD : ConferenceSigns D) (hH : ∀ i j, H i j ∈ unitary ℝ)
    (hU : ∀ i j x y, i ≠ j → U (i, x) (j, y) ∈ unitary ℝ) (a b : n) (i j : m) (x y : Fin 2)
    (ne : (a, i) ≠ (b, j)) :
    compressedU D (compressedB (compressedJ m) ε) H U (a, i, x) (b, j, y) ∈ unitary ℝ := by
  by_cases hab : a = b
  · subst hab
    obtain ⟨z, s, hs, h⟩ := compressedB_mul ε i x
    rw [compressedU, conference_add_same hD, h]
    exact mul_mem hs (hU i j z y fun hij => ne (by rw [hij]))
  · rw [compressedU, conference_add_ne _ _ _ hab]
    exact mul_mem (hD.off a b hab) (hH _ _)

/-- The product rule preserves the full invariant, signs and supports included. -/
theorem SignedState.product {D R : Matrix n n ℝ} {q ε : ℝ}
    {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ} (hs : SignedState H U)
    (hp : CompressedPair D R q ε) (hq : q + 1 = Fintype.card n) (hD : ConferenceSigns D)
    (hR : SignedPerm R) :
    SignedState
      ((compressedH D R (compressedB (compressedJ m) ε) H).submatrix
        (Equiv.prodAssoc n m (Fin 2)) (Equiv.prodAssoc n m (Fin 2)))
      ((compressedU D (compressedB (compressedJ m) ε) H U).submatrix
        (Equiv.prodAssoc n m (Fin 2)) (Equiv.prodAssoc n m (Fin 2))) where
  state := compressed_product_two_reindex hp hq hs.state
  full _ _ := compressedH_full hD hR.rows (compressedB_signedRows ε) hs.full _ _
  diag := fun ⟨a, i⟩ x y => compressedU_diag ε hD hs.diag a i x y
  off := fun ⟨a, i⟩ ⟨b, j⟩ x y ne => compressedU_off ε hD hs.full hs.off a b i j x y ne

/-- The invariant is unchanged by relabelling the blocks. -/
theorem SignedState.reindex {m' : Type*} [Fintype m'] [DecidableEq m'] (e : m' ≃ m)
    {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ} (hs : SignedState H U) :
    SignedState (H.submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _)))
      (U.submatrix (e.prodCongr (Equiv.refl _)) (e.prodCongr (Equiv.refl _))) where
  state := by
    have hJ : (compressedJ m).submatrix (e.prodCongr (Equiv.refl _))
        (e.prodCongr (Equiv.refl _)) = compressedJ m' := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp [compressedJ, Matrix.one_apply]
    have h := hs.state.reindex (e.prodCongr (Equiv.refl (Fin 2)))
    rwa [hJ, ← Fintype.card_congr e] at h
  full _ _ := hs.full _ _
  diag i x y := hs.diag (e i) x y
  off i j x y ne := hs.off (e i) (e j) x y (e.injective.ne ne)

theorem SignedState.blockConference {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ}
    (hs : SignedState H U) : BlockConference U :=
  ⟨hs.diag, hs.off, by simpa using hs.state.gramU⟩

theorem SignedState.isHadamard {H U : Matrix (m × Fin 2) (m × Fin 2) ℝ}
    (hs : SignedState H U) : H.IsHadamard := by
  cases isEmpty_or_nonempty m
  · exact ⟨hs.full, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine IsHadamard.of_mul_conjTranspose hs.full ?_
    (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  rw [conjTranspose_eq_transpose_of_trivial, hs.state.gramH]
  simp [mul_comm]

/-- The Walsh matrix of order two, indexed by one block. -/
def walshTwo : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  (1 : Matrix (Fin 1) (Fin 1) ℝ) ⊗ₖ !![1, 1; 1, -1]

/-- The initial state: `m = 1`, `U = 0`, and `H` the Walsh matrix of order two. -/
theorem SignedState.initial : SignedState walshTwo 0 where
  state := by
    refine ⟨?_, by simp, by simp, by simp⟩
    ext ⟨i, x⟩ ⟨j, y⟩
    fin_cases i; fin_cases j; fin_cases x <;> fin_cases y <;>
      simp [walshTwo, Matrix.mul_apply, Fintype.sum_prod_type] <;> norm_num
  full := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    fin_cases i; fin_cases j; fin_cases x <;> fin_cases y <;>
      simp [walshTwo, neg_one_unit]
  diag _ _ _ := rfl
  off i j _ _ ne := (ne (Subsingleton.elim i j)).elim

/-- The conclusion of the signed permutation lemma for one `q`. -/
def ConferenceFactor (q : ℕ) : Prop :=
  ∃ (D R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) (ε : ℝ),
    CompressedPair D R q ε ∧ ConferenceSigns D ∧ SignedPerm R

/-- A factor may be given on any index type of the right size. -/
theorem ConferenceFactor.of_card {q : ℕ} {D R : Matrix n n ℝ} {ε : ℝ}
    (hn : Fintype.card n = q + 1) (hp : CompressedPair D R q ε) (hD : ConferenceSigns D)
    (hR : SignedPerm R) : ConferenceFactor q := by
  let e : Fin (q + 1) ≃ n := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨π, s, hs, h⟩ := hR
  refine ⟨D.submatrix e e, R.submatrix e e, ε, ⟨hp.sign, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨fun i => hD.diag _, fun i j ne => hD.off _ _ (e.injective.ne ne)⟩,
    (e.trans π).trans e.symm, fun i => s (e i), fun i => hs _, fun i j => ?_⟩
  · rw [transpose_submatrix, submatrix_mul_equiv, hp.gram, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  · rw [transpose_submatrix, hp.transpose]; rfl
  · rw [submatrix_mul_equiv, submatrix_mul_equiv, hp.anti]; rfl
  · rw [submatrix_mul_equiv, hp.square, submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      submatrix_one_equiv]
  · rw [transpose_submatrix, submatrix_mul_equiv, hp.orthogonal, submatrix_one_equiv]
  · simp [h, Equiv.eq_symm_apply]

/-- The factor `q = 1`, with `D = [[0, 1], [-1, 0]]` and `R = diag(1, -1)`. -/
theorem ConferenceFactor.one : ConferenceFactor 1 := by
  refine ⟨!![0, 1; -1, 0], !![1, 0; 0, -1], -1, ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    Equiv.refl _, ![1, -1], ?_, ?_⟩
  any_goals ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  · intro i; fin_cases i <;> simp
  · intro i j ne; fin_cases i <;> fin_cases j <;> simp [neg_one_unit] at ne ⊢
  · intro i; fin_cases i <;> simp [neg_one_unit]
  · intro i j; fin_cases i <;> fin_cases j <;> simp

/-- One step of the iteration, on `Fin` indices. -/
theorem SignedState.step {q a : ℕ} (hq : ConferenceFactor q)
    (h : ∃ H U : Matrix (Fin a × Fin 2) (Fin a × Fin 2) ℝ, SignedState H U) :
    ∃ H U : Matrix (Fin ((q + 1) * a) × Fin 2) (Fin ((q + 1) * a) × Fin 2) ℝ,
      SignedState H U := by
  obtain ⟨D, R, ε, hp, hD, hR⟩ := hq
  obtain ⟨H, U, hs⟩ := h
  exact ⟨_, _, (hs.product hp (by simp) hD hR).reindex finProdFinEquiv.symm⟩

/-- Iterating the product rule over a list of factors `q + 1`, repeats allowed. -/
theorem exists_signedState (L : List ℕ) (hL : ∀ q ∈ L, ConferenceFactor q) :
    ∃ H U : Matrix (Fin (L.map (· + 1)).prod × Fin 2) (Fin (L.map (· + 1)).prod × Fin 2) ℝ,
      SignedState H U := by
  induction L with
  | nil => exact ⟨walshTwo, 0, SignedState.initial⟩
  | cons q L ih =>
    rw [List.map_cons, List.prod_cons]
    exact SignedState.step (hL q List.mem_cons_self)
      (ih fun r hr => hL r (List.mem_cons_of_mem q hr))

/-- A matrix of type `(m, 2)` exists whenever `m` is a product of factors `q + 1`
having signed conference pairs. -/
theorem exists_blockConference {a : ℕ} (L : List ℕ) (hL : ∀ q ∈ L, ConferenceFactor q)
    (ha : (L.map (· + 1)).prod = a) :
    ∃ U : Matrix (Fin a × Fin 2) (Fin a × Fin 2) ℝ, BlockConference U := by
  subst ha
  obtain ⟨_, U, hs⟩ := exists_signedState L hL
  exact ⟨U, hs.blockConference⟩

/-- The factor `q = 1` alone gives type `(2 ^ j, 2)` with no hypotheses. -/
theorem exists_blockConference_two_pow (j : ℕ) :
    ∃ U : Matrix (Fin (2 ^ j) × Fin 2) (Fin (2 ^ j) × Fin 2) ℝ, BlockConference U :=
  exists_blockConference (List.replicate j 1)
    (fun _ hq => List.eq_of_mem_replicate hq ▸ ConferenceFactor.one) (by simp)

end Young
