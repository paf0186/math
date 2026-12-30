import Young.Lines
import Young.Quaternion
import Young.Paley

/-! Section 3 of the paper: the symmetric conference matrix in commuting
block form, and the two families of quaternion Hadamard matrices. -/
open Matrix
namespace Young

/-- The hypotheses of `Quaternion.familySigns` and `Quaternion.familyGram`. -/
structure ConferenceBlocks {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (A B : Matrix ι ι ℝ) : Prop where
  symmA : Aᵀ = A
  symmB : Bᵀ = B
  comm : A*B = B*A
  energy : A*A+B*B = p • 1
  diag : ∀ i, A i i = 0
  off : ∀ i j, i ≠ j → A i j ∈ unitary ℝ
  full : ∀ i j, B i j ∈ unitary ℝ

namespace Lines
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem charUnit {a : F} (ha : a ≠ 0) :
    (quadraticChar F a : ℝ) * quadraticChar F a = 1 := by
  rw [← pow_two]
  exact_mod_cast quadraticChar_sq_one ha

theorem blocks (h : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) {w : ℕ}
    (card : Fintype.card F + 1 = 2*w) :
    ∃ A B : Matrix (Fin w) (Fin w) ℝ, ConferenceBlocks (Fintype.card F) A B := by
  obtain ⟨d,hn⟩ := FiniteField.exists_nonsquare h
  have hd : d ≠ 0 := by rintro rfl; exact hn (IsSquare.zero)
  have hc : quadraticChar F d = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hn
  obtain ⟨e,he⟩ := split (ι := Option F) (by simpa using card) (tau d) (tau_inv hd) (tau_free hn)
  let x (i : Fin w) := rep (e (.inl i))
  let y : Fin w ⊕ Fin w → F × F := Sum.elim x (fun i => turn d (x i))
  let s : Fin w ⊕ Fin w → F := Sum.elim (fun _ => 1) (fun i => scale d (e (.inl i)))
  have hs (a) : s a ≠ 0 := by
    rcases a with i|i
    · exact one_ne_zero
    · exact (turn_rep hd _).1
  have hy (a) : y a = s a • rep (e a) := by
    rcases a with i|i
    · exact (one_smul F _).symm
    · simpa [y,s,x,he] using (turn_rep hd (e (.inl i))).2
  let σ (a) : ℝ := quadraticChar F (s a)
  have hσ (a) : σ a * σ a = 1 := charUnit (hs a)
  have entry (a b) : character (y a) (y b) = σ a * σ b * (paley h).mat (e a) (e b) := by
    rw [hy a, hy b, char_scale, char_rep h hm]
  have unit (a b) (ne : a ≠ b) : character (y a) (y b) ∈ unitary ℝ := by
    have mem (a) : σ a ∈ unitary ℝ := by constructor <;> simpa using hσ a
    rw [entry]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (mem a) (mem b))
      ((paley h).sign _ _ (e.injective.ne ne))
  have gram (a b) : ∑ k, character (y a) (y k) * character (y b) (y k) =
      if a = b then (Fintype.card F : ℝ) else 0 := by
    have step (k) : character (y a) (y k) * character (y b) (y k) =
        σ a * σ b * ((paley h).mat (e a) (e k) * (paley h).mat (e b) (e k)) := by
      rw [entry, entry]
      linear_combination (σ a * σ b * (paley h).mat (e a) (e k) *
        (paley h).mat (e b) (e k)) * hσ k
    simp_rw [step]
    rw [← Finset.mul_sum, e.sum_comp (fun k => (paley h).mat (e a) k * (paley h).mat (e b) k),
      (paley h).gram]
    by_cases hab : a = b
    · subst b; simp [hσ]
    · simp [hab]
  let A : Matrix (Fin w) (Fin w) ℝ := Matrix.of fun i j => character (x i) (x j)
  let B : Matrix (Fin w) (Fin w) ℝ := Matrix.of fun i j => character (x i) (turn d (x j))
  have sa (i j) : A i j = A j i := char_symm hm _ _
  have sb (i j) : B i j = B j i := char_cross d _ _
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; exact sa j i
  · ext i j; exact sb j i
  · ext i j
    have g := gram (.inl i) (.inr j)
    simp only [Fintype.sum_sum_type, y, Sum.elim_inl, Sum.elim_inr, char_turn hm hc,
      reduceCtorEq, if_false, mul_neg, Finset.sum_neg_distrib] at g
    simp only [Matrix.mul_apply]
    rw [← sub_eq_zero, sub_eq_add_neg, ← g]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => congrArg (A i k * ·) (char_symm hm _ _)
    · exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ => congrArg (B i k * ·) (sa k j))
  · ext i j
    have g := gram (.inl i) (.inl j)
    simp only [Fintype.sum_sum_type, y, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq] at g
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [← g]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => congrArg (A i k * ·) (sa k j)
    · exact Finset.sum_congr rfl fun k _ => congrArg (B i k * ·) (sb k j)
  · intro i
    simp [A, character, det, mul_comm]
  · intro i j ne
    exact unit (.inl i) (.inl j) (Sum.inl_injective.ne ne)
  · intro i j
    exact unit (.inl i) (.inr j) Sum.inl_ne_inr

end Lines

/-- For odd `w` with `2*w-1` prime, the symmetric conference matrix of order
`2*w` has the block form required by both quaternion families. -/
theorem conferenceBlocks {w : ℕ} (hw : Odd w) (hp : (2*w-1).Prime) :
    ∃ A B : Matrix (Fin w) (Fin w) ℝ, ConferenceBlocks ((2*w-1 : ℕ) : ℝ) A B := by
  let : Fact (2*w-1).Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := hw
  have h : ringChar (ZMod (2*w-1)) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hm : quadraticChar (ZMod (2*w-1)) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card]
    omega
  simpa only [ZMod.card] using Lines.blocks h hm (w := w) (by rw [ZMod.card]; omega)

/-- The case `w = 1`, with `A = 0` and `B = 1`. -/
theorem conferenceBlocks_one :
    ConferenceBlocks 1 (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
  · intro i j ne; exact (ne (Subsingleton.elim i j)).elim
  · intro i j; rw [Subsingleton.elim i j, one_apply_eq]; exact one_mem _

namespace Quaternion

/-- The parameters of the quaternion lemma, including `w = 1`. -/
def Admissible (w : ℕ) : Prop := w = 1 ∨ Odd w ∧ (2*w-1).Prime

theorem admissibleBlocks {w : ℕ} (h : Admissible w) :
    ∃ A B : Matrix (Fin w) (Fin w) ℝ, ConferenceBlocks ((2*w-1 : ℕ) : ℝ) A B := by
  rcases h with rfl|⟨hw,hp⟩
  · exact ⟨0, 1, by simpa using conferenceBlocks_one⟩
  · exact conferenceBlocks hw hp

theorem familyHadamard (side : Bool) {w : ℕ} (hw : 0 < w) {A B : Matrix (Fin w) (Fin w) ℝ}
    (h : ConferenceBlocks ((2*w-1 : ℕ) : ℝ) A B) :
    (∀ i j a b, family side A B i j a b ∈ unitary ℝ) ∧
      flatten (family side A B) * (flatten (family side A B))ᵀ = (4*w : ℝ) • 1 := by
  refine ⟨familySigns side h.diag h.off h.full, ?_⟩
  have g := familyGram side h.symmA h.symmB h.comm h.energy
  rw [show (4*w : ℝ) = 2*(((2*w-1 : ℕ) : ℝ)+1) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring]
  exact g

/-- The quaternion lemma of section 3. `X w` and `Y w` are Hadamard matrices of
order `4*w` in blocks of side four, and every block of any `X w` commutes with
every block of any `Y v`. -/
theorem families : ∃ X Y : ∀ w : ℕ, Fin w → Fin w → Matrix Four Four ℝ,
    (∀ w, Admissible w →
      (∀ i j a b, X w i j a b ∈ unitary ℝ) ∧
        flatten (X w) * (flatten (X w))ᵀ = (4*w : ℝ) • 1) ∧
    (∀ w, Admissible w →
      (∀ i j a b, Y w i j a b ∈ unitary ℝ) ∧
        flatten (Y w) * (flatten (Y w))ᵀ = (4*w : ℝ) • 1) ∧
    ∀ w v i j a b, X w i j * Y v a b = Y v a b * X w i j := by
  have ex (w : ℕ) : ∃ A B : Matrix (Fin w) (Fin w) ℝ,
      Admissible w → ConferenceBlocks ((2*w-1 : ℕ) : ℝ) A B := by
    by_cases h : Admissible w
    · obtain ⟨A,B,hb⟩ := admissibleBlocks h
      exact ⟨A,B,fun _ => hb⟩
    · exact ⟨0,0,fun hw => (h hw).elim⟩
  choose A B hb using ex
  have pos {w : ℕ} (h : Admissible w) : 0 < w := by
    rcases h with rfl|⟨hw,_⟩
    · exact one_pos
    · exact hw.pos
  exact ⟨fun w => family true (A w) (B w), fun w => family false (A w) (B w),
    fun w h => familyHadamard true (pos h) (hb w h),
    fun w h => familyHadamard false (pos h) (hb w h),
    fun w v => familyCommute (A w) (B w) (A v) (B v)⟩

end Quaternion
end Young
