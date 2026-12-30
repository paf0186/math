import WholeLines.Closed
import RowProducts.Examples

/-! A closed quadruple gives an inequivalent completion.
The switch is Orrick, arXiv:math/0507515v4, Section 3.2, Proposition 3.2. -/
open Finset Matrix
namespace WholeLines
variable {I : Type*} [Fintype I] [DecidableEq I] {H Y : Matrix I I ℚ} {R C : Finset I}

def Agrees (H Y : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∀ i ∉ R, ∀ j ∉ C, Y i j = H i j

def SameBorder (H Y : Matrix I I ℚ) (R C : Finset I)
    (p : Equiv.Perm R) (s : R → ℚ) : Prop :=
  (∀ i, s i = 1 ∨ s i = -1) ∧ ∀ i : R, ∀ j ∉ C, Y i j = s i * H (p i) j

def Equivalent (H Y : Matrix I I ℚ) (R C : Finset I) : Prop :=
  Agrees H Y R C ∧
  ∃ (p : Equiv.Perm R) (s : R → ℚ) (q : Equiv.Perm C) (t : C → ℚ),
    SameBorder H Y R C p s ∧ SameBorder H.transpose Y.transpose C R q t ∧
    ∀ (i : R) (j : C), Y i j = s i * t j * H (p i) (q j)

def Ambiguous (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∃ Y, ButsonTowers.IsHadamard Y ∧ Agrees H Y R C ∧ ¬Equivalent H Y R C

theorem had_transpose (hh : ButsonTowers.IsHadamard H) :
    ButsonTowers.IsHadamard H.transpose :=
  ⟨hh.1, fun i j => hh.2.1 j i, by rw [transpose_transpose]; exact RowProducts.col_gram hh⟩

theorem equivalent_transpose (he : Equivalent H Y R C) :
    Equivalent H.transpose Y.transpose C R := by
  obtain ⟨ha,p,s,q,t,hr,hc,hd⟩ := he
  refine ⟨fun j hj i hi => ha i hi j hj, q,t,p,s,hc,by simpa,?_⟩
  intro j i
  simp only [transpose_apply, hd, mul_comm (t j) (s i)]

theorem ambiguous_of_transpose (h : Ambiguous H.transpose C R) : Ambiguous H R C := by
  obtain ⟨Y,hh,ha,he⟩ := h
  exact ⟨Y.transpose,had_transpose hh,fun i hi j hj => ha j hj i hi,
    fun eq => he (by simpa using equivalent_transpose eq)⟩

def singleRound (H : Matrix I I ℚ) (Q : Finset I) (hQ : Q ∈ closedSets H) (j : I) :
    RowProducts.Round H where
  block i := if i ∈ Q then Q else ∅
  field _ := j
  size i := by by_cases hi : i ∈ Q <;> simp [hi,(mem_closedSets.mp hQ).1]
  self i := by by_cases hi : i ∈ Q <;> simp [hi]
  agree i k hk := by
    by_cases hi : i ∈ Q
    · simp [hi] at hk
      simp [hi,hk]
    · simp [hi] at hk
  closed i k := by
    by_cases hi : i ∈ Q
    · simpa [hi] using (mem_closedSets.mp hQ).2 j k
    · simp [hi]

theorem switch_dot_bound (hh : ButsonTowers.IsHadamard H)
    (Q : Finset I) (hQ : Q ∈ closedSets H) (j i : I) (hi : i ∈ Q) (k : I) :
    |∑ l, ((singleRound H Q hQ j).mixing * H) i l * H k l| ≤ order I / 2 := by
  let M := (singleRound H Q hQ j).mixing
  have hm : |M i k| ≤ 1/2 := by
    by_cases e : i = k
    · subst k
      simp [M, RowProducts.Round.mixing,singleRound,hi,entry_square hh]
      norm_num
    · by_cases hk : k ∈ Q
      · rcases hh.2.1 i j with ei|ei <;> rcases hh.2.1 k j with ek|ek <;>
          norm_num [M,RowProducts.Round.mixing,singleRound,hi,e,hk,ei,ek]
      · norm_num [M,RowProducts.Round.mixing,singleRound,hi,e,hk]
  have hn : 0 < order I := by exact_mod_cast hh.1
  have he : (∑ l, (M * H) i l * H k l) / order I = M i k :=
    normalized_row_combo_dot hh (M i) k
  rw [← he,abs_div,abs_of_pos hn,div_le_iff₀ hn] at hm
  rw [one_div,inv_mul_eq_div] at hm
  exact hm

theorem mismatch_bound (hh : ButsonTowers.IsHadamard H) (hy : ButsonTowers.IsHadamard Y)
    (i k : I) (s : ℚ) (hs : s = 1 ∨ s = -1)
    (hd : |∑ l, Y i l * H k l| ≤ order I / 2) :
    Fintype.card I ≤ 4 * (univ.filter (fun l => Y i l ≠ s * H k l)).card := by
  have ht (l : I) : 1 - s * (Y i l * H k l) =
      if Y i l ≠ s * H k l then (2:ℚ) else 0 := by
    rcases hs with h|h <;> rcases hh.2.1 k l with g|g <;>
      rcases hy.2.1 i l with f|f <;> norm_num [h,g,f]
  have hl := sum_congr (s₁ := univ) rfl (fun l _ => ht l)
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_const,sum_const,card_univ,
    nsmul_eq_mul,nsmul_eq_mul,mul_one] at hl
  rw [abs_le] at hd
  unfold order at hd
  have hu : (Fintype.card I : ℚ) ≤
      4 * (univ.filter (fun l => Y i l ≠ s * H k l)).card := by
    rcases hs with h|h <;> subst s <;> linarith
  exact_mod_cast hu

theorem closed_rows_ambiguous (hh : ButsonTowers.IsHadamard H)
    (hc : 4 * C.card < Fintype.card I) {Q : Finset I} (hQ : Q ∈ closedSets H)
    (hsub : Q ⊆ R) : Ambiguous H R C := by
  have hsize := (mem_closedSets.mp hQ).1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < Q.card by omega)
  let M := singleRound H Q hQ i
  let Y := M.mixing * H
  have hy : ButsonTowers.IsHadamard Y := M.hadamard hh
  refine ⟨Y, hy, ?_, ?_⟩
  · intro k hk j _
    have hk' : k ∉ Q := fun h => hk (hsub h)
    unfold Y
    rw [M.mul_apply]
    simp [M,singleRound,hk']
  · rintro ⟨_,p,s,q,t,hb,_,_⟩
    let u : R := ⟨i,hsub hi⟩
    have hdist := mismatch_bound hh hy i (p u) (s u) (hb.1 u)
      (switch_dot_bound hh Q hQ i i hi (p u))
    have hle : univ.filter (fun l => Y i l ≠ s u * H (p u) l) ⊆ C := by
      intro l hl
      by_contra h
      exact (mem_filter.mp hl).2 (hb.2 u l h)
    exact (not_le.mpr hc) (hdist.trans (Nat.mul_le_mul_left _ (card_le_card hle)))

theorem closed_ambiguous (hh : ButsonTowers.IsHadamard H)
    (hr : 4 * R.card < Fintype.card I) (hc : 4 * C.card < Fintype.card I)
    (h : ¬ (Draw.free (closedSets H) R ∧ Draw.free (closedSets H.transpose) C)) :
    Ambiguous H R C := by
  unfold Draw.free at h
  by_cases he : ∀ Q ∈ closedSets H, ¬Q ⊆ R
  · have h' : ¬∀ Q ∈ closedSets H.transpose, ¬Q ⊆ C := fun h' => h ⟨he,h'⟩
    push Not at h'
    obtain ⟨Q,hQ,hsub⟩ := h'
    exact ambiguous_of_transpose (closed_rows_ambiguous (had_transpose hh) hr hQ hsub)
  · push Not at he
    obtain ⟨Q,hQ,hsub⟩ := he
    exact closed_rows_ambiguous hh hc hQ hsub

end WholeLines
