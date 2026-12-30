import WholeLines.DoubleMass
import WholeLines.Coupling
import WholeLines.Spectral

/-! Spectral isolation of the sampled pairs outside the exceptional four-sets. -/

open Finset Matrix

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {H : Matrix I I ℚ}

/-- The sampled centered Gram extended by zero to all pair indices. -/
noncomputable def sampledError (H : Matrix I I ℚ) (R : Finset I) :
    Matrix (PairIndex I) (PairIndex I) ℝ := fun A B =>
  if A ∈ sampledPairs R ∧ B ∈ sampledPairs R then (centeredGram H A B : ℝ) else 0

theorem sampled_error_symm (H : Matrix I I ℚ) (R : Finset I) :
    (sampledError H R).transpose = sampledError H R := by
  ext A B
  simp [sampledError, centered_gram_symm H A B, and_comm]

theorem sampled_error_sq_apply (H : Matrix I I ℚ) (R : Finset I) (A B : PairIndex I) :
    (sampledError H R * sampledError H R) A B =
      if A ∈ sampledPairs R ∧ B ∈ sampledPairs R then
        ((∑ X ∈ sampledPairs R, centeredGram H A X * centeredGram H X B : ℚ) : ℝ)
      else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [sampledError]
  by_cases hA : A ∈ sampledPairs R <;> by_cases hB : B ∈ sampledPairs R
  · simp only [hA, hB, true_and, and_true, ite_true, Rat.cast_sum, Rat.cast_mul]
    rw [← sum_ite_mem_eq (sampledPairs R)]
    apply sum_congr rfl
    intro X _
    by_cases hX : X ∈ sampledPairs R <;> simp [hX]
  · simp [hB]
  · simp [hA]
  · simp [hA]

theorem sampled_offdiag_frobenius (H : Matrix I I ℚ) (R : Finset I) :
    frobeniusSq (offDiagonal (sampledError H R * sampledError H R)) =
      (sampledOffdiagSq H R : ℝ) := by
  classical
  simp only [frobeniusSq, offDiagonal, sampled_error_sq_apply, sampledOffdiagSq, Rat.cast_sum]
  rw [← sum_ite_mem_eq (sampledPairs R)]
  apply sum_congr rfl
  intro A _
  by_cases hA : A ∈ sampledPairs R
  · simp only [hA, ite_true, true_and]
    rw [← sum_ite_mem_eq (sampledPairs R)]
    apply sum_congr rfl
    intro B _
    by_cases hB : B ∈ sampledPairs R <;> by_cases he : A = B <;> simp [he,hB]
  · simp [hA]

noncomputable def exceptionalPairs (H : Matrix I I ℚ) (R : Finset I) : Finset (PairIndex I) :=
  (sampledExceptional H R).biUnion sampledPairs

noncomputable def isolatedPairs (H : Matrix I I ℚ) (R : Finset I) : Finset (PairIndex I) :=
  sampledPairs R \ exceptionalPairs H R

theorem exceptional_pairs_subset (H : Matrix I I ℚ) (R : Finset I) :
    exceptionalPairs H R ⊆ sampledPairs R := by
  intro A hA
  obtain ⟨Q,hQ,hAQ⟩ := mem_biUnion.mp hA
  exact (mem_sampled_pairs R A).mpr
    (((mem_sampled_pairs Q A).mp hAQ).trans ((mem_sampled_exceptional H R Q).mp hQ).2)

theorem exceptional_pairs_card_le (H : Matrix I I ℚ) (R : Finset I) :
    (exceptionalPairs H R).card ≤ 6 * (sampledExceptional H R).card := by
  classical
  unfold exceptionalPairs
  refine card_biUnion_le.trans ?_
  have he (Q : Finset I) (hQ : Q ∈ sampledExceptional H R) :
      (sampledPairs Q).card = 6 := by
    rw [sampled_pairs_card, ((mem_exceptional H Q).mp ((mem_sampled_exceptional H R Q).mp hQ).1).1]
    decide
  rw [sum_congr rfl he]
  simp [mul_comm]

theorem sampled_coupling_block_le (H : Matrix I I ℚ) (R : Finset I) :
    frobeniusSq (couplingBlock (sampledError H R) (isolatedPairs H R)) ≤
      (sampledCouplingSq H R : ℝ) := by
  classical
  let U := exceptionalPairs H R
  let V := isolatedPairs H R
  let W := centeredGram H
  let C (B : PairIndex I) : ℚ := ∑ A ∈ V, W B A ^ 2
  have hmask (A B : PairIndex I) :
      couplingBlock (sampledError H R) V A B =
        if A ∈ V ∧ B ∈ U then (W A B : ℝ) else 0 := by
    by_cases hA : A ∈ V
    · have hAS : A ∈ sampledPairs R := (mem_sdiff.mp hA).1
      by_cases hB : B ∈ U
      · have hBS : B ∈ sampledPairs R := exceptional_pairs_subset H R hB
        have hBV : B ∉ V := fun he => (mem_sdiff.mp he).2 hB
        simp [couplingBlock, sampledError, hA, hB, hAS, hBS, hBV, W]
      · by_cases hBS : B ∈ sampledPairs R
        · have hBV : B ∈ V := mem_sdiff.mpr ⟨hBS,hB⟩
          simp [couplingBlock, hA, hB, hBV]
        · simp [couplingBlock, sampledError, hA, hB, hBS]
    · simp [couplingBlock, hA]
  have he : frobeniusSq (couplingBlock (sampledError H R) V) =
      ((∑ B ∈ U, C B : ℚ) : ℝ) := by
    unfold frobeniusSq
    simp_rw [hmask, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [sum_comm]
    simp only [C, Rat.cast_sum, Rat.cast_pow]
    rw [← sum_ite_mem_eq U]
    apply sum_congr rfl
    intro B _
    by_cases hB : B ∈ U
    · simp only [hB, and_true, ite_true, sum_ite_mem_eq]
      apply sum_congr rfl
      intro A _
      exact congrArg (fun q : ℚ => (q : ℝ)^2) (centered_gram_symm H A B)
    · simp [hB]
  rw [he]
  have hm : (∑ B ∈ U, C B) ≤ ∑ Q ∈ sampledExceptional H R, ∑ B ∈ sampledPairs Q, C B := by
    rw [← sum_ite_mem_eq U]
    have he' : (∑ Q ∈ sampledExceptional H R, ∑ B ∈ sampledPairs Q, C B) =
        ∑ B : PairIndex I, ∑ Q ∈ sampledExceptional H R,
          if B ∈ sampledPairs Q then C B else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro Q _
      rw [sum_ite_mem_eq]
    rw [he']
    apply sum_le_sum
    intro B _
    by_cases hB : B ∈ U
    · obtain ⟨Q,hQ,hBQ⟩ := mem_biUnion.mp hB
      have hs := single_le_sum (f := fun Q => if B ∈ sampledPairs Q then C B else 0)
        (fun Q _ => by split_ifs; exact sum_nonneg (fun _ _ => sq_nonneg _); rfl) hQ
      simpa [hB, hBQ] using hs
    · simp only [hB, ite_false]
      exact sum_nonneg fun Q _ => by
        split_ifs
        · exact sum_nonneg (fun _ _ => sq_nonneg _)
        · rfl
  have hms : (∑ Q ∈ sampledExceptional H R, ∑ B ∈ sampledPairs Q, C B) ≤ sampledCouplingSq H R := by
    unfold sampledCouplingSq
    apply sum_le_sum
    intro Q hQ
    apply sum_le_sum
    intro B _
    have hsub : V ⊆ (sampledPairs R).filter (fun A => ¬ pairLabels A ⊆ Q) := by
      intro A hv
      refine mem_filter.mpr ⟨(mem_sdiff.mp hv).1, fun hAQ => (mem_sdiff.mp hv).2 ?_⟩
      exact mem_biUnion.mpr ⟨Q,hQ,(mem_sampled_pairs Q A).mpr hAQ⟩
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  exact_mod_cast hm.trans hms

theorem isolated_row_entry_le_half (h : ButsonTowers.IsHadamard H) (R : Finset I)
    {A B : PairIndex I} (hA : A ∈ isolatedPairs H R) (hB : B ∈ sampledPairs R) :
    |centeredGram H A B| ≤ (1 / 2 : ℚ) := by
  by_contra! hlarge
  have hw : centeredGram H A B ≠ 0 := by
    intro he
    norm_num [he] at hlarge
  have hd := centered_gram_disjoint_of_ne_zero h hw
  have hne : A ≠ B := fun e => by subst B; exact hw (centered_gram_diag h _)
  let Q := pairLabels A ∪ pairLabels B
  have hQ : Q ∈ sampledExceptional H R := by
    apply (mem_sampled_exceptional H R Q).mpr
    refine ⟨(mem_exceptional H Q).mpr ⟨?_, ?_⟩, ?_⟩
    · simp [Q, card_union_of_disjoint hd]
    · rw [show quartic H Q = pairGram H A B from quartic_union_pairs hd]
      simpa [centeredGram, hne] using hlarge
    · exact union_subset ((mem_sampled_pairs R A).mp (mem_sdiff.mp hA).1) ((mem_sampled_pairs R B).mp hB)
  exact (mem_sdiff.mp hA).2 (mem_biUnion.mpr
    ⟨Q, hQ, (mem_sampled_pairs Q A).mpr (subset_union_left : pairLabels A ⊆ Q)⟩)

theorem mem_isolated_pairs_iff_small (h : ButsonTowers.IsHadamard H)
    (R : Finset I) (A : PairIndex I) :
    A ∈ isolatedPairs H R ↔
      A ∈ sampledPairs R ∧ ∀ B ∈ sampledPairs R, |centeredGram H A B| ≤ (1 / 2 : ℚ) := by
  classical
  constructor
  · intro hA
    exact ⟨(mem_sdiff.mp hA).1, fun B hB => isolated_row_entry_le_half h R hA hB⟩
  · rintro ⟨hA, hsmall⟩
    refine mem_sdiff.mpr ⟨hA, ?_⟩
    intro hlarge
    obtain ⟨Q,hQ,hAQ⟩ := mem_biUnion.mp hlarge
    have hQR := ((mem_sampled_exceptional H R Q).mp hQ).2
    obtain ⟨hQc,hQe⟩ := (mem_exceptional H Q).mp ((mem_sampled_exceptional H R Q).mp hQ).1
    have hsub := (mem_sampled_pairs Q A).mp hAQ
    have hc : (Q \ pairLabels A).card = 2 := by
      rw [card_sdiff_of_subset hsub, hQc, pair_labels_card]
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hc
    let B := orderedPair i j hij
    have hB : pairLabels B = Q \ pairLabels A := (ordered_pair_labels i j hij).trans he.symm
    have hBS : B ∈ sampledPairs R := by
      apply (mem_sampled_pairs R B).mpr
      rw [hB]
      exact sdiff_subset.trans hQR
    have hd : Disjoint (pairLabels A) (pairLabels B) := by
      rw [hB]
      exact disjoint_sdiff_self_right
    have hne : A ≠ B := by
      intro he'
      rw [← he'] at hd
      have hh := (disjoint_iff_inter_eq_empty.mp hd)
      have hn := congrArg Finset.card hh
      simp at hn
    have hQeq : pairLabels A ∪ pairLabels B = Q := by
      rw [hB, union_comm, sdiff_union_of_subset hsub]
    have hcorr : quartic H Q = centeredGram H A B := by
      rw [← hQeq, quartic_union_pairs hd]
      simp [centeredGram, hne]
    have hc' := hsmall B hBS
    rw [hcorr] at hQe
    exact (not_lt_of_ge hc') hQe

theorem isolated_row_max_le (h : ButsonTowers.IsHadamard H) (R : Finset I)
    {A : PairIndex I} (hA : A ∈ isolatedPairs H R) :
    sampledRowMax H R A ≤ (1 / 4 : ℚ) := by
  unfold sampledRowMax
  apply max'_le
  intro q hq
  rcases mem_insert.mp hq with rfl | hq
  · norm_num
  · obtain ⟨B,hB,rfl⟩ := mem_image.mp hq
    rw [← sq_abs]
    have hh := isolated_row_entry_le_half h R hA hB
    nlinarith [mul_nonneg (abs_nonneg (centeredGram H A B)) (sub_nonneg.mpr hh)]

theorem isolated_square_diagonal_le (h : ButsonTowers.IsHadamard H) (R : Finset I)
    {d : ℚ} (hd : 0 ≤ d) (hD : sampledDoubleMass H R ≤ d^2)
    {A : PairIndex I} (hA : A ∈ isolatedPairs H R) :
    (sampledError H R * sampledError H R) A A ≤ 1 / 4 + (d : ℝ) := by
  have ha := (mem_sdiff.mp hA).1
  rw [sampled_error_sq_apply, ite_eq_left ⟨ha,ha⟩]
  simp_rw [← centered_gram_symm H A, ← pow_two]
  have hre := (sampled_remainder_sq_le H R ha).trans hD
  have hmass := (abs_le.mp (abs_le_of_sq_le_sq hre hd)).2
  have hmax := isolated_row_max_le h R hA
  have hl : (∑ B ∈ sampledPairs R, centeredGram H A B ^ 2) ≤ 1 / 4 + d := by linarith
  have hreal : ((∑ B ∈ sampledPairs R, centeredGram H A B ^ 2 : ℚ) : ℝ) ≤
      ((1 / 4 + d : ℚ) : ℝ) := by exact_mod_cast hl
  push_cast at hreal ⊢
  exact hreal

/-- A deterministic lower bound for the real Gram on the pairs outside the exceptional sets. -/
theorem sampled_spectral_isolation (h : ButsonTowers.IsHadamard H) (R : Finset I)
    {d f : ℚ} (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hD : sampledDoubleMass H R ≤ d^2) (hF : sampledOffdiagSq H R ≤ f^2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 1 / 4 + (d : ℝ) + (f : ℝ) ≤ t^2)
    (x : PairIndex I → ℝ) (hx : ∀ A ∉ isolatedPairs H R, x A = 0) :
    (1 - t) * lengthSq x ≤ x ⬝ᵥ ((1 + sampledError H R) *ᵥ x) := by
  refine gram_quadratic_lower_bound (sampledError H R) (sampled_error_symm H R)
    (isolatedPairs H R) (by exact_mod_cast hf) ht (fun A hA =>
      isolated_square_diagonal_le h R hd hD hA) ?_ ht' x hx
  rw [sampled_offdiag_frobenius]
  exact_mod_cast hF

theorem sampled_isolated_eigenvalue_lower_bound (h : ButsonTowers.IsHadamard H) (R : Finset I)
    {d f : ℚ} (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hD : sampledDoubleMass H R ≤ d^2) (hF : sampledOffdiagSq H R ≤ f^2)
    {t : ℝ} (ht : 0 ≤ t) (ht' : 1 / 4 + (d : ℝ) + (f : ℝ) ≤ t^2)
    (x : PairIndex I → ℝ) (hx : ∀ A ∉ isolatedPairs H R, x A = 0) (hx0 : x ≠ 0)
    (lam : ℝ) (hlam : ∀ A ∈ isolatedPairs H R, ((1 + sampledError H R) *ᵥ x) A = lam * x A) :
    1 - t ≤ lam := by
  refine gram_eigenvalue_lower_bound (sampledError H R) (sampled_error_symm H R)
    (isolatedPairs H R) (by exact_mod_cast hf) ht (fun A hA =>
      isolated_square_diagonal_le h R hd hD hA) ?_ ht' x hx hx0 lam hlam
  rw [sampled_offdiag_frobenius]
  exact_mod_cast hF

theorem sampled_kernel_residual (h : ButsonTowers.IsHadamard H) (R : Finset I)
    (E : Matrix (Unit ⊕ PairIndex I) (Unit ⊕ PairIndex I) ℝ)
    {d f k : ℚ} (hd : 0 ≤ d) (hf : 0 ≤ f) (hk : 0 ≤ k)
    (hD : sampledDoubleMass H R ≤ d^2) (hF : sampledOffdiagSq H R ≤ f^2)
    (hK : sampledCouplingSq H R ≤ k^2) (hdf : (1 / 4 : ℚ) + d + f ≤ (3 / 4)^2)
    {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 2)
    (hE : ∀ z, length (E *ᵥ z) ≤ e * length z)
    (g : ℝ) (b : PairIndex I → ℝ)
    (hker : let z : Unit ⊕ PairIndex I → ℝ := Sum.elim (fun _ => g) b
      E *ᵥ z = Sum.elim (fun _ => g) ((1 + sampledError H R) *ᵥ b)) :
    |g| + length (cutVector (isolatedPairs H R) b) ≤ (4 * (k : ℝ) + 10 * e) * length b := by
  refine block_kernel_residual (sampledError H R) (isolatedPairs H R) E he he'
    (by exact_mod_cast hk) hE ((sampled_coupling_block_le H R).trans (by exact_mod_cast hK))
    ?_ g b hker
  intro y hy
  have hq := sampled_spectral_isolation h R hd hf hD hF (t := 3 / 4) (by norm_num)
    (by
      have hh : ((1 / 4 + d + f : ℚ) : ℝ) ≤ (((3 / 4)^2 : ℚ) : ℝ) := by exact_mod_cast hdf
      push_cast at hh
      exact hh) y hy
  convert hq using 1; ring

/-- A small outside component forces every largest nonzero pair into
the union of the exceptional groups. -/
theorem sampled_max_pair_mem_exceptional (H : Matrix I I ℚ) (R : Finset I)
    (b : PairIndex I → ℝ) (hb : ∀ B ∉ sampledPairs R, b B = 0)
    {A : PairIndex I} (hA : b A ≠ 0) (hmax : ∀ B, |b B| ≤ |b A|)
    {e : ℝ} (he : e^2 ≤ 1 / 2)
    (htail : length (cutVector (isolatedPairs H R) b) ≤ e * length b)
    (hsmall : 2 * ((exceptionalPairs H R).card : ℝ) * e^2 < 1) :
    A ∈ exceptionalPairs H R := by
  classical
  let U := exceptionalPairs H R
  let V := isolatedPairs H R
  let x := cutVector V b
  let y := cutVector U b
  let k : ℝ := U.card
  have hpart : lengthSq b = lengthSq y + lengthSq x := by
    unfold lengthSq
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro B _
    by_cases hU : B ∈ U
    · have hV : B ∉ V := fun hV => (mem_sdiff.mp hV).2 hU
      simp [x, y, cutVector, hU, hV]
    · by_cases hS : B ∈ sampledPairs R
      · have hV : B ∈ V := mem_sdiff.mpr ⟨hS,hU⟩
        simp [x, y, cutVector, hU, hV]
      · have hV : B ∉ V := fun hV => hS (mem_sdiff.mp hV).1
        simp [x, y, cutVector, hU, hV, hb B hS]
  have hbulk : lengthSq y ≤ k * (b A)^2 := by
    simp only [y, lengthSq, cutVector, ite_pow, zero_pow (by decide : 2 ≠ 0), sum_ite_mem_eq]
    calc
      _ ≤ ∑ _B ∈ U, (b A)^2 := by
        apply sum_le_sum
        intro B _
        rw [← sq_abs (b B), ← sq_abs (b A)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmax B) _
      _ = _ := by simp [k]
  have htailSq : lengthSq x ≤ e^2 * lengthSq b := by
    have hpow := pow_le_pow_left₀ (length_nonneg x) htail 2
    simpa only [x, length_sq, mul_pow] using hpow
  have htotal : lengthSq b ≤ 2 * k * (b A)^2 := by
    have hnonneg := length_sq_nonneg b
    nlinarith only [hpart, hbulk, htailSq, mul_nonneg (sub_nonneg.mpr he) hnonneg]
  by_contra hn
  have hAS : A ∈ sampledPairs R := by by_contra he; exact hA (hb A he)
  have hAV : A ∈ V := mem_sdiff.mpr ⟨hAS,hn⟩
  have hbit : (b A)^2 ≤ lengthSq x := by
    have hh : (x A)^2 ≤ lengthSq x :=
      single_le_sum (fun B _ => sq_nonneg (x B)) (mem_univ A)
    simpa only [x, cutVector, hAV, ite_true] using hh
  have hp : 0 < lengthSq b := length_sq_pos (fun he => hA (congrFun he A))
  apply (lt_irrefl (lengthSq b))
  calc
    _ ≤ 2 * k * (b A)^2 := htotal
    _ ≤ (2 * k) * (e^2 * lengthSq b) :=
      mul_le_mul_of_nonneg_left (hbit.trans htailSq) (by positivity)
    _ = (2 * k * e^2) * lengthSq b := by ring
    _ < 1 * lengthSq b := mul_lt_mul_of_pos_right hsmall hp
    _ = _ := one_mul _

end WholeLines
