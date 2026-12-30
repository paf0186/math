import WholeLines.Conditions

/-! Isolation of sign lines from the sampled pair residuals. -/

open Finset Matrix

namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I]
variable {H : Matrix I I ℚ} {R C : Finset I}

private theorem pair_coeff_ordered (x : I → ℚ) (a b : I) (hab : a ≠ b) :
    pairCoeff x (orderedPair a b hab) = x a * x b := by
  rcases lt_or_gt_of_ne hab with h | h
  · simp [pairCoeff, orderedPair, min_eq_left h.le, max_eq_right h.le]
  · simp [pairCoeff, orderedPair, min_eq_right h.le, max_eq_left h.le, mul_comm]

private theorem ordered_pair_mem {a b : I} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    orderedPair a b hab ∈ sampledPairs R := by
  rw [mem_sampled_pairs, ordered_pair_labels]
  exact insert_subset ha (singleton_subset_iff.mpr hb)

private theorem large_pair_union (hh : ButsonTowers.IsHadamard H)
    {A B : PairIndex I} (ha : A ∈ sampledPairs R) (hb : B ∈ sampledPairs R)
    (h : 1 / 2 < |centeredGram H A B|) :
    Disjoint (pairLabels A) (pairLabels B) ∧
      quartic H (pairLabels A ∪ pairLabels B) = centeredGram H A B ∧
      pairLabels A ∪ pairLabels B ∈ sampledExceptional H R := by
  have hne : centeredGram H A B ≠ 0 := by
    intro hz
    norm_num [hz] at h
  have hd := centered_gram_disjoint_of_ne_zero hh hne
  have hab : A ≠ B := by
    rintro rfl
    exact hne (centered_gram_diag hh _)
  have hq : quartic H (pairLabels A ∪ pairLabels B) = centeredGram H A B := by
    rw [quartic_union_pairs hd]
    simp [centeredGram, hab]
  refine ⟨hd, hq, (mem_sampled_exceptional H R _).mpr ⟨?_, ?_⟩⟩
  · exact (mem_exceptional H _).mpr ⟨by simp [card_union_of_disjoint hd], hq ▸ h⟩
  · exact union_subset (mem_sampled_pairs R _ |>.mp ha) (mem_sampled_pairs R _ |>.mp hb)

private theorem large_pairs_card (hh : ButsonTowers.IsHadamard H) :
    (sampledPairs R \ SmallPairs H R).card ≤ 6 * (sampledExceptional H R).card := by
  classical
  have hs : sampledPairs R \ SmallPairs H R ⊆ (sampledExceptional H R).biUnion sampledPairs := by
    intro A hA
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hA
    have he : ∃ B ∈ sampledPairs R, 1 / 2 < |centeredGram H A B| := by
      simpa [SmallPairs, ha, not_le] using hn
    obtain ⟨B, hb, h⟩ := he
    exact mem_biUnion.mpr ⟨_, (large_pair_union hh ha hb h).2.2,
      (mem_sampled_pairs _ _).mpr subset_union_left⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul
  intro Q hQ
  have hc := (mem_exceptional H Q |>.mp ((mem_sampled_exceptional H R Q).mp hQ).1).1
  rw [sampled_pairs_card, hc]
  decide

private theorem quartic_abs_le_one (hh : ButsonTowers.IsHadamard H) (Q : Finset I) :
    |quartic H Q| ≤ 1 := by
  have hn : 0 < order I := by exact_mod_cast hh.1
  rw [quartic, abs_div, abs_of_pos hn, div_le_one₀ hn]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsign (i j : I) : |H i j| = 1 := by
    rcases hh.2.1 i j with h | h <;> simp [h]
  simp [abs_prod, hsign]

private theorem outside_pair_mem_small (hh : ButsonTowers.IsHadamard H)
    (hsep : Separated H R) {Q : Finset I} (hQ : Q ∈ sampledExceptional H R)
    {a k : I} (ha : a ∈ Q) (hk : k ∈ R \ Q) (hak : a ≠ k) :
    orderedPair a k hak ∈ SmallPairs H R := by
  classical
  have hs : orderedPair a k hak ∈ sampledPairs R :=
    ordered_pair_mem ((mem_sampled_exceptional H R Q).mp hQ |>.2 ha) (mem_sdiff.mp hk).1 hak
  refine mem_filter.mpr ⟨hs, ?_⟩
  intro B hB
  by_contra! hlarge
  let T := pairLabels (orderedPair a k hak) ∪ pairLabels B
  have hT : T ∈ sampledExceptional H R := (large_pair_union hh hs hB hlarge).2.2
  have haT : a ∈ T := by simp [T]
  have hkT : k ∈ T := by simp [T]
  have hn : Q ≠ T := fun he => (mem_sdiff.mp hk).2 (he ▸ hkT)
  exact disjoint_left.mp (hsep Q hQ T hT hn) ha haT

private theorem outside_pair_energy (hh : ButsonTowers.IsHadamard H) (x : I → ℚ)
    (hsep : Separated H R) {Q : Finset I} (hQ : Q ∈ sampledExceptional H R)
    {a : I} (ha : a ∈ Q) :
    (|x a|)^2 * (∑ i ∈ R \ Q, (x i)^2) ≤
      ∑ A ∈ SmallPairs H R, (pairCoeff x A)^2 := by
  classical
  let S := R \ Q
  have hne (k : S) : a ≠ k.val := fun h => (mem_sdiff.mp k.property).2 (h ▸ ha)
  let f (k : S) : PairIndex I := orderedPair a k.val (hne k)
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    have hl := congrArg pairLabels hij
    rw [show pairLabels (f i) = {a, i.val} from ordered_pair_labels _ _ _,
      show pairLabels (f j) = {a, j.val} from ordered_pair_labels _ _ _] at hl
    have hi : i.val ∈ ({a, j.val} : Finset I) := hl ▸ (by simp : i.val ∈ ({a, i.val} : Finset I))
    simpa [hne i |>.symm] using hi
  have hsub : (univ : Finset S).image f ⊆ SmallPairs H R := by
    intro A hA
    obtain ⟨k, _, rfl⟩ := mem_image.mp hA
    exact outside_pair_mem_small hh hsep hQ ha k.property (hne k)
  calc
    _ = ∑ k : S, (pairCoeff x (f k))^2 := by
      simp only [f, pair_coeff_ordered, mul_pow, sq_abs, ← mul_sum]
      rw [sum_subtype S (p := (· ∈ S)) (by simp) (fun i => (x i)^2)]
    _ = ∑ A ∈ (univ : Finset S).image f, (pairCoeff x A)^2 :=
      (sum_image (f := fun A => (pairCoeff x A)^2) (s := univ) hf.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => sq_nonneg (pairCoeff x A))

private theorem pair_energy_le (hh : ButsonTowers.IsHadamard H) (x : I → ℚ)
    {η L : ℚ} (hη : η ≤ 1 / 2) (hres : SmallResiduals H R x η)
    (hL : ∀ A ∈ sampledPairs R, |pairCoeff x A| ≤ L) :
    pairEnergy R x ≤ 12 * ((sampledExceptional H R).card + 1) * L^2 := by
  classical
  let S := sampledPairs R \ SmallPairs H R
  have hsmall : SmallPairs H R ⊆ sampledPairs R := filter_subset _ _
  have hcard : (S.card : ℚ) ≤ 6 * (sampledExceptional H R).card := by
    exact_mod_cast large_pairs_card (R := R) hh
  have hsum : (∑ A ∈ S, (pairCoeff x A)^2) ≤ (S.card : ℚ) * L^2 := by
    calc
      _ ≤ ∑ _A ∈ S, L^2 := sum_le_sum (fun A hA => by
        rw [← sq_abs (pairCoeff x A)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL A (mem_sdiff.mp hA).1) 2)
      _ = _ := by simp
  have hsplit :
      (∑ A ∈ S, (pairCoeff x A)^2) + (∑ A ∈ SmallPairs H R, (pairCoeff x A)^2) =
        pairEnergy R x := sum_sdiff hsmall
  have hE : 0 ≤ pairEnergy R x := sum_nonneg (fun A _ => sq_nonneg (pairCoeff x A))
  have hrem := hres.2.1.trans (mul_le_mul_of_nonneg_right hη hE)
  have hlarge := hsum.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg L))
  linarith [sq_nonneg L]

private theorem minority_of_isolated_four (hh : ButsonTowers.IsHadamard H)
    (hWitness : Witnesses H R C)
    (x : I → ℚ) (hx : ∀ i ∉ R, x i = 0)
    {Q : Finset I} (hQ : Q ∈ sampledExceptional H R)
    (hClosed : Q ∉ closedSets H)
    (u : Fin 4 → I) (hu : Function.Injective u) (huQ : univ.image u = Q)
    (h0 : 0 < |x (u 1)|) (h1 : |x (u 1)| ≤ |x (u 0)|)
    (h2 : |x (u 2)| ≤ |x (u 1)|) (h3 : |x (u 3)| ≤ |x (u 1)|)
    (hres : |x (u 0) * x (u 1) + quartic H Q * (x (u 2) * x (u 3))| ≤
      |x (u 0) * x (u 1)| / 32)
    (he : (∑ i ∈ R \ Q, (x i)^2) ≤ (|x (u 0)|)^2 / 32)
    (hn : |(∑ i, (x i)^2) - 1| ≤ (|x (u 0)|)^2 / 32)
    (hT : (∑ i ∈ R \ Q, |x i|) ≤ 1 / 8) :
    ∃ j ∉ C, (∑ i, x i * H i j) ≠ 1 ∧ (∑ i, x i * H i j) ≠ -1 := by
  classical
  have hQR := ((mem_sampled_exceptional H R Q).mp hQ).2
  obtain ⟨j, hj, hp⟩ := hWitness Q hQ hClosed
  refine ⟨j, hj, ?_⟩
  have split (f : I → ℚ) (hf : ∀ i ∉ R, f i = 0) :
      (∑ i, f i) = (∑ k, f (u k)) + ∑ i ∈ R \ Q, f i := by
    rw [← sum_subset (subset_univ R) (fun i _ hi => hf i hi),
      ← sum_sdiff hQR, add_comm, ← huQ, sum_image hu.injOn]
  have htail : |∑ i ∈ R \ Q, x i * H i j| ≤ 1 / 8 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ = ∑ i ∈ R \ Q, |x i| := by
        apply sum_congr rfl
        intro i _
        rcases hh.2.1 i j with h | h <;> simp [h]
      _ ≤ _ := hT
  have hprod : (∏ k, H (u k) j) * quartic H Q < 0 := by
    have himage := prod_image (f := fun i => H i j) (s := univ) hu.injOn
    rw [huQ] at himage
    rwa [← himage]
  rw [split (fun i => x i * H i j) (fun i hi => by simp [hx i hi])]
  apply minority_residual_obstruction (fun k => x (u k)) (fun k => H (u k) j)
    (quartic H Q) (∑ i ∈ R \ Q, (x i)^2) (∑ i ∈ R \ Q, x i * H i j)
    h0 h1 h2 h3 (quartic_abs_le_one hh Q) hres
    ⟨sum_nonneg (fun _ _ => sq_nonneg _), he⟩ ?_ (fun k => hh.2.1 (u k) j) hprod htail
  rwa [← split (fun i => (x i)^2) (fun i hi => by simp [hx i hi])]

set_option maxHeartbeats 450000 in
/-- With small pair residuals, a sign combination is a signed coordinate
or has four large coefficients on a lost closed set and a small tail. -/
theorem isolated_coefficients_or_closed (hh : ButsonTowers.IsHadamard H)
    (hsep : Separated H R) (hWitness : Witnesses H R C)
    {η : ℚ} (hη : 0 ≤ η)
    (hsize : η * ((R.card : ℚ) + 1) * ((sampledExceptional H R).card + 1) ≤
      1 / 10000000)
    (x : I → ℚ) (hx : ∀ i ∉ R, x i = 0)
    (hsign : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1)
    (hres : SmallResiduals H R x η) :
    (∃ a ∈ R, (x a = 1 ∨ x a = -1) ∧ ∀ i, i ≠ a → x i = 0) ∨
      ∃ Q ∈ closedSets H, Q ⊆ R ∧
        (∀ i ∈ Q, 7 / 16 ≤ |x i| ∧ |x i| ≤ 9 / 16) ∧
        (∏ i ∈ Q, x i) * quartic H Q < 0 ∧
        (∑ i ∈ R \ Q, |x i|) ≤ 1 / 8 := by
  classical
  let S := R.filter fun i => x i ≠ 0
  have hxzero (i : I) (hi : i ∉ S) : x i = 0 := by
    by_cases hr : i ∈ R
    · by_contra h
      exact hi (mem_filter.mpr ⟨hr, h⟩)
    · exact hx i hr
  have hS : S.Nonempty := by
    by_contra hn
    have hz (i : I) : x i = 0 := hxzero i (fun hi => hn ⟨i, hi⟩)
    have h := hres.1
    norm_num [pairEnergy, pairCoeff, hz] at h
  obtain ⟨a, ha, hmax⟩ := exists_max_image S (fun i => |x i|) hS
  have haR := (mem_filter.mp ha).1
  have ha₀ : 0 < |x a| := abs_pos.mpr (mem_filter.mp ha).2
  by_cases hS' : (S.erase a).Nonempty
  swap
  · have hz (i : I) (hi : i ≠ a) : x i = 0 :=
      hxzero i (fun hs => hS' ⟨i, mem_erase.mpr ⟨hi, hs⟩⟩)
    have hE : pairEnergy R x = 0 := by
      apply sum_eq_zero
      intro A _
      by_cases he : A.val.1 = a
      · have hne : A.val.2 ≠ a := he ▸ (pair_order A).ne'
        simp [pairCoeff, hz _ hne]
      · simp [pairCoeff, hz _ he]
    have h := hres.1
    rw [hE, mul_zero, sum_eq_single a (fun i _ hi => by simp [hz i hi]) (by simp)] at h
    have hn : (x a)^2 - 1 = 0 := (sq_nonpos_iff _).mp h
    have hf : (x a - 1) * (x a + 1) = 0 := by nlinarith only [hn]
    refine Or.inl ⟨a, haR, ?_, hz⟩
    rcases mul_eq_zero.mp hf with hv | hv
    · exact Or.inl (sub_eq_zero.mp hv)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hv)
  obtain ⟨b, hb, hsecond⟩ := exists_max_image (S.erase a) (fun i => |x i|) hS'
  obtain ⟨hba, hbS⟩ := mem_erase.mp hb
  have hbR := (mem_filter.mp hbS).1
  have hb₀ : 0 < |x b| := abs_pos.mpr (mem_filter.mp hbS).2
  have hba' : |x b| ≤ |x a| := hmax b hbS
  have hmax' (i : I) : |x i| ≤ |x a| := by
    by_cases hi : i ∈ S
    · exact hmax i hi
    · simp [hxzero i hi, abs_nonneg]
  have hsecond' (i : I) (hi : i ≠ a) : |x i| ≤ |x b| := by
    by_cases hs : i ∈ S
    · exact hsecond i (mem_erase.mpr ⟨hi, hs⟩)
    · simp [hxzero i hs, abs_nonneg]
  let A := orderedPair a b hba.symm
  have hA : A ∈ sampledPairs R := ordered_pair_mem haR hbR _
  let L := |x a| * |x b|
  have hL₀ : 0 < L := mul_pos ha₀ hb₀
  have hAcoeff : |pairCoeff x A| = L := by rw [pair_coeff_ordered, abs_mul]
  have hL (B : PairIndex I) (_ : B ∈ sampledPairs R) : |pairCoeff x B| ≤ L := by
    rw [pairCoeff, abs_mul]
    by_cases he : B.val.1 = a
    · have hne : B.val.2 ≠ a := he ▸ (pair_order B).ne'
      rw [he]
      exact mul_le_mul_of_nonneg_left (hsecond' _ hne) (abs_nonneg _)
    · rw [mul_comm]
      exact mul_le_mul (hmax' _) (hsecond' _ he) (abs_nonneg _) (abs_nonneg _)
  have hR1 : 1 ≤ (R.card : ℚ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hQ1 : 1 ≤ ((sampledExceptional H R).card : ℚ) + 1 :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hη' : η ≤ 1 / 2 := by
    have h : η * 1 * 1 ≤ η * ((R.card : ℚ) + 1) * ((sampledExceptional H R).card + 1) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hR1 hη) hQ1 (by norm_num) (by positivity)
    linarith only [h, hsize]
  have hE₀ : 0 ≤ pairEnergy R x := sum_nonneg (fun B _ => sq_nonneg (pairCoeff x B))
  have hE := pair_energy_le hh x hη' hres hL
  -- The bound still holds after multiplying by the row count used in Cauchy-Schwarz.
  have hscaled :
      η * ((R.card : ℚ) + 1) * pairEnergy R x ≤ L^2 / 100000 := by
    calc
      _ ≤ η * ((R.card : ℚ) + 1) *
          (12 * ((sampledExceptional H R).card + 1) * L^2) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ = (12 * (η * ((R.card : ℚ) + 1) * ((sampledExceptional H R).card + 1))) * L^2 := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right hsize (sq_nonneg L)
        linarith only [h, sq_nonneg L]
  have hscaled' : η * pairEnergy R x ≤ L^2 / 100000 := by
    refine le_trans ?_ hscaled
    have h : η * 1 * pairEnergy R x ≤ η * ((R.card : ℚ) + 1) * pairEnergy R x := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 hη) hE₀
    simpa using h
  have hnA : A ∉ SmallPairs H R := by
    intro ha
    have h := single_le_sum (fun B _ => sq_nonneg (pairCoeff x B)) ha
    rw [← sq_abs (pairCoeff x A), hAcoeff] at h
    linarith only [h, hres.2.1, hscaled', sq_pos_of_pos hL₀]
  have hlarge : ∃ B ∈ sampledPairs R, 1 / 2 < |centeredGram H A B| := by
    simpa [SmallPairs, hA, not_le] using hnA
  obtain ⟨B, hB, hBlarge⟩ := hlarge
  let Q := pairLabels A ∪ pairLabels B
  obtain ⟨hd, hQvalue, hQ⟩ := large_pair_union hh hA hB hBlarge
  change Q ∈ sampledExceptional H R at hQ
  change quartic H Q = centeredGram H A B at hQvalue
  have haQ : a ∈ Q := by simp [Q, A]
  have hcross (i : I) (hi : i ∈ pairLabels B) : i ≠ a ∧ i ≠ b := by
    have hn : i ∉ pairLabels A := fun hiA => disjoint_left.mp hd hiA hi
    simpa [A] using hn
  obtain ⟨hc₁, hc₂⟩ := hcross B.val.1 (by simp [pairLabels])
  obtain ⟨hd₁, hd₂⟩ := hcross B.val.2 (by simp [pairLabels])
  let u : Fin 4 → I := ![a, b, B.val.1, B.val.2]
  have hu : Function.Injective u := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, hba, hba.symm, hc₁, hc₁.symm, hc₂, hc₂.symm, hd₁, hd₁.symm, hd₂, hd₂.symm,
        (pair_order B).ne, (pair_order B).ne']
  have huQ : univ.image u = Q := by
    ext k
    change k ∈ univ.image u ↔ k ∈ pairLabels A ∪ pairLabels B
    rw [show pairLabels A = {a, b} from ordered_pair_labels _ _ _]
    simp [pairLabels, u, Fin.exists_fin_succ, eq_comm, or_left_comm]
  have hLsq : L^2 ≤ (|x a|)^4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (x b)) hba' 2
    calc
      _ = (|x a|)^2 * (|x b|)^2 := by rw [mul_pow]
      _ ≤ (|x a|)^2 * (|x a|)^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring
  have hr : |x a * x b + quartic H Q * (x B.val.1 * x B.val.2)| ≤ |x a * x b| / 32 := by
    have h := (hres.2.2 A hA B hB hBlarge).trans hscaled'
    rw [← hQvalue] at h
    change (pairCoeff x (orderedPair a b hba.symm) +
      quartic H Q * (x B.val.1 * x B.val.2))^2 ≤ L^2 / 100000 at h
    rw [pair_coeff_ordered] at h
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [abs_mul]
    change _ ≤ (L / 32)^2
    have h' : L^2 / 100000 ≤ (L / 32)^2 := by nlinarith only [sq_nonneg L]
    exact h.trans h'
  have hnorm : |(∑ i, (x i)^2) - 1| ≤ (|x a|)^2 / 32 := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have h := (hres.1.trans hscaled').trans (div_le_div_of_nonneg_right hLsq (by norm_num))
    refine h.trans ?_
    nlinarith only [sq_nonneg ((|x a|)^2)]
  have hM : |x a| ≤ 2 := by
    have h := single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ a)
    rw [← sq_abs (x a)] at h
    apply (le_abs_self _).trans
    apply abs_le_of_sq_le_sq _ (by norm_num)
    linarith only [h, (abs_le.mp hnorm).2]
  let e := ∑ i ∈ R \ Q, (x i)^2
  let T := ∑ i ∈ R \ Q, |x i|
  have he₀ : 0 ≤ e := sum_nonneg (fun i _ => sq_nonneg (x i))
  have hT₀ : 0 ≤ T := sum_nonneg (fun i _ => abs_nonneg (x i))
  have htail : T ≤ |x a| / 16 := by
    have hCauchy : T^2 ≤ (R.card : ℚ) * e := by
      have h := sum_mul_sq_le_sq_mul_sq (R \ Q) (fun _ => (1 : ℚ)) (fun i => |x i|)
      simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ he₀)
      exact_mod_cast card_le_card (sdiff_subset : R \ Q ⊆ R)
    have hOutside : (|x a|)^2 * e ≤ η * pairEnergy R x :=
      (outside_pair_energy hh x hsep hQ haQ).trans hres.2.1
    have hs : (|x a|)^2 * T^2 ≤ L^2 / 100000 := by
      calc
        _ ≤ (|x a|)^2 * ((R.card : ℚ) * e) :=
          mul_le_mul_of_nonneg_left hCauchy (sq_nonneg _)
        _ = (R.card : ℚ) * ((|x a|)^2 * e) := by ring
        _ ≤ (R.card : ℚ) * (η * pairEnergy R x) :=
          mul_le_mul_of_nonneg_left hOutside (by positivity)
        _ ≤ η * ((R.card : ℚ) + 1) * pairEnergy R x := by
          rw [← mul_assoc, mul_comm (R.card : ℚ) η]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) hη) hE₀
        _ ≤ _ := hscaled
    refine (le_abs_self T).trans (abs_le_of_sq_le_sq ?_ (by positivity))
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha₀)
    exact hs.trans ((div_le_div_of_nonneg_right hLsq (by norm_num)).trans (by
      nlinarith only [sq_nonneg ((|x a|)^2)]))
  have he : e ≤ (|x a|)^2 / 32 := by
    have h : e ≤ T^2 := by
      rw [pow_two, mul_sum]
      exact sum_le_sum (fun i hi => by
        rw [← sq_abs (x i), pow_two]
        exact mul_le_mul_of_nonneg_right (single_le_sum (fun k _ => abs_nonneg (x k)) hi)
          (abs_nonneg _))
    nlinarith only [h, pow_le_pow_left₀ hT₀ htail 2, sq_nonneg (|x a|)]
  have htail' : T ≤ 1 / 8 := by linarith only [htail, hM]
  by_cases hClosed : Q ∈ closedSets H
  · have hn : |(|x a|)^2 + (|x b|)^2 + (|x B.val.1|)^2 + (|x B.val.2|)^2 + e - 1|
        ≤ (|x a|)^2 / 32 := by
      have hQR := ((mem_sampled_exceptional H R Q).mp hQ).2
      have hsplit : (∑ i, (x i)^2) = (∑ k, (x (u k))^2) + e := by
        rw [← sum_subset (subset_univ R) (fun i _ hi => by simp [hx i hi]),
          ← sum_sdiff hQR, add_comm]
        change (∑ i ∈ Q, (x i)^2) + e = _ + e
        rw [← huQ, sum_image hu.injOn]
      simpa [hsplit, Fin.sum_univ_four, u, sq_abs] using hnorm
    have hne : x a * x b ≠ 0 := mul_ne_zero (abs_pos.mp ha₀) (abs_pos.mp hb₀)
    obtain ⟨hpair, hneg⟩ := pair_residual_bounds hne hr
    obtain ⟨ha₁, ha₂, hb₁, hb₂, hc₁', hc₂', hd₁', hd₂'⟩ := largest_pair_balances
      hb₀ hba' ⟨abs_nonneg _, hsecond' _ hc₁⟩ ⟨abs_nonneg _, hsecond' _ hd₁⟩
      (quartic_abs_le_one hh Q) hpair ⟨he₀, he⟩ hn
    refine Or.inr ⟨Q, hClosed, ((mem_sampled_exceptional H R Q).mp hQ).2, ?_, ?_, htail'⟩
    · intro i hi
      obtain ⟨k, _, rfl⟩ := mem_image.mp (huQ.symm ▸ hi : i ∈ univ.image u)
      fin_cases k
      · exact ⟨ha₁, ha₂⟩
      · exact ⟨hb₁, hb₂⟩
      · exact ⟨hc₁', hc₂'⟩
      · exact ⟨hd₁', hd₂'⟩
    · have hprod : (∏ i ∈ Q, x i) = x a * x b * x B.val.1 * x B.val.2 := by
        rw [← huQ, prod_image hu.injOn, Fin.prod_univ_four]
        rfl
      rw [hprod]
      convert hneg using 1 <;> ring
  · obtain ⟨j, hj, hpos, hneg⟩ := minority_of_isolated_four hh hWitness x hx hQ hClosed u hu huQ
      (by simpa [u] using hb₀) (by simpa [u] using hba')
      (by simpa [u] using hsecond' _ hc₁) (by simpa [u] using hsecond' _ hd₁)
      (by simpa [u] using hr) (by simpa [u, e] using he)
      (by simpa [u] using hnorm) htail'
    exact False.elim ((hsign j hj).elim hpos hneg)

/-- A sign combination with small sampled pair residuals has exactly one
nonzero coefficient if the exceptional four-sets are disjoint, have
surviving minority columns, and none is closed. -/
theorem isolated_coefficients (hh : ButsonTowers.IsHadamard H)
    (hsep : Separated H R) (hWitness : Witnesses H R C)
    (hClosed : Draw.free (closedSets H) R) {η : ℚ} (hη : 0 ≤ η)
    (hsize : η * ((R.card : ℚ) + 1) * ((sampledExceptional H R).card + 1) ≤
      1 / 10000000)
    (x : I → ℚ) (hx : ∀ i ∉ R, x i = 0)
    (hsign : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1)
    (hres : SmallResiduals H R x η) :
    ∃ a ∈ R, (x a = 1 ∨ x a = -1) ∧ ∀ i, i ≠ a → x i = 0 := by
  rcases isolated_coefficients_or_closed hh hsep hWitness hη hsize x hx hsign hres with h | h
  · exact h
  · obtain ⟨Q, hQ, hQR, _⟩ := h
    exact (hClosed Q hQ hQR).elim

/-- The coefficient statement gives the original sign lines in the
restricted border whenever the residual estimates hold on all its sign
combinations. -/
theorem only_original_sign_lines_of_small_residuals (hh : ButsonTowers.IsHadamard H)
    (hsep : Separated H R) (hWitness : Witnesses H R C)
    (hClosed : Draw.free (closedSets H) R) {η : ℚ} (hη : 0 ≤ η)
    (hsize : η * ((R.card : ℚ) + 1) * ((sampledExceptional H R).card + 1) ≤
      1 / 10000000)
    (hres : ∀ x : I → ℚ, (∀ i ∉ R, x i = 0) →
      (∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1) →
      SmallResiduals H R x η) :
    OnlyOriginalSignLines (border H R C) := by
  classical
  intro z hz hsign
  obtain ⟨y, hy⟩ := hz
  let x (i : I) : ℚ := if hi : i ∈ R then y ⟨i, hi⟩ else 0
  have hx (i : I) (hi : i ∉ R) : x i = 0 := dite_eq_right hi
  have he (j : I) (hj : j ∉ C) : (∑ i, x i * H i j) = z ⟨j, hj⟩ := by
    calc
      _ = ∑ i ∈ R, x i * H i j :=
        (sum_subset (subset_univ R) (fun i _ hi => by simp [hx i hi])).symm
      _ = ∑ i : R, x i.val * H i.val j :=
        sum_subtype R (p := (· ∈ R)) (by simp) (fun i => x i * H i j)
      _ = _ := by
        have h : (∑ i : R, border H R C i ⟨j, hj⟩ * y i) = z ⟨j, hj⟩ :=
          congrFun hy ⟨j, hj⟩
        simpa [x, border, mul_comm] using h
  have hs (j : I) (hj : j ∉ C) :
      (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1 := by
    rw [he j hj]
    exact hsign ⟨j, hj⟩
  obtain ⟨a, ha, hsign', hzero⟩ :=
    isolated_coefficients hh hsep hWitness hClosed hη hsize x hx hs (hres x hx hs)
  refine ⟨⟨a, ha⟩, x a, hsign', ?_⟩
  funext j
  rw [← he j.val j.property,
    sum_eq_single a (fun i _ hi => by simp [hzero i hi]) (by simp)]
  rfl

end WholeLines
