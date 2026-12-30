import WholeLines.Critical
import WholeLines.Overlap

/-! Sign combinations on the surviving columns of a sampled row span. -/

open Finset Matrix

namespace WholeLines

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The coefficients of a signed original row among the lost rows. -/
def CoordinateSignLine (R : Finset I) (x : I → ℚ) : Prop :=
  ∃ a ∈ R, (x a = 1 ∨ x a = -1) ∧ ∀ i, i ≠ a → x i = 0

/-- Signed halves on a closed four-set, with parity opposite to the
common column product. -/
def ClosedHalfSignLine (H : Matrix I I ℚ) (Q : Finset I) (x : I → ℚ) : Prop :=
  Q ∈ closedSets H ∧
    (∀ i ∉ Q, x i = 0) ∧
    (∀ i ∈ Q, x i = 1 / 2 ∨ x i = -1 / 2) ∧
    (∏ i ∈ Q, (2 * x i)) = -quartic H Q

/-- Classification of all sign combinations of the lost rows on the
surviving columns. -/
def SignLineClassification (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  ∀ x : I → ℚ, (∀ i ∉ R, x i = 0) →
    ((∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1) ↔
      CoordinateSignLine R x ∨ ∃ Q ⊆ R, ClosedHalfSignLine H Q x)

/-- Distinct closed four-sets contained in the lost rows are disjoint. -/
def LostClosedDisjoint (H : Matrix I I ℚ) (R : Finset I) : Prop :=
  ∀ Q ∈ closedSets H, Q ⊆ R → ∀ T ∈ closedSets H, T ⊆ R → Q ≠ T → Disjoint Q T

variable {H : Matrix I I ℚ} {Q R C : Finset I}

theorem quartic_eq_column_product (hh : ButsonTowers.IsHadamard H) (hQ : Q ∈ closedSets H)
    (j : I) : quartic H Q = ∏ i ∈ Q, H i j := by
  have hn : order I ≠ 0 := by exact_mod_cast hh.1.ne'
  unfold quartic
  rw [show (∑ k, ∏ i ∈ Q, H i k) = ∑ _k : I, ∏ i ∈ Q, H i j from
    sum_congr rfl fun k _ => (mem_closedSets.mp hQ).2 k j,
    sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn

omit [Fintype I] in
private theorem prod_signs (S : Finset I) (s : I → ℚ)
    (hs : ∀ i ∈ S, s i = 1 ∨ s i = -1) :
    (∏ i ∈ S, s i) = 1 ∨ (∏ i ∈ S, s i) = -1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [prod_insert hi]
    rcases hs i (mem_insert_self _ _) with h | h <;>
      rcases ih (fun k hk => hs k (mem_insert_of_mem hk)) with e | e <;> simp [h, e]

private theorem odd_signs_sum (s : Fin 4 → ℚ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : (∏ i, s i) = -1) : (∑ i, s i) / 2 = 1 ∨ (∑ i, s i) / 2 = -1 := by
  rw [Fin.prod_univ_four] at hp
  rw [Fin.sum_univ_four]
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
    rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3 <;>
    norm_num [h0, h1, h2, h3] at hp <;> norm_num [h0, h1, h2, h3]

/-- A closed half combination is a sign on every column. -/
theorem ClosedHalfSignLine.combination (hh : ButsonTowers.IsHadamard H)
    {x : I → ℚ} (hx : ClosedHalfSignLine H Q x) (j : I) :
    (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1 := by
  obtain ⟨hQ, hzero, hhalf, hparity⟩ := hx
  let e : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq
    (by simpa using (mem_closedSets.mp hQ).1 : Fintype.card Q = 4)).symm
  let f (i : I) := (2 * x i) * H i j
  let s (k : Fin 4) := f (e k)
  have hs (k : Fin 4) : s k = 1 ∨ s k = -1 := by
    rcases hhalf (e k) (e k).property with h | h <;>
      rcases hh.2.1 (e k) j with h' | h' <;> norm_num [s, f, h, h']
  have ht := quartic_eq_column_product hh hQ j
  have hp : (∏ k, s k) = -1 := by
    calc
      _ = ∏ i ∈ Q, f i := (Equiv.prod_comp e (fun i : Q => f i)).trans (prod_coe_sort _ _)
      _ = -1 := by
        simp only [f, prod_mul_distrib, hparity, ht]
        rcases prod_signs Q (fun i => H i j) (fun i _ => hh.2.1 i j) with h | h <;> norm_num [h]
  have he : (∑ i, x i * H i j) = (∑ k, s k) / 2 := by
    rw [← sum_subset (subset_univ Q) (fun i _ hi => by simp [hzero i hi])]
    calc
      _ = ∑ i ∈ Q, f i / 2 := sum_congr rfl (fun i _ => by dsimp [f]; ring)
      _ = _ := by
        rw [sum_div]
        exact ((Equiv.sum_comp e (fun i : Q => f i / 2)).trans
          (sum_coe_sort Q (fun i => f i / 2))).symm
  rw [he]
  exact odd_signs_sum s hs hp

private theorem eq_of_restricted_combinations (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I) {x y : I → ℚ}
    (hx : ∀ i ∉ R, x i = 0) (hy : ∀ i ∉ R, y i = 0)
    (he : ∀ j ∉ C, (∑ i, x i * H i j) = ∑ i, y i * H i j) : x = y := by
  have hz (j : I) (hj : j ∉ C) : ∑ i : R, H i j * (x i - y i) = 0 := by
    calc
      _ = ∑ i ∈ R, H i j * (x i - y i) := sum_coe_sort R _
      _ = ∑ i, H i j * (x i - y i) :=
        sum_subset (subset_univ R) (fun i _ hi => by simp [hx i hi, hy i hi])
      _ = 0 := by
        simp_rw [mul_comm (H _ _), sub_mul, sum_sub_distrib, sub_eq_zero]
        exact he j hj
  funext i
  by_cases hi : i ∈ R
  · exact sub_eq_zero.mp (restricted_kernel hh hrc (fun a => x a - y a) hz ⟨i, hi⟩)
  · rw [hx i hi, hy i hi]

private theorem round_closed (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I) {x : I → ℚ}
    (hx : ∀ i ∉ R, x i = 0)
    (hsign : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1)
    (hQ : Q ∈ closedSets H) (hQR : Q ⊆ R)
    (hbound : ∀ i ∈ Q, 7 / 16 ≤ |x i| ∧ |x i| ≤ 9 / 16)
    (hparity : (∏ i ∈ Q, x i) * quartic H Q < 0)
    (htail : (∑ i ∈ R \ Q, |x i|) ≤ 1 / 8) : ClosedHalfSignLine H Q x := by
  let s (i : I) : ℚ := if 0 ≤ x i then 1 else -1
  let y (i : I) : ℚ := if i ∈ Q then s i / 2 else 0
  have hs (i : I) : s i = 1 ∨ s i = -1 := by
    by_cases h : 0 ≤ x i <;> simp [s, h]
  have hsign_abs (i : I) : x i = s i * |x i| := by
    by_cases h : 0 ≤ x i
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (lt_of_not_ge h)]
  have hyzero (i : I) (hi : i ∉ Q) : y i = 0 := ite_eq_right hi
  have hyoutside (i : I) (hi : i ∉ R) : y i = 0 := hyzero i (fun h => hi (hQR h))
  have hsparity : (∏ i ∈ Q, s i) * quartic H Q < 0 := by
    have hprod : (∏ i ∈ Q, x i) = (∏ i ∈ Q, s i) * (∏ i ∈ Q, |x i|) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun i _ => hsign_abs i)
    by_contra! h
    have hnonneg := mul_nonneg h (prod_nonneg (fun i (_ : i ∈ Q) => abs_nonneg (x i)))
    rw [mul_right_comm, ← hprod] at hnonneg
    exact (not_le_of_gt hparity) hnonneg
  have ht : quartic H Q = 1 ∨ quartic H Q = -1 := by
    obtain ⟨j⟩ := Fintype.card_pos_iff.mp hh.1
    rw [quartic_eq_column_product hh hQ j]
    exact prod_signs Q (fun i => H i j) (fun i _ => hh.2.1 i j)
  have hy : ClosedHalfSignLine H Q y := by
    refine ⟨hQ, hyzero, ?_, ?_⟩
    · intro i hi
      rcases hs i with h | h <;> simp [y, hi, h]
    · rw [show (∏ i ∈ Q, (2 * y i)) = ∏ i ∈ Q, s i from
        prod_congr rfl fun i hi => by
          rw [show y i = s i / 2 from ite_eq_left hi]
          ring]
      rcases prod_signs Q s (fun i _ => hs i) with h | h <;> rcases ht with h' | h' <;>
        norm_num [h, h'] at hsparity <;> norm_num [h, h']
  have hdiff (i : I) (hi : i ∈ Q) : |x i - y i| ≤ 1 / 16 := by
    obtain ⟨hl, hu⟩ := hbound i hi
    by_cases h : 0 ≤ x i
    · rw [abs_of_nonneg h] at hl hu
      simp only [y, ite_eq_left hi, s, ite_eq_left h, abs_le]
      constructor <;> linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at hl hu
      simp only [y, ite_eq_left hi, s, ite_eq_right h, abs_le]
      constructor <;> linarith
  have hsum : (∑ i, |x i - y i|) ≤ 3 / 8 := by
    rw [← sum_subset (subset_univ R) (fun i _ hi => by simp [hx i hi, hyoutside i hi]),
      ← sum_sdiff hQR]
    have hsmall : (∑ i ∈ Q, |x i - y i|) ≤ 1 / 4 := by
      calc
        _ ≤ ∑ _i ∈ Q, (1 / 16 : ℚ) := sum_le_sum hdiff
        _ = _ := by norm_num [sum_const, (mem_closedSets.mp hQ).1]
    have htail' : (∑ i ∈ R \ Q, |x i - y i|) = ∑ i ∈ R \ Q, |x i| :=
      sum_congr rfl (fun i hi => by simp [hyzero i (mem_sdiff.mp hi).2])
    rw [htail']
    linarith only [htail, hsmall]
  have he (j : I) (hj : j ∉ C) : (∑ i, x i * H i j) = ∑ i, y i * H i j := by
    have hd : |(∑ i, x i * H i j) - ∑ i, y i * H i j| ≤ 3 / 8 := by
      simp only [← sum_sub_distrib, ← sub_mul]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (fun i _ => ?_)).trans hsum
      rw [abs_mul]
      rcases hh.2.1 i j with h | h <;> simp [h]
    rcases hsign j hj with h | h <;> rcases hy.combination hh j with h' | h' <;>
      norm_num [h, h'] at hd <;> norm_num [h, h']
  rw [eq_of_restricted_combinations hh hrc hx hyoutside he]
  exact hy

section Ordered

variable {J : Type*} [Fintype J] [LinearOrder J]
  {H : Matrix J J ℚ} {R C : Finset J}

theorem sign_line_classification (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card J)
    (hk : Controlled H R.card C.card R) (hs : Separated H R)
    (hw : Witnesses H R C) : SignLineClassification H R C := by
  intro x hx
  constructor
  · intro hsign
    obtain ⟨hd, hp, ht⟩ := control_bounds hk
    have hres := residual_estimate hh (isolated_pairs_eq_small_pairs hh R) hd hx hsign
    rcases isolated_coefficients_or_closed hh hs hw hp ht x hx hsign hres with ho | hclosed
    · exact Or.inl ho
    · obtain ⟨Q, hQ, hQR, hb, hparity, htail⟩ := hclosed
      exact Or.inr ⟨Q, hQR, round_closed hh hrc hx hsign hQ hQR hb hparity htail⟩
  · rintro (⟨a, _, ha, hzero⟩ | ⟨Q, _, hQ⟩) j _
    · rw [sum_eq_single a (fun i _ hi => by simp [hzero i hi]) (by simp)]
      rcases ha with h | h <;> rcases hh.2.1 a j with h' | h' <;> norm_num [h, h']
    · exact hQ.combination hh j

theorem lost_closed_disjoint_of_separated (hh : ButsonTowers.IsHadamard H)
    (hs : Separated H R) : LostClosedDisjoint H R := by
  intro Q hQ hQR T hT hTR hne
  exact hs Q ((mem_sampled_exceptional H R Q).mpr ⟨Bernoulli.closed_exceptional hh hQ, hQR⟩)
    T ((mem_sampled_exceptional H R T).mpr ⟨Bernoulli.closed_exceptional hh hT, hTR⟩) hne

end Ordered

open Draw

/-- Failure of the classification or of disjointness on the row axis
in the independent fixed-size deletion model. -/
theorem sign_line_classification_rate {J : Type*} [Fintype J] [d : DecidableEq J]
    {H : Matrix J J ℚ} (hh : ButsonTowers.IsHadamard H) {r c : ℕ} {x K : ℝ}
    (hx : 12 ≤ x) (hx' : K + 1 ≤ x) (hK : 0 ≤ K) (hn : (Fintype.card J : ℝ) = x^4)
    (hr : (r : ℝ) ≤ K * x) (hc : (c : ℝ) ≤ K * x) :
    both r c (fun R C => ¬ (SignLineClassification H R C ∧ LostClosedDisjoint H R)) ≤
      spanConstant K / Real.sqrt x := by
  obtain ⟨_, hR, hC, hRC⟩ := critical_sizes hx hx' hK hn hr hc
  have hrn : r ≤ Fintype.card J := by omega
  have hcn : c ≤ Fintype.card J := by omega
  have hx₁ : 1 ≤ x := by linarith
  have hy : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx₁
  have hyx := Real.sq_sqrt (show 0 ≤ x by linarith)
  let e := Fintype.equivFin J
  let o : LinearOrder J := LinearOrder.lift' e e.injective
  have hd : d = o.toDecidableEq := Subsingleton.elim _ _
  subst d
  let P (R _ : Finset J) := ¬Controlled H r c R
  let S (R _ : Finset J) := ¬Separated H R
  let W (R C : Finset J) := ¬Witnesses H R C
  have hb := both_union (r := r) (c := c)
    (fun R C => ¬ (SignLineClassification H R C ∧ LostClosedDisjoint H R))
    P (fun R C => S R C ∨ W R C) (by
      intro R C hR hC hbad
      unfold P S W
      by_contra! hgood
      obtain ⟨hk, hs, hw⟩ := hgood
      subst r c
      exact hbad ⟨sign_line_classification hh hRC hk hs hw,
        lost_closed_disjoint_of_separated hh hs⟩)
  have hu := (both_union (r := r) (c := c) (fun R C => S R C ∨ W R C) S W
    (fun _ _ _ _ h => h)).trans (add_le_add
      (both_le_left S _ (fun _ _ _ _ h => h)) le_rfl)
  exact (hb.trans (add_le_add (both_le_left P _ (fun _ _ _ _ h => h)) hu)).trans
    ((add_le_add (control_rate hh hrn hx₁ hK hn hr hc hy hyx)
      (add_le_add (uniform_not_separated_le hh r hrn) (both_not_witnesses_le hh r c hrn hcn))).trans
      (event_rate hx₁ hK hn (Nat.cast_nonneg r) (Nat.cast_nonneg c) hr hc hy hyx))

end WholeLines
