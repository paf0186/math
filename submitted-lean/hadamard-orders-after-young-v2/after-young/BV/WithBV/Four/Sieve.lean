/- Source: claude-review-four, Young/Review/Sieve.lean. -/
import Mathlib

/-!
# Banded Bonferroni algebra (four-density.tex Section 5, lower sieve)

`tr x P c` is the alternating sum over subsets `T ⊆ P` whose size satisfies
`c`, of `(-1)^|T| prod_{l in T} x l`. With `c = (· ≤ k)` this is the
Bonferroni truncation `U`. The product over disjoint bands expands into a
single alternating sum over admissible sets; Bonferroni's inequalities hold
both for indicator values (pointwise) and for densities in `[0,1]` (model).
-/

open Finset
namespace Young.Review.Sieve

noncomputable def tr (x : ℕ → ℝ) (P : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => c T.card), (-1:ℝ)^T.card * ∏ l ∈ T, x l

/-- Removing one element: `tr (insert a P) (≤ k+1) = tr P (≤ k+1) - x a * tr P (≤ k)`. -/
theorem tr_insert (x : ℕ → ℝ) {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (k : ℕ) :
    tr x (insert a P) (· ≤ k+1) = tr x P (· ≤ k+1) - x a * tr x P (· ≤ k) := by
  unfold tr
  rw [sum_filter, sum_powerset_insert ha, sum_filter, sum_filter, sub_eq_add_neg]
  congr 1
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun T hT => ?_
  have aT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
  rw [card_insert_of_notMem aT, prod_insert aT]
  by_cases h : T.card ≤ k
  · simp only [if_pos (show T.card + 1 ≤ k + 1 by omega), if_pos h, pow_succ]; ring
  · simp only [if_neg (show ¬ T.card + 1 ≤ k + 1 by omega), if_neg h]; ring

theorem tr_zero (x : ℕ → ℝ) (P : Finset ℕ) : tr x P (· ≤ 0) = 1 := by
  unfold tr
  rw [sum_eq_single ∅]
  · simp
  · intro T hT hne
    exact absurd (card_eq_zero.mp (Nat.le_zero.mp (mem_filter.mp hT).2)) hne
  · intro h; exact absurd (mem_filter.mpr ⟨empty_mem_powerset P, by simp⟩) h

/-- Bonferroni for values in `[0,1]`: even truncations are above, odd below. -/
theorem bonferroni (x : ℕ → ℝ) (P : Finset ℕ) (hx : ∀ l ∈ P, 0 ≤ x l ∧ x l ≤ 1) :
    ∀ k : ℕ, (Even k → ∏ l ∈ P, (1 - x l) ≤ tr x P (· ≤ k)) ∧
      (Odd k → tr x P (· ≤ k) ≤ ∏ l ∈ P, (1 - x l)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro k
    have : tr x ∅ (· ≤ k) = 1 := by
      unfold tr
      rw [powerset_empty, sum_filter, sum_singleton]
      simp
    simp [this]
  | insert a P ha ih =>
    have hxP : ∀ l ∈ P, 0 ≤ x l ∧ x l ≤ 1 := fun l hl => hx l (mem_insert_of_mem hl)
    have hxa := hx a (mem_insert_self a P)
    have ih := ih hxP
    have prod01 : 0 ≤ ∏ l ∈ P, (1 - x l) :=
      prod_nonneg fun l hl => by linarith [(hxP l hl).2]
    intro k
    rcases k with _ | k
    · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [tr_zero, prod_insert ha]
      have : ∏ l ∈ P, (1 - x l) ≤ 1 :=
        prod_le_one₀ (fun l hl => by linarith [(hxP l hl).2]) fun l hl => by linarith [(hxP l hl).1]
      nlinarith
    · rw [tr_insert x ha, prod_insert ha]
      obtain ⟨e1, o1⟩ := ih (k+1)
      obtain ⟨e0, o0⟩ := ih k
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hk : Odd k := by
          rcases Nat.even_or_odd k with hk | hk
          · exact absurd h (by rw [Nat.even_add_one]; exact not_not.mpr hk)
          · exact hk
        have a := e1 h
        have b := o0 hk
        nlinarith [mul_le_mul_of_nonneg_left b hxa.1]
      · have hk : Even k := by
          rcases Nat.even_or_odd k with hk | hk
          · exact hk
          · exact absurd h (by rw [Nat.odd_add_one]; exact not_not.mpr hk)
        have a := o1 h
        have b := e0 hk
        nlinarith [mul_le_mul_of_nonneg_left b hxa.1]

/-- The telescoping inequality: `prod I >= prod U - sum_i (U_i - V_i) prod_{j != i} U_j`. -/
theorem telescope (s : Finset ℕ) (I U V : ℕ → ℝ) (hI : ∀ i ∈ s, 0 ≤ I i) (hIU : ∀ i ∈ s, I i ≤ U i)
    (hVI : ∀ i ∈ s, V i ≤ I i) :
    ∏ i ∈ s, U i - ∑ i ∈ s, (U i - V i) * ∏ j ∈ s.erase i, U j ≤ ∏ i ∈ s, I i := by
  have key : ∏ i ∈ s, U i - ∏ i ∈ s, I i ≤ ∑ i ∈ s, (U i - I i) * ∏ j ∈ s.erase i, U j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hI' : ∀ i ∈ s, 0 ≤ I i := fun i hi => hI i (mem_insert_of_mem hi)
      have hIU' : ∀ i ∈ s, I i ≤ U i := fun i hi => hIU i (mem_insert_of_mem hi)
      have hVI' : ∀ i ∈ s, V i ≤ I i := fun i hi => hVI i (mem_insert_of_mem hi)
      have ih := ih hI' hIU' hVI'
      have Ia := hI a (mem_insert_self a s)
      have IUa := hIU a (mem_insert_self a s)
      rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
      have er : ∀ i ∈ s, ∏ j ∈ (insert a s).erase i, U j = U a * ∏ j ∈ s.erase i, U j := by
        intro i hi
        rw [erase_insert_of_ne (by rintro rfl; exact ha hi), prod_insert (fun h => ha (mem_of_mem_erase h))]
      rw [sum_congr rfl fun i hi => by rw [er i hi]]
      have S0 : 0 ≤ ∑ i ∈ s, (U i - I i) * ∏ j ∈ s.erase i, U j :=
        sum_nonneg fun i hi => mul_nonneg (by linarith [hIU' i hi])
          (prod_nonneg fun j hj => le_trans (hI' j (mem_of_mem_erase hj)) (hIU' j (mem_of_mem_erase hj)))
      have e : ∑ i ∈ s, (U i - I i) * (U a * ∏ j ∈ s.erase i, U j) =
          U a * ∑ i ∈ s, (U i - I i) * ∏ j ∈ s.erase i, U j := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e]
      have pU : 0 ≤ ∏ i ∈ s, U i := prod_nonneg fun i hi => le_trans (hI' i hi) (hIU' i hi)
      have pI : 0 ≤ ∏ i ∈ s, I i := prod_nonneg hI'
      nlinarith [mul_le_mul_of_nonneg_left ih Ia, mul_le_mul_of_nonneg_right IUa S0]
  have mono : ∑ i ∈ s, (U i - I i) * ∏ j ∈ s.erase i, U j ≤
      ∑ i ∈ s, (U i - V i) * ∏ j ∈ s.erase i, U j :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (by linarith [hVI i hi])
      (prod_nonneg fun j hj => le_trans (hI j (mem_of_mem_erase hj)) (hIU j (mem_of_mem_erase hj)))
  linarith

/-- Admissible sets: subsets of the union of the bands whose count in band
`i` satisfies `c i`. -/
noncomputable def adm (s : Finset ℕ) (P : ℕ → Finset ℕ) (c : ℕ → ℕ → Prop)
    [∀ i, DecidablePred (c i)] : Finset (Finset ℕ) :=
  (s.biUnion P).powerset.filter fun T => ∀ i ∈ s, c i (T ∩ P i).card

theorem disj_union {s : Finset ℕ} {P : ℕ → Finset ℕ} {a : ℕ} (ha : a ∉ s)
    (disj : ((insert a s : Finset ℕ) : Set ℕ).PairwiseDisjoint P) {T : Finset ℕ}
    (hT : T ⊆ s.biUnion P) : Disjoint (P a) T := by
  rw [Finset.disjoint_left]
  intro l hla hlT
  obtain ⟨i, hi, hli⟩ := mem_biUnion.mp (hT hlT)
  have hai : a ≠ i := by rintro rfl; exact ha hi
  exact Finset.disjoint_left.mp (disj (by simp) (by simp [hi]) hai) hla hli

theorem inter_band {s : Finset ℕ} {P : ℕ → Finset ℕ} {a i : ℕ} (ha : a ∉ s) (hi : i ∈ s)
    (disj : ((insert a s : Finset ℕ) : Set ℕ).PairwiseDisjoint P) {Ta : Finset ℕ}
    (hTa : Ta ⊆ P a) (T : Finset ℕ) : (Ta ∪ T) ∩ P i = T ∩ P i := by
  have hai : a ≠ i := by rintro rfl; exact ha hi
  have d : Disjoint (P a) (P i) := disj (by simp) (by simp [hi]) hai
  rw [union_inter_distrib_right, (Finset.disjoint_iff_inter_eq_empty.mp
    (Finset.disjoint_of_subset_left hTa d)), empty_union]

theorem prod_tr (x : ℕ → ℝ) (P : ℕ → Finset ℕ) (c : ℕ → ℕ → Prop) [∀ i, DecidablePred (c i)] :
    ∀ s : Finset ℕ, (s : Set ℕ).PairwiseDisjoint P →
      ∏ i ∈ s, tr x (P i) (c i) = ∑ T ∈ adm s P c, (-1:ℝ)^T.card * ∏ l ∈ T, x l := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    unfold adm
    simp only [prod_empty, biUnion_empty, powerset_empty]
    rw [sum_filter, sum_singleton]; simp
  | insert a s ha ih =>
    intro disj
    have disj' : (s : Set ℕ).PairwiseDisjoint P :=
      disj.subset (by intro i hi; simp [Finset.mem_coe.mp hi])
    rw [prod_insert ha, ih disj', tr, sum_mul_sum, ← sum_product']
    refine sum_nbij' (fun p => p.1 ∪ p.2) (fun T => (T ∩ P a, T \ P a)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨Ta, T⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      obtain ⟨hTa, ca⟩ := mem_filter.mp h1
      obtain ⟨hT, cs⟩ := mem_filter.mp h2
      have hTa' := mem_powerset.mp hTa
      have hT' := mem_powerset.mp hT
      refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
      · rw [biUnion_insert]; exact union_subset_union hTa' hT'
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · rw [union_inter_distrib_right, inter_eq_left.mpr hTa',
            Finset.disjoint_iff_inter_eq_empty.mp (disj_union ha disj hT').symm, union_empty]
          exact ca
        · rw [inter_band ha hi disj hTa']; exact cs i hi
    · intro T hT
      obtain ⟨hT1, cT⟩ := mem_filter.mp hT
      have hT1' := mem_powerset.mp hT1
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, ?_⟩,
        mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩⟩
      · exact cT a (mem_insert_self a s)
      · intro l hl
        obtain ⟨hlT, hla⟩ := mem_sdiff.mp hl
        obtain ⟨i, hi, hli⟩ := mem_biUnion.mp (hT1' hlT)
        rcases mem_insert.mp hi with rfl | hi
        · exact absurd hli hla
        · exact mem_biUnion.mpr ⟨i, hi, hli⟩
      · intro i hi
        have hai : a ≠ i := by rintro rfl; exact ha hi
        have d : Disjoint (P a) (P i) := disj (by simp) (by simp [hi]) hai
        have e : (T \ P a) ∩ P i = T ∩ P i := by
          ext l; simp only [mem_inter, mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, fun hla => Finset.disjoint_left.mp d hla h.2⟩, h.2⟩
        rw [e]; exact cT i (mem_insert_of_mem hi)
    · rintro ⟨Ta, T⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have hTa' := mem_powerset.mp (mem_filter.mp h1).1
      have hT' := mem_powerset.mp (mem_filter.mp h2).1
      have d := disj_union ha disj hT'
      simp only [Prod.mk.injEq]
      constructor
      · show (Ta ∪ T) ∩ P a = Ta
        rw [union_inter_distrib_right, inter_eq_left.mpr hTa',
          Finset.disjoint_iff_inter_eq_empty.mp d.symm, union_empty]
      · ext l; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, hl⟩
          · exact absurd (hTa' h) hl
          · exact h
        · intro h; exact ⟨Or.inr h, fun hla => Finset.disjoint_left.mp d hla h⟩
    · intro T _
      simp only
      ext l; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    · rintro ⟨Ta, T⟩ hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      have hTa' := mem_powerset.mp (mem_filter.mp h1).1
      have hT' := mem_powerset.mp (mem_filter.mp h2).1
      have d : Disjoint Ta T := Finset.disjoint_of_subset_left hTa' (disj_union ha disj hT')
      simp only
      rw [card_union_of_disjoint d, prod_union d, pow_add]
      ring

variable {α : Type*}

/-- Integrating an expanded product against `σ`, given the mass of every
admissible intersection. -/
theorem mass_expand (Ω : Finset α) (σ : α → ℝ) (f : α → ℕ → ℝ) (ρ : ℕ → ℝ) (M0 ε : ℝ)
    (s : Finset ℕ) (P : ℕ → Finset ℕ) (c : ℕ → ℕ → Prop) [∀ i, DecidablePred (c i)]
    (disj : (s : Set ℕ).PairwiseDisjoint P)
    (mass : ∀ T ∈ adm s P c, |∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l - M0 * ∏ l ∈ T, ρ l| ≤ ε) :
    |∑ ω ∈ Ω, σ ω * ∏ i ∈ s, tr (f ω) (P i) (c i) - M0 * ∏ i ∈ s, tr ρ (P i) (c i)| ≤
      (adm s P c).card * ε := by
  have e1 : ∑ ω ∈ Ω, σ ω * ∏ i ∈ s, tr (f ω) (P i) (c i) =
      ∑ T ∈ adm s P c, (-1:ℝ)^T.card * ∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l := by
    simp_rw [prod_tr _ P c s disj, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun ω _ => by ring
  rw [e1, prod_tr _ P c s disj, mul_sum, ← sum_sub_distrib]
  calc |∑ T ∈ adm s P c, ((-1:ℝ)^T.card * ∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l -
        M0 * ((-1)^T.card * ∏ l ∈ T, ρ l))|
      ≤ ∑ T ∈ adm s P c, |(-1:ℝ)^T.card * ∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l -
        M0 * ((-1)^T.card * ∏ l ∈ T, ρ l)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ adm s P c, ε := sum_le_sum fun T hT => by
        rw [show (-1:ℝ)^T.card * ∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l -
          M0 * ((-1)^T.card * ∏ l ∈ T, ρ l) =
          (-1)^T.card * (∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l - M0 * ∏ l ∈ T, ρ l) by ring,
          abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact mass T hT
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem tr_le_sub (x : ℕ → ℝ) (P : Finset ℕ) (k : ℕ) :
    tr x P (· ≤ k) - tr x P (· ≤ k+1) = -tr x P (· = k+1) := by
  unfold tr
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases h1 : T.card ≤ k
  · simp [h1, show T.card ≤ k+1 by omega, show T.card ≠ k+1 by omega]
  · by_cases h2 : T.card = k+1
    · simp [h1, h2]
    · simp [h1, h2, show ¬ T.card ≤ k+1 by omega]

/-- The abstract banded lower sieve. `f ω l ∈ {0,1}` is the failure indicator
at `l`, `ρ l ∈ [0,1]` the model density, `k i` even. Note `tr (· = k+1) <= 0`
for even `k`; it is minus the elementary symmetric sum of order `k+1`. -/
theorem fundamental (Ω : Finset α) (σ : α → ℝ) (hσ : ∀ ω ∈ Ω, 0 ≤ σ ω)
    (f : α → ℕ → ℝ) (hf : ∀ ω l, f ω l = 0 ∨ f ω l = 1)
    (ρ : ℕ → ℝ) (M0 ε : ℝ) (s : Finset ℕ) (P : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (hk : ∀ i ∈ s, Even (k i)) (disj : (s : Set ℕ).PairwiseDisjoint P)
    (mass : ∀ T ⊆ s.biUnion P, (∀ i ∈ s, (T ∩ P i).card ≤ k i + 1) →
      |∑ ω ∈ Ω, σ ω * ∏ l ∈ T, f ω l - M0 * ∏ l ∈ T, ρ l| ≤ ε) :
    M0 * (∏ i ∈ s, tr ρ (P i) (· ≤ k i) + ∑ i ∈ s, tr ρ (P i) (· = k i + 1) *
        ∏ j ∈ s.erase i, tr ρ (P j) (· ≤ k j)) -
      (((adm s P (fun i n => n ≤ k i)).card : ℝ) +
        ∑ i ∈ s, ((adm s P (fun j n => if j = i then n = k j + 1 else n ≤ k j)).card : ℝ)) * ε ≤
      ∑ ω ∈ Ω, σ ω * ∏ l ∈ s.biUnion P, (1 - f ω l) := by
  have f01 : ∀ ω l, 0 ≤ f ω l ∧ f ω l ≤ 1 := fun ω l => by
    rcases hf ω l with h | h <;> rw [h] <;> norm_num
  set A : α → ℝ := fun ω => ∏ i ∈ s, tr (f ω) (P i) (· ≤ k i) with hA
  set B : ℕ → α → ℝ := fun i ω => tr (f ω) (P i) (· = k i + 1) *
      ∏ j ∈ s.erase i, tr (f ω) (P j) (· ≤ k j) with hB
  have point : ∀ ω, A ω + ∑ i ∈ s, B i ω ≤ ∏ l ∈ s.biUnion P, (1 - f ω l) := by
    intro ω
    rw [prod_biUnion disj]
    have t := telescope s (fun i => ∏ l ∈ P i, (1 - f ω l)) (fun i => tr (f ω) (P i) (· ≤ k i))
      (fun i => tr (f ω) (P i) (· ≤ k i + 1))
      (fun i _ => prod_nonneg fun l _ => by linarith [(f01 ω l).2])
      (fun i hi => (bonferroni (f ω) (P i) (fun l _ => f01 ω l) (k i)).1 (hk i hi))
      (fun i hi => (bonferroni (f ω) (P i) (fun l _ => f01 ω l) (k i + 1)).2
        ((hk i hi).add_one))
    simp only [tr_le_sub, neg_mul, sum_neg_distrib, sub_neg_eq_add] at t
    exact t
  have lhs : ∑ ω ∈ Ω, σ ω * (A ω + ∑ i ∈ s, B i ω) ≤
      ∑ ω ∈ Ω, σ ω * ∏ l ∈ s.biUnion P, (1 - f ω l) :=
    sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left (point ω) (hσ ω hω)
  have split : ∑ ω ∈ Ω, σ ω * (A ω + ∑ i ∈ s, B i ω) =
      ∑ ω ∈ Ω, σ ω * A ω + ∑ i ∈ s, ∑ ω ∈ Ω, σ ω * B i ω := by
    rw [sum_comm (s := s)]
    simp only [mul_add, mul_sum, sum_add_distrib]
  have m1 := mass_expand Ω σ f ρ M0 ε s P (fun i n => n ≤ k i) disj (fun T hT => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    exact mass T (mem_powerset.mp h1) fun i hi => by have := h2 i hi; omega)
  have m2 : ∀ i ∈ s, M0 * (tr ρ (P i) (· = k i + 1) * ∏ j ∈ s.erase i, tr ρ (P j) (· ≤ k j)) -
      (adm s P (fun j n => if j = i then n = k j + 1 else n ≤ k j)).card * ε ≤
      ∑ ω ∈ Ω, σ ω * B i ω := by
    intro i hi
    have e : ∀ x : ℕ → ℝ, tr x (P i) (· = k i + 1) * ∏ j ∈ s.erase i, tr x (P j) (· ≤ k j) =
        ∏ j ∈ s, tr x (P j) (fun n => if j = i then n = k j + 1 else n ≤ k j) := by
      intro x
      rw [← mul_prod_erase s _ hi]
      simp only [if_pos rfl]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      simp only [if_neg (ne_of_mem_erase hj)]
    have m := mass_expand Ω σ f ρ M0 ε s P
      (fun j n => if j = i then n = k j + 1 else n ≤ k j) disj (fun T hT => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hT
      refine mass T (mem_powerset.mp h1) fun j hj => ?_
      have := h2 j hj
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl] at this; omega
      · simp only [hji, if_false] at this; omega)
    rw [← e ρ] at m
    have e2 : ∀ ω, σ ω * ∏ j ∈ s, tr (f ω) (P j) (fun n => if j = i then n = k j + 1 else n ≤ k j) =
        σ ω * B i ω := fun ω => by rw [hB]; simp only; rw [e (f ω)]
    simp only [e2] at m
    linarith [(abs_le.mp m).1]
  have sa := sum_le_sum m2
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul] at sa
  have a1 := (abs_le.mp m1).1
  have eA : ∑ ω ∈ Ω, σ ω * A ω = ∑ ω ∈ Ω, σ ω * ∏ i ∈ s, tr (f ω) (P i) (· ≤ k i) := rfl
  linarith [lhs, sa, a1, split, eA]

end Young.Review.Sieve
