import WholeLines.Closed

/-! Independent deletion and the recurrence for a count of four-sets. -/
open Finset
noncomputable section
namespace WholeLines.Bernoulli
open Classical Draw

variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ}

def weight (p : ℝ) (R : Finset I) := (∏ _i ∈ R, p) * ∏ _i ∈ Rᶜ, (1-p)

def mass (p : ℝ) (P : Finset I → Prop) := ∑ R, weight p R * ind (P R)

theorem weight_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (R : Finset I) : 0 ≤ weight p R :=
  mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr hp')

theorem hit_mass (p : ℝ) (Q : Finset I) : mass p (fun R => Q ⊆ R) = p^Q.card := by
  let g (i : I) : ℝ := if i ∈ Q then 0 else 1-p
  have hl : (∏ i : I, (p + g i)) = p^Q.card := by
    have he (i : I) : p + g i = if i ∈ Q then p else 1 := by
      by_cases hi : i ∈ Q <;> simp [g,hi]
    simp_rw [he]
    rw [prod_ite_mem_eq]
    simp
  rw [← hl,Fintype.prod_add]
  apply sum_congr rfl
  intro R _
  by_cases h : Q ⊆ R
  · have h1 : (∏ i ∈ Rᶜ, g i) = ∏ _i ∈ Rᶜ, (1-p) := by
      apply prod_congr rfl
      intro i hi
      exact ite_eq_right (fun he => (mem_compl.mp hi) (h he))
    simp [weight,ind,h,h1]
  · obtain ⟨i,hi,hr⟩ := not_subset.mp h
    have he : (∏ i ∈ Rᶜ, g i) = 0 := prod_eq_zero (mem_compl.mpr hr) (by simp [g,hi])
    simp [ind,h,he]

theorem mass_one (p : ℝ) : mass p (fun _ : Finset I => True) = 1 := by
  simpa using hit_mass p (∅ : Finset I)

theorem mass_compl (p : ℝ) (P : Finset I → Prop) :
    mass p (fun R => ¬P R) = 1 - mass p P := by
  rw [eq_sub_iff_add_eq,← mass_one (I := I) p]
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun R _ => by by_cases h : P R <;> simp [ind,h]

def hits (F : Finset (Finset I)) (R : Finset I) := (F.filter (· ⊆ R)).card

def joint (p : ℝ) (Q : Finset I) (F : Finset (Finset I)) (A : Set ℕ) :=
  mass p (fun R => Q ⊆ R ∧ hits F R ∈ A)

def shift (A : Set ℕ) := {k : ℕ | k+1 ∈ A}

theorem joint_insert (p : ℝ) (Q : Finset I) {F : Finset (Finset I)} {T : Finset I}
    (ht : T ∉ F) (A : Set ℕ) :
    joint p Q (insert T F) A =
      joint p Q F A + joint p (Q ∪ T) F (shift A) - joint p (Q ∪ T) F A := by
  have he (R : Finset I) : hits (insert T F) R =
      if T ⊆ R then hits F R + 1 else hits F R := by
    unfold hits
    rw [filter_insert]
    split
    · rw [card_insert_of_notMem (fun h => ht (mem_filter.mp h).1)]
    · rfl
  unfold joint mass
  rw [← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro R _
  by_cases h : T ⊆ R <;> simp [ind,he,h,union_subset_iff,shift]

theorem joint_indep (p : ℝ) (Q : Finset I) (F : Finset (Finset I))
    (hd : ∀ T ∈ F, Disjoint Q T) (A : Set ℕ) :
    joint p Q F A = p^Q.card * joint p ∅ F A := by
  have aux (T : Finset I) (h : Disjoint Q T) :
      joint p (Q ∪ T) F A = p^Q.card * joint p T F A := by
    induction F using Finset.induction_on generalizing A T with
    | empty =>
      by_cases hA : 0 ∈ A
      · simp only [joint,hits,filter_empty,card_empty,hA,and_true,hit_mass,card_union_of_disjoint h,pow_add]
      · simp [joint,hits,hA,mass,ind]
    | @insert S F hs ih =>
      have hd' (X : Finset I) (hx : X ∈ F) : Disjoint Q X := hd X (mem_insert_of_mem hx)
      have h' : Disjoint Q (T ∪ S) := disjoint_union_right.mpr ⟨h,hd S (mem_insert_self _ _)⟩
      rw [joint_insert p _ hs,joint_insert p T hs,union_assoc,ih hd' A T h,
        ih hd' (shift A) _ h',ih hd' A _ h']
      ring
  simpa using aux ∅ (by simp)


def far (Q : Finset I) (F : Finset (Finset I)) := F.filter (Disjoint Q)
def near (Q : Finset I) (F : Finset (Finset I)) := F.filter fun T => ¬Disjoint Q T

def spill (p : ℝ) (Q X : Finset I) (F : Finset (Finset I)) :=
  ∑ T ∈ near Q F, p^(X ∪ T).card

theorem joint_drop (hp : 0 ≤ p) (hp' : p ≤ 1) (Q X : Finset I) (F : Finset (Finset I))
    (A : Set ℕ) : |joint p X F A - joint p X (far Q F) A| ≤ spill p Q X F := by
  let d (R : Finset I) := ind (X ⊆ R ∧ hits F R ∈ A) - ind (X ⊆ R ∧ hits (far Q F) R ∈ A)
  have hd (R : Finset I) : |d R| ≤ ∑ T ∈ near Q F, ind (X ∪ T ⊆ R) := by
    have hp0 (T : Finset I) (_ : T ∈ near Q F) : 0 ≤ ind (X ∪ T ⊆ R) := by
      unfold ind; split <;> norm_num
    by_cases hx : X ⊆ R
    · by_cases h : ∃ T ∈ near Q F, T ⊆ R
      · obtain ⟨T,ht,he⟩ := h
        refine le_trans ?_ (single_le_sum hp0 ht)
        have hu := union_subset hx he
        rw [show ind (X ∪ T ⊆ R) = 1 by simp [ind,hu]]
        unfold d ind
        split_ifs <;> norm_num
      · have he : hits (far Q F) R = hits F R := by
          unfold hits far
          congr 1
          ext T
          simp only [mem_filter]
          exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e =>
            ⟨⟨e.1,byContradiction fun hn => h ⟨T,mem_filter.mpr ⟨e.1,hn⟩,e.2⟩⟩,e.2⟩⟩
        simpa only [d,he,sub_self,abs_zero] using (sum_nonneg hp0)
    · simpa [d,hx] using sum_nonneg hp0
  have he : spill p Q X F = ∑ R, weight p R * ∑ T ∈ near Q F, ind (X ∪ T ⊆ R) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => (hit_mass p (X ∪ T)).symm
  rw [he]
  unfold joint mass
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro R _
  rw [← mul_sub,abs_mul,abs_of_nonneg (weight_nonneg hp hp' R)]
  exact mul_le_mul_of_nonneg_left (hd R) (weight_nonneg hp hp' R)

theorem joint_error (hp : 0 ≤ p) (hp' : p ≤ 1) (Q : Finset I) (F : Finset (Finset I))
    (A : Set ℕ) :
    |joint p Q F A - p^Q.card * joint p ∅ F A| ≤
      spill p Q Q F + p^Q.card * spill p Q ∅ F := by
  have hi := joint_indep p Q (far Q F) (fun _ ht => (mem_filter.mp ht).2) A
  refine (abs_sub_le _ (joint p Q (far Q F) A) _).trans
    (add_le_add (joint_drop hp hp' Q Q F A) ?_)
  rw [hi,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg hp _),abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (joint_drop hp hp' Q ∅ F A) (by positivity)

end WholeLines.Bernoulli
