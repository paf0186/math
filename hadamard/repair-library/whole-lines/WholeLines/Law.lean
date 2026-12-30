import WholeLines.Borders
import WholeLines.Rate

/-! Uniqueness probabilities for independently and uniformly chosen deleted sets. -/
open Finset Matrix Filter Topology
noncomputable section
namespace WholeLines
open Classical Draw

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℚ}

def both (r c : ℕ) (P : Finset I → Finset I → Prop) : ℝ :=
  (∑ R ∈ univ.powersetCard r, ∑ C ∈ univ.powersetCard c, ind (P R C)) /
    ((Fintype.card I).choose r * ((Fintype.card I).choose c : ℝ))

theorem both_nonneg (r c : ℕ) (P : Finset I → Finset I → Prop) : 0 ≤ both r c P := by
  unfold both
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro R _
  apply sum_nonneg
  intro C _
  unfold ind
  split <;> norm_num

theorem both_transpose (r c : ℕ) (P : Finset I → Finset I → Prop) :
    both r c (fun R C => P C R) = both c r P := by
  unfold both
  rw [sum_comm,mul_comm]

theorem both_independent (r c : ℕ) (P Q : Finset I → Prop) :
    both r c (fun R C => P R ∧ Q C) = uniform r P * uniform c Q := by
  have h (R C : Finset I) : ind (P R ∧ Q C) = ind (P R) * ind (Q C) := by
    by_cases hp : P R <;> simp [ind,hp]
  simp only [both,h,← mul_sum,← sum_mul]
  simp only [uniform, ind, sum_boole]
  ring

theorem both_union {r c : ℕ} (P Q S : Finset I → Finset I → Prop)
    (h : ∀ R C, R.card = r → C.card = c → P R C → Q R C ∨ S R C) :
    both r c P ≤ both r c Q + both r c S := by
  unfold both
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro R hR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro C hC
  have hm := h R C (mem_powersetCard.mp hR).2 (mem_powersetCard.mp hC).2
  unfold ind
  split_ifs <;> first | norm_num1; done | tauto

def uniqueProbability (H : Matrix I I ℚ) (r c : ℕ) : ℝ :=
  both r c (fun R C => ¬Ambiguous H R C)

def noClosed (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  free (closedSets H) R ∧ free (closedSets H.transpose) C

def discrepancy (H : Matrix I I ℚ) (r c : ℕ) : ℝ :=
  both r c (fun R C => ¬(Ambiguous H R C ↔ ¬noClosed H R C))

def extraLine (H : Matrix I I ℚ) (R C : Finset I) : Prop :=
  free (closedSets H) R ∧ ¬OnlyOriginalSignLines (border H R C)

def predicted (H : Matrix I I ℚ) (r c : ℕ) : ℝ :=
  Real.exp (-mean (Fintype.card I) r (closedSets H).card -
    mean (Fintype.card I) c (closedSets H.transpose).card)

theorem discrepancy_le (hh : ButsonTowers.IsHadamard H) {r c : ℕ}
    (hr : 4 * r < Fintype.card I) (hc : 4 * c < Fintype.card I)
    (hrc : r*c < Fintype.card I) :
    discrepancy H r c ≤ both r c (extraLine H) + both c r (extraLine H.transpose) := by
  rw [← both_transpose r c (extraLine H.transpose)]
  apply both_union
  intro R C hR hC h
  subst r c
  have ha := closed_ambiguous hh hr hc
  have hd : noClosed H R C := by
    by_contra hn
    exact h ⟨fun _ => hn, fun _ => ha hn⟩
  by_contra hn
  have hf : ¬Ambiguous H R C := by
    apply unique_of_borders hh hrc
    · exact byContradiction fun he => hn (Or.inl ⟨hd.1,he⟩)
    · exact byContradiction fun he => hn (Or.inr ⟨hd.2,he⟩)
  exact h (by simp [hf,hd])

theorem unique_add_discrepancy (hh : ButsonTowers.IsHadamard H) {r c : ℕ}
    (hr : 4 * r < Fintype.card I) (hc : 4 * c < Fintype.card I) :
    uniqueProbability H r c + discrepancy H r c =
      uniform r (free (closedSets H)) * uniform c (free (closedSets H.transpose)) := by
  rw [← both_independent]
  unfold uniqueProbability discrepancy both
  rw [← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro R hR
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro C hC
  have ha : ¬noClosed H R C → Ambiguous H R C :=
    closed_ambiguous hh (by rwa [(mem_powersetCard.mp hR).2]) (by rwa [(mem_powersetCard.mp hC).2])
  change ind (¬Ambiguous H R C) + ind (¬(Ambiguous H R C ↔ ¬noClosed H R C)) = ind (noClosed H R C)
  by_cases hd : noClosed H R C
  · by_cases h : Ambiguous H R C <;> simp [ind,h,hd]
  · simp [ind,hd,ha hd]

theorem closed_probability (hh : ButsonTowers.IsHadamard H) (hn : 12 ≤ Fintype.card I)
    {r c : ℕ} (hr : r ≤ Fintype.card I) (hc : c ≤ Fintype.card I) :
    |both r c (noClosed H) - predicted H r c| ≤ err (Fintype.card I) r + err (Fintype.card I) c := by
  let n := Fintype.card I
  let x := uniform r (free (closedSets H))
  let y := uniform c (free (closedSets H.transpose))
  let a := Real.exp (-mean n r (closedSets H).card)
  let b := Real.exp (-mean n c (closedSets H.transpose).card)
  have h1 : |x-a| ≤ err n r := exact_avoidance (closed_packing hh) hn r hr
  have h2 : |y-b| ≤ err n c := exact_avoidance (closed_packing (had_transpose hh)) hn c hc
  have hy : |y| ≤ 1 := by
    obtain ⟨h,h'⟩ := uniform_bounds c (free (closedSets H.transpose))
    exact (abs_of_nonneg h).le.trans h'
  have ha : |a| ≤ 1 := by
    unfold a
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by unfold mean; positivity)
  unfold noClosed predicted
  rw [both_independent,sub_eq_add_neg (-mean _ _ _),Real.exp_add]
  change |x*y-a*b| ≤ _
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans h1
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h2

theorem finite_law (hh : ButsonTowers.IsHadamard H) (hn : 12 ≤ Fintype.card I)
    {r c : ℕ} (hr : 4*r < Fintype.card I) (hc : 4*c < Fintype.card I)
    (hrc : r*c < Fintype.card I) :
    |uniqueProbability H r c - predicted H r c| ≤
      both r c (extraLine H) + both c r (extraLine H.transpose) +
      (err (Fintype.card I) r + err (Fintype.card I) c) := by
  have hd := discrepancy_le hh hr hc hrc
  have he := unique_add_discrepancy hh hr hc
  have hg := closed_probability hh hn (r := r) (c := c) (by omega) (by omega)
  unfold noClosed at hg
  rw [both_independent,← he,abs_le] at hg
  have hz : 0 ≤ discrepancy H r c := both_nonneg _ _ _
  rw [abs_le]
  constructor <;> linarith

end WholeLines
