import Young.Pattern
import Young.Pairing

open Matrix
namespace Young

/-- Entries in {0, 1, -1} with square sum one have a unique nonzero entry. -/
private theorem unique_unit {J : Type} [Fintype J] [DecidableEq J] {f : J → ℝ}
    {p : J → Prop} [DecidablePred p] (hf : ∀ j, f j = 0 ∨ f j ∈ unitary ℝ)
    (h : ∑ j, (if p j then (f j)^2 else 0) = 1) :
    ∃ c, p c ∧ f c ∈ unitary ℝ ∧ ∀ x, p x → x ≠ c → f x = 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have hp : p c := by
    by_contra hn
    exact hc (if_neg hn)
  have hu : f c ∈ unitary ℝ := (hf c).resolve_left fun h0 => hc (by simp [h0])
  refine ⟨c, hp, hu, fun x hx hne => ?_⟩
  have sq : f c * f c = 1 := by simpa using hu.1
  have le := Finset.add_le_sum (s := Finset.univ)
    (f := fun j => if p j then (f j)^2 else 0)
    (fun j _ => by split <;> positivity)
    (Finset.mem_univ x) (Finset.mem_univ c) hne
  rw [h] at le
  simp only [hx, hp, if_true] at le
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by nlinarith) (sq_nonneg _))

theorem Pattern.finish {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
    [DecidableEq L] {N b : ℕ} {seen : (I × Bool) → L → Prop} (pos : 0 < N)
    (rows : Fintype.card I = N*b) (labs : Fintype.card L = 2*N)
    (pat : Pattern N seen) (comp : ∀ i l, seen (i,true) l ↔ ¬ seen (i,false) l) :
    R (2*N) b := by
  classical
  obtain ⟨W, lab, gram, unit, inc⟩ := pat
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  have row (x y) : ∑ j, W x j * W y j = if x = y then (N : ℝ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (I × Bool) (I × Bool) ℝ => M x y) gram
  have col (j) : ∑ x, (W x j)^2 = (N : ℝ) := by
    simpa [Matrix.mul_apply, pow_two] using
      congrArg (fun M : Matrix (I × Bool) (I × Bool) ℝ => M j j) (columnGram hN gram)
  -- each pair meets each label in one row
  have own (i l) : ∃ r, ∀ a, seen (i,a) l ↔ r = a := by
    by_cases h : seen (i,false) l
    · exact ⟨false, by simp [h, comp]⟩
    · exact ⟨true, by simp [h, comp]⟩
  choose owner howner using own
  have card (l) : Fintype.card {j // lab j = l} = b := by
    have key : ∑ x, ∑ j, (if lab j = l then (W x j)^2 else 0) = (N : ℝ) * b := by
      simp_rw [inc, Fintype.sum_prod_type, howner]
      simp [rows]
    rw [Finset.sum_comm] at key
    have inner (j) : ∑ x, (if lab j = l then (W x j)^2 else 0) =
        if lab j = l then (N : ℝ) else 0 := by
      split <;> simp [col]
    simp_rw [inner] at key
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at key
    rw [Fintype.card_subtype]
    exact_mod_cast mul_left_cancel₀ hN key
  have ent (i l) := unique_unit (f := W (i, owner i l)) (p := fun j => lab j = l)
    (unit _) (by rw [inc, if_pos ((howner i l _).2 rfl)])
  choose c hc hu hz using ent
  have entry (i a x) : W (i,a) x =
      if owner i (lab x) = a ∧ c i (lab x) = x then W (i, owner i (lab x)) (c i (lab x))
      else 0 := by
    by_cases ha : owner i (lab x) = a
    · subst ha
      by_cases hx : c i (lab x) = x
      · simp [hx]
      · simp [hx, hz i (lab x) x rfl (Ne.symm hx)]
    · rw [if_neg fun h => ha h.1]
      have h0 := inc (i,a) (lab x)
      rw [if_neg fun h => ha ((howner i _ a).1 h),
        Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split <;> positivity)] at h0
      simpa using h0 x (Finset.mem_univ x)
  have byLabel (f : I × Bool → ℝ) : ∑ x, f x = ∑ l, ∑ x, if lab x = l then f x else 0 := by
    rw [Finset.sum_comm]
    simp
  let e : Fin (2*N) ≃ L := (Fintype.equivFinOfCardEq labs).symm
  let g (l) : {j // lab j = l} ≃ Fin b := Fintype.equivFinOfCardEq (card l)
  refine Pairs.combine (ι := I)
    ⟨fun i k => owner i (e k), fun i k => g (e k) ⟨c i (e k), hc i (e k)⟩,
      fun i k => W (i, owner i (e k)) (c i (e k)), fun i k => hu i (e k), ?_, ?_⟩
    (Fintype.equivFinOfCardEq (by simp [rows]; ring)).symm
  · intro i a
    rw [Equiv.sum_comp e (fun l => if owner i l = a then (1 : ℝ) else 0)]
    have h := row (i,a) (i,a)
    rw [if_pos rfl, byLabel] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [← pow_two]
    rw [inc]
    simp only [howner]
  · intro i j hij a d
    simp only [EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    rw [Equiv.sum_comp e (fun l => if owner i l = a ∧ owner j l = d ∧ c i l = c j l
      then W (i, owner i l) (c i l) * W (j, owner j l) (c j l) else 0)]
    have h := row (i,a) (j,d)
    rw [if_neg (by simp [hij]), byLabel] at h
    refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
    rw [Finset.sum_eq_single (c i l)]
    · rw [if_pos (hc i l), entry i a, entry j d, hc i l]
      have sym : c j l = c i l ↔ c i l = c j l := eq_comm
      by_cases h1 : owner i l = a <;> by_cases h2 : owner j l = d <;>
        by_cases h3 : c i l = c j l <;> simp [h1, h2, h3, sym]
    · intro x _ hx
      split_ifs with hl
      · subst hl
        rw [entry i a, if_neg fun h => hx h.2.symm, zero_mul]
      · rfl
    · simp

end Young
