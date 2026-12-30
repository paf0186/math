import WholeLines.SampledFrame
import WholeLines.Limits

/-! A small Frobenius norm suffices even after removing arbitrary columns. -/
open Finset Matrix
noncomputable section
namespace WholeLines

section General
variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J]

def fullError (B : Matrix J I ℚ) (a b : J) :=
  (∑ j, B a j * B b j) / order I - if a = b then (1:ℚ) else 0

theorem frame_energy (B : Matrix J I ℚ) (hn : 0 < order I) (x : J → ℚ) :
    (∑ j, (∑ a, B a j * x a)^2) =
    order I * ((∑ a, x a ^ 2) + ∑ a, ∑ b, fullError B a b * (x a * x b)) := by
  have he (a b : J) : (∑ j, B a j * x a * (B b j * x b)) =
      order I * ((if a = b then x a^2 else 0) + fullError B a b * (x a * x b)) := by
    simp_rw [show ∀ j, B a j * x a * (B b j * x b) = B a j * B b j * (x a * x b)
      from fun j => by ring]
    rw [← sum_mul, fullError]
    by_cases h : a = b
    · subst b
      simp only [ite_true]
      field_simp
      ring
    · simp only [h, ite_false]
      field_simp
      ring
  have e (j : I) : (∑ a, B a j * x a)^2 =
      ∑ a, ∑ b, B a j * x a * (B b j * x b) := by
    simp_rw [← mul_sum, ← sum_mul, sq]
  simp_rw [e]
  rw [sum_comm]
  have h (a : J) : (∑ j, ∑ b, B a j * x a * (B b j * x b)) =
      order I * (x a^2 + ∑ b, fullError B a b * (x a * x b)) := by
    rw [sum_comm]
    simp [he, ← mul_sum, sum_add_distrib]
  simp_rw [h, ← mul_sum, sum_add_distrib]

theorem frame_injective (B : Matrix J I ℚ) (C : Finset I)
    (hsign : ∀ a j, B a j = 1 ∨ B a j = -1)
    (hsmall : (∑ a, ∑ b, (fullError B a b)^2) ≤ 1/4)
    (hsize : 2*C.card*Fintype.card J < Fintype.card I)
    (x : J → ℚ) (hx : ∀ j ∉ C, (∑ a, B a j * x a) = 0) (a : J) : x a = 0 := by
  have hn : 0 < order I := by unfold order; exact_mod_cast (by omega : 0 < Fintype.card I)
  let t := ∑ a, x a^2
  let u := ∑ a, ∑ b, fullError B a b * (x a * x b)
  have hu : u^2 ≤ (1/4) * t^2 := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (J × J))
      (fun p => fullError B p.1 p.2) (fun p => x p.1 * x p.2)
    simp only [Fintype.sum_prod_type, mul_pow, ← mul_sum, ← sum_mul] at h
    exact h.trans (by rw [sq t]; exact mul_le_mul_of_nonneg_right hsmall (mul_self_nonneg _))
  have hct : 2 * (C.card:ℚ) * order J < order I := by unfold order; exact_mod_cast hsize
  have hc := erased_coordinate_bound B C hsign x
  have he : (∑ j ∈ C, (∑ a, B a j * x a)^2) = order I * (t+u) := by
    rw [← frame_energy B hn x]
    exact sum_subset (subset_univ _) fun j _ hj => by rw [hx j hj]; norm_num
  rw [he] at hc
  by_contra ha
  have ht : 0 < t :=
    (sq_pos_of_ne_zero ha).trans_le (single_le_sum (fun a _ => sq_nonneg (x a)) (mem_univ a))
  have hl : t/2 ≤ t+u := by nlinarith
  have hh := mul_le_mul_of_nonneg_left hl hn.le
  change order I * (t+u) ≤ _ * t at hc
  nlinarith [mul_lt_mul_of_pos_right hct ht]

end General

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ}

def liftPair (R : Finset I) (A : PairIndex R) : PairIndex I :=
  ⟨(A.val.1.val,A.val.2.val), mem_filter.mpr ⟨mem_univ _,pair_order A⟩⟩

theorem liftPair_sum (R : Finset I) (f : PairIndex I → ℚ) :
    ∑ A : PairIndex R, f (liftPair R A) = ∑ A ∈ sampledPairs R, f A := by
  refine sum_bij (fun A _ => liftPair R A) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A _
    simp [pairLabels, liftPair, insert_subset_iff]
  · intro A _ B _ e
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.val.1) e))
      (Subtype.ext (congrArg (fun p => p.val.2) e)))
  · intro A hA
    have h := (mem_sampled_pairs R A).mp hA
    let i : R := ⟨A.val.1,h (by simp [pairLabels])⟩
    let j : R := ⟨A.val.2,h (by simp [pairLabels])⟩
    exact ⟨⟨(i,j),mem_filter.mpr ⟨mem_univ _,pair_order A⟩⟩,mem_univ _,Subtype.ext rfl⟩

def design (H : Matrix I I ℚ) (R : Finset I) : Matrix (Unit ⊕ PairIndex R) I ℚ :=
  fun a j => Sum.elim (fun _ => 1) (fun A => H A.val.1 j * H A.val.2 j) a

def frameMass (H : Matrix I I ℚ) (R : Finset I) :=
  ∑ A ∈ sampledPairs R, ∑ B ∈ sampledPairs R, centeredGram H A B ^ 2

theorem design_mass (hh : ButsonTowers.IsHadamard H) (R : Finset I) :
    (∑ a, ∑ b, (fullError (design H R) a b)^2) = frameMass H R := by
  have hn : order I ≠ 0 := by exact_mod_cast hh.1.ne'
  have h (A : PairIndex R) : (∑ j, H A.val.1 j * H A.val.2 j) = 0 := by
    rw [row_dot hh, ite_eq_right (show A.val.1.val ≠ A.val.2.val from
      fun e => (pair_order A).ne (Subtype.ext e))]
  have he (A B : PairIndex R) : fullError (design H R) (.inr A) (.inr B) =
      centeredGram H (liftPair R A) (liftPair R B) := by
    have hi : liftPair R A = liftPair R B ↔ A = B := by
      refine ⟨fun e => ?_,congrArg _⟩
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun p => p.val.1) e))
        (Subtype.ext (congrArg (fun p => p.val.2) e)))
    simp only [fullError,Sum.inr.injEq,centeredGram,Matrix.sub_apply,Matrix.one_apply,hi]
    rfl
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,he]
  have ha (A : PairIndex R) : fullError (design H R) (.inl ()) (.inr A) = 0 := by
    simp [fullError,design,h]
  have hb (A : PairIndex R) : fullError (design H R) (.inr A) (.inl ()) = 0 := by
    simp [fullError,design,h]
  have hd : fullError (design H R) (.inl ()) (.inl ()) = 0 := by
    simp [fullError,design,div_self hn]
  simp only [ha,hb,hd,zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,zero_add]
  unfold frameMass
  rw [← liftPair_sum]
  exact sum_congr rfl fun A _ => liftPair_sum R (fun B => centeredGram H (liftPair R A) B ^ 2)


theorem schur_of_mass (hh : ButsonTowers.IsHadamard H) {R C : Finset I}
    (hsize : 2*C.card*(1+R.card.choose 2) < Fintype.card I)
    (hm : frameMass H R ≤ 1/4) : SchurIndependent (border H R C) := by
  intro d w hw
  let v : Unit ⊕ PairIndex R → ℚ := Sum.elim (fun _ => d) (fun A => w A.val)
  have hs (a : Unit ⊕ PairIndex R) (j : I) :
      design H R a j = 1 ∨ design H R a j = -1 := by
    cases a with
    | inl a => exact Or.inl rfl
    | inr A =>
      rcases hh.2.1 A.val.1 j with h|h <;> rcases hh.2.1 A.val.2 j with g|g <;>
        norm_num [design,h,g]
  have he (j : I) (hj : j ∉ C) : (∑ a, design H R a j * v a) = 0 := by
    have h := hw ⟨j,hj⟩
    rw [sum_subtype (pairs R) (p := (· ∈ pairs R)) (by simp)
      (fun A => w A * (border H R C A.1 ⟨j,hj⟩ * border H R C A.2 ⟨j,hj⟩))] at h
    rw [Fintype.sum_sum_type,Fintype.sum_unique]
    change 1 * d + (∑ A : PairIndex R, (H A.val.1 j * H A.val.2 j) * w A.val) = 0
    simp_rw [one_mul,mul_comm (_ * _) (w _)]
    exact h
  have hk := frame_injective (design H R) C hs (by rwa [design_mass hh])
    (by rw [Fintype.card_sum,Fintype.card_unit,pair_index_card,Fintype.card_coe]; exact hsize)
    v he
  exact ⟨hk (.inl ()),fun A hA => hk (.inr ⟨A,hA⟩)⟩

theorem lines_of_mass (hh : ButsonTowers.IsHadamard H) {R C : Finset I}
    (hsize : 2*C.card*(1+R.card.choose 2) < Fintype.card I)
    (hm : frameMass H R ≤ 1/4) : OnlyOriginalSignLines (border H R C) := by
  have hlt : C.card < (univ : Finset I).card := by
    rw [card_univ]; nlinarith
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card hlt
  have : Nonempty {j // j ∉ C} := ⟨⟨j,hj⟩⟩
  exact schur_only_original_lines _ (fun i j => hh.2.1 i j) (schur_of_mass hh hsize hm)

end WholeLines
