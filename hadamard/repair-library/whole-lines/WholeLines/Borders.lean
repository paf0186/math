import WholeLines.Switch

/-! Rank on the surviving coordinates and simultaneous alignment of the borders. -/
open Finset Matrix
namespace WholeLines
variable {I : Type*} [Fintype I] [DecidableEq I] {H Y : Matrix I I ℚ} {R C : Finset I}

def border (H : Matrix I I ℚ) (R C : Finset I) : Matrix R {j // j ∉ C} ℚ :=
  fun i j => H i j

theorem restricted_energy (hh : ButsonTowers.IsHadamard H) (R : Finset I) (x : R → ℚ) :
    (∑ j, (∑ i : R, H i j * x i)^2) = order I * ∑ i, (x i)^2 := by
  let f (a b : R) (j : I) := H a j * H b j * (x a * x b)
  have h (a b : R) : (∑ j, f a b j) = if a = b then order I * (x a)^2 else 0 := by
    unfold f
    rw [← sum_mul, row_dot hh]
    by_cases h : a = b
    · subst b; simp [sq]
    · simp [h,show a.val ≠ b.val from fun he => h (Subtype.ext he)]
  have he (j : I) : (∑ i : R, H i j * x i)^2 = ∑ a : R, ∑ b : R, f a b j := by
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    unfold f
    ring
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  simp [h]

theorem restricted_kernel (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I) (x : R → ℚ)
    (hx : ∀ j ∉ C, ∑ i : R, H i j * x i = 0) (i : R) : x i = 0 := by
  have he := erased_coordinate_bound (fun (a : R) (j : I) => H a j) C
    (fun a j => hh.2.1 a j) x
  have heq : (∑ j ∈ C, (∑ a : R, H a j * x a)^2) = order I * ∑ a, (x a)^2 := by
    rw [← restricted_energy hh]
    exact sum_subset (subset_univ _) fun j _ hj => by rw [hx j hj]; norm_num
  rw [heq] at he
  have ht : (C.card:ℚ) * order R < order I := by
    unfold order
    rw [Fintype.card_coe,mul_comm]
    exact_mod_cast hrc
  by_contra hn
  have hp : 0 < ∑ a, (x a)^2 :=
    (sq_pos_of_ne_zero hn).trans_le (single_le_sum (fun a _ => sq_nonneg (x a)) (mem_univ i))
  exact (not_le.mpr (mul_lt_mul_of_pos_right ht hp)) he

theorem border_independent (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I) : LinearIndependent ℚ (border H R C).row := by
  rw [Fintype.linearIndependent_iff]
  intro x hx
  apply restricted_kernel hh hrc x
  intro j hj
  have he := congrFun hx (⟨j,hj⟩ : {l // l ∉ C})
  simpa [sum_apply, Matrix.row, border, mul_comm] using he

theorem split_axes (R : Finset I) (f : I → ℚ) :
    (∑ i : R, f i) + (∑ i : {i // i ∉ R}, f i) = ∑ i, f i := by
  rw [← sum_subtype R (p := (· ∈ R)) (by simp) f,
    ← sum_subtype Rᶜ (p := (· ∉ R)) (by simp) f, sum_add_sum_compl]

theorem border_same_gram (hh : ButsonTowers.IsHadamard H) (hy : ButsonTowers.IsHadamard Y)
    (ha : Agrees H Y R C) :
    (border H R C).transpose * border H R C = (border Y R C).transpose * border Y R C := by
  ext j k
  have e : ∑ i, H i j * H i k = ∑ i, Y i j * Y i k := by rw [col_dot hh,col_dot hy]
  rw [← split_axes R (fun i => H i j * H i k),
    ← split_axes R (fun i => Y i j * Y i k)] at e
  have he : (∑ i : {i // i ∉ R}, H i j * H i k) =
      ∑ i : {i // i ∉ R}, Y i j * Y i k := by
    apply sum_congr rfl
    intro i _
    rw [ha i i.property j j.property,ha i i.property k k.property]
  rw [he] at e
  simp only [Matrix.mul_apply,transpose_apply,border]
  exact add_right_cancel e

theorem align_border (hh : ButsonTowers.IsHadamard H) (hy : ButsonTowers.IsHadamard Y)
    (ha : Agrees H Y R C) (hrc : R.card * C.card < Fintype.card I)
    (hl : OnlyOriginalSignLines (border H R C)) :
    ∃ (p : Equiv.Perm R) (s : R → ℚ), SameBorder H Y R C p s := by
  obtain ⟨p,s,hs,he⟩ := borders_equivalent _ _ (border_independent hh hrc) hl
    (fun i j => hy.2.1 i j) (border_same_gram hh hy ha)
  exact ⟨p,s,hs,fun i j hj => congrFun (he i) ⟨j,hj⟩⟩

theorem align_corner (hh : ButsonTowers.IsHadamard H) (hy : ButsonTowers.IsHadamard Y)
    (ha : Agrees H Y R C) (hrc : R.card * C.card < Fintype.card I)
    {p : Equiv.Perm R} {s : R → ℚ} {q : Equiv.Perm C} {t : C → ℚ}
    (hb : SameBorder H Y R C p s) (hx : SameBorder H.transpose Y.transpose C R q t)
    (i : R) (j : C) : Y i j = s i * t j * H (p i) (q j) := by
  let x (a : C) := Y i a - s i * t a * H (p i) (q a)
  suffices x j = 0 from sub_eq_zero.mp this
  refine restricted_kernel (had_transpose hy) (show C.card * R.card < Fintype.card I by
    rwa [Nat.mul_comm]) x ?_ j
  intro l hl
  have hne (k : R) : l ≠ k.val := fun h => hl (h.symm ▸ k.property)
  have e : (∑ a, Y l a * Y i a) = s i * (∑ a, H l a * H (p i) a) := by
    rw [row_dot hh,row_dot hy,ite_eq_right (hne i),ite_eq_right (hne (p i)),mul_zero]
  rw [← split_axes C (fun a => Y l a * Y i a),
    ← split_axes C (fun a => H l a * H (p i) a),
    mul_add] at e
  have ho : (∑ a : {a // a ∉ C}, Y l a * Y i a) =
      s i * ∑ a : {a // a ∉ C}, H l a * H (p i) a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [ha l hl a a.property,hb.2 i a a.property]
    ring
  rw [ho] at e
  have ei := add_right_cancel e
  simp only [transpose_apply, x, mul_sub, sum_sub_distrib]
  apply sub_eq_zero.mpr
  rw [ei,← Equiv.sum_comp q (fun a : C => H l a * H (p i) a),mul_sum]
  apply sum_congr rfl
  intro a _
  have he : Y l a = t a * H l (q a) := hx.2 a l hl
  rw [he]
  rcases hx.1 a with ht | ht <;> rw [ht] <;> ring

theorem unique_of_borders (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I)
    (hr : OnlyOriginalSignLines (border H R C))
    (hc : OnlyOriginalSignLines (border H.transpose C R)) : ¬Ambiguous H R C := by
  rintro ⟨Y,hy,ha,hne⟩
  obtain ⟨p,s,hb⟩ := align_border hh hy ha hrc hr
  obtain ⟨q,t,hx⟩ := align_border (had_transpose hh) (had_transpose hy)
    (R := C) (C := R) (fun i hi j hj => ha j hj i hi) (by rwa [Nat.mul_comm]) hc
  exact hne ⟨ha,p,s,q,t,hb,hx,align_corner hh hy ha hrc hb hx⟩

theorem unique_of_schur [LinearOrder I] (hh : ButsonTowers.IsHadamard H)
    (hrc : R.card * C.card < Fintype.card I)
    (hr : R.card < Fintype.card I) (hc : C.card < Fintype.card I)
    (hs : SchurIndependent (border H R C))
    (ht : SchurIndependent (border H.transpose C R)) : ¬Ambiguous H R C := by
  let : Nonempty {i // i ∉ R} := by
    obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card (by simpa using hr : R.card < (univ : Finset I).card)
    exact ⟨i,hi.2⟩
  let : Nonempty {j // j ∉ C} := by
    obtain ⟨j,hj⟩ := exists_mem_notMem_of_card_lt_card (by simpa using hc : C.card < (univ : Finset I).card)
    exact ⟨j,hj.2⟩
  exact unique_of_borders hh hrc
    (schur_only_original_lines _ (fun i j => hh.2.1 i j) hs)
    (schur_only_original_lines _ (fun i j => hh.2.1 j i) ht)

end WholeLines
