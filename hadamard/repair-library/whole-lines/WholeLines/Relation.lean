import WholeLines.Conditions
import WholeLines.DoubleMass

/-! The coefficient vector of a squared sign combination satisfies the
Gram equations up to an error supported on erased coordinates. -/
open Finset Matrix
noncomputable section
namespace WholeLines

variable {I : Type*} [Fintype I] [LinearOrder I] {H : Matrix I I ℚ} {R C : Finset I}

def offset (x : I → ℚ) := ((∑ i, x i^2) - 1) / 2

def squareError (H : Matrix I I ℚ) (R : Finset I) (x : I → ℚ) (j : I) :=
  offset x + ∑ A ∈ sampledPairs R, pairCoeff x A * pairProduct H A.val.1 A.val.2 j

def rowError (H : Matrix I I ℚ) (R : Finset I) (x : I → ℚ) (A : PairIndex I) :=
  pairCoeff x A + ∑ B ∈ sampledPairs R, centeredGram H A B * pairCoeff x B

def erasedRatio (n r c : ℕ) : ℚ := c * (1 + (r.choose 2 : ℚ)) / n

theorem pair_coeff_zero {x : I → ℚ} (hx : ∀ i ∉ R, x i = 0)
    {A : PairIndex I} (ha : A ∉ sampledPairs R) : pairCoeff x A = 0 := by
  simp only [mem_sampled_pairs,pairLabels,insert_subset_iff,singleton_subset_iff] at ha
  by_cases h : A.val.1 ∈ R
  · simp [pairCoeff,hx _ (fun he => ha ⟨h,he⟩)]
  · simp [pairCoeff,hx _ h]

theorem square_error_zero (hh : ButsonTowers.IsHadamard H)
    {x : I → ℚ} (hx : ∀ i ∉ R, x i = 0) {j : I}
    (hj : (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1) :
    squareError H R x j = 0 := by
  let f (i k : I) := (x i * H i j) * (x k * H k j)
  have h := symmetric_pair_sum f (fun _ _ => mul_comm _ _)
  have hl : (∑ i, ∑ k, f i k) = 1 := by
    simp only [f,← mul_sum,← sum_mul]
    rcases hj with e|e <;> norm_num [e]
  have hd (i : I) : f i i = x i^2 := by
    rcases hh.2.1 i j with e|e <;> simp [f,e,sq]
  rw [hl] at h
  simp_rw [hd] at h
  have hs : (∑ A ∈ sampledPairs R, pairCoeff x A * pairProduct H A.val.1 A.val.2 j) =
      ∑ A ∈ pairs I, f A.1 A.2 := by
    rw [sum_subtype (pairs I) (p := (· ∈ pairs I)) (by simp) (fun A => f A.1 A.2)]
    calc
      _ = ∑ A : PairIndex I, pairCoeff x A * pairProduct H A.val.1 A.val.2 j :=
        sum_subset (subset_univ _) fun A _ ha => by rw [pair_coeff_zero hx ha,zero_mul]
      _ = _ := sum_congr rfl fun A _ => by unfold pairCoeff pairProduct f; ring
  unfold squareError offset
  rw [hs]
  linarith

theorem square_error_mean (hh : ButsonTowers.IsHadamard H) (R : Finset I) (x : I → ℚ) :
    (∑ j, squareError H R x j) = order I * offset x := by
  have hz (A : PairIndex I) : (∑ j, pairProduct H A.val.1 A.val.2 j) = 0 := by
    simp [pairProduct,row_dot hh,(pair_order A).ne]
  unfold squareError
  rw [sum_add_distrib,sum_comm]
  simp [← mul_sum,hz]

theorem square_error_dot (hh : ButsonTowers.IsHadamard H) (x : I → ℚ)
    {A : PairIndex I} (ha : A ∈ sampledPairs R) :
    (∑ j, pairProduct H A.val.1 A.val.2 j * squareError H R x j) =
      order I * rowError H R x A := by
  let u (B : PairIndex I) (j : I) := pairProduct H B.val.1 B.val.2 j
  have hz : (∑ j, u A j) = 0 := by simp [u,pairProduct,row_dot hh,(pair_order A).ne]
  have hn : order I ≠ 0 := by exact_mod_cast hh.1.ne'
  have he (B : PairIndex I) :
      (∑ j, u A j * (pairCoeff x B * u B j)) =
        order I * ((if A = B then pairCoeff x B else 0) + centeredGram H A B * pairCoeff x B) := by
    simp_rw [show ∀ j, u A j * (pairCoeff x B * u B j) =
        u A j * u B j * pairCoeff x B from fun j => by ring]
    rw [← sum_mul, centeredGram, Matrix.sub_apply, Matrix.one_apply, pairGram, correlation]
    unfold u
    split <;> field_simp <;> ring
  change (∑ j, u A j * (offset x + ∑ B ∈ sampledPairs R, pairCoeff x B * u B j)) = _
  simp_rw [mul_add,sum_add_distrib, ← sum_mul,hz,zero_mul,zero_add,mul_sum]
  rw [sum_comm]
  simp [he, ← mul_sum,sum_add_distrib,ha,rowError]

theorem square_error_le (hh : ButsonTowers.IsHadamard H) (R : Finset I) (x : I → ℚ) (j : I) :
    (squareError H R x j)^2 ≤ 2*(1+(R.card.choose 2 : ℚ))*(offset x ^2 + pairEnergy R x) := by
  let u (A : PairIndex I) := pairProduct H A.val.1 A.val.2 j
  have hu (A : PairIndex I) : u A ^2 = 1 := by
    unfold u pairProduct
    rw [mul_pow,sq,sq,entry_square hh,entry_square hh,one_mul]
  have h := sum_mul_sq_le_sq_mul_sq (sampledPairs R) (pairCoeff x) u
  simp_rw [hu,sum_const,nsmul_eq_mul,mul_one,sampled_pairs_card] at h
  have hn : 0 ≤ pairEnergy R x := sum_nonneg fun _ _ => sq_nonneg _
  let s := ∑ A ∈ sampledPairs R, pairCoeff x A * u A
  change s^2 ≤ pairEnergy R x * (R.card.choose 2 : ℚ) at h
  change (offset x + s)^2 ≤ _
  nlinarith [sq_nonneg (offset x-s), mul_nonneg (Nat.cast_nonneg (R.card.choose 2) : (0:ℚ) ≤ _)
    (sq_nonneg (offset x))]

theorem error_projection (hh : ButsonTowers.IsHadamard H)
    {x : I → ℚ} (hx : ∀ i ∉ R, x i = 0)
    (hs : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1)
    (u : I → ℚ) (hu : ∀ j, u j ^ 2 = 1) :
    (∑ j, u j * squareError H R x j)^2 ≤
      C.card^2 * (2*(1+(R.card.choose 2 : ℚ))*(offset x ^2 + pairEnergy R x)) := by
  rw [← sum_subset (s₁ := C) (subset_univ _) (f := fun j => u j * squareError H R x j)
    (fun j _ hj => by rw [square_error_zero hh hx (hs j hj),mul_zero])]
  refine (sum_mul_sq_le_sq_mul_sq C u (squareError H R x)).trans ?_
  simp_rw [hu,sum_const,nsmul_eq_mul,mul_one,sq (C.card : ℚ),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [mul_assoc] using sum_le_sum (fun j (_ : j ∈ C) => square_error_le hh R x j)

theorem kernel_bound (hh : ButsonTowers.IsHadamard H)
    {x : I → ℚ} (hx : ∀ i ∉ R, x i = 0)
    (hs : ∀ j ∉ C, (∑ i, x i * H i j) = 1 ∨ (∑ i, x i * H i j) = -1)
    (he : erasedRatio (Fintype.card I) R.card C.card ≤ 1/2) :
    offset x ^ 2 + (∑ A ∈ sampledPairs R, (rowError H R x A)^2) ≤
      4 * (erasedRatio (Fintype.card I) R.card C.card)^2 * pairEnergy R x := by
  let n := order I
  let m := 1 + (R.card.choose 2 : ℚ)
  let e := erasedRatio (Fintype.card I) R.card C.card
  let T := offset x ^ 2 + pairEnergy R x
  let b := (C.card : ℚ)^2 * (2*m*T)
  have h0 : (n * offset x)^2 ≤ b := by
    have h := error_projection hh hx hs (fun _ => 1) (by simp)
    simp only [one_mul,square_error_mean hh] at h
    exact h
  have h1 (A : PairIndex I) (ha : A ∈ sampledPairs R) : (n * rowError H R x A)^2 ≤ b := by
    have h := error_projection hh hx hs (pairProduct H A.val.1 A.val.2) (by
      intro j
      unfold pairProduct
      rw [mul_pow,sq,sq,entry_square hh,entry_square hh,one_mul])
    rwa [square_error_dot hh x ha] at h
  have hn : 0 < n := by unfold n order; exact_mod_cast hh.1
  let w := ∑ A ∈ sampledPairs R, (rowError H R x A)^2
  have hw : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have hu : offset x ^ 2 + w ≤ 2*e^2*T := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
    have h := add_le_add h0 (sum_le_sum h1)
    simp only [mul_pow,← mul_sum,sum_const,nsmul_eq_mul,sampled_pairs_card] at h
    rw [mul_add]
    refine h.trans (le_of_eq ?_)
    change b + _ * b = n^2 * (2*((C.card:ℚ)*m/n)^2*T)
    unfold b m
    field_simp
  have he0 : 0 ≤ e := by unfold e erasedRatio; positivity
  have he2 : 2*e^2 ≤ 1/2 := by change e ≤ 1/2 at he; nlinarith
  unfold T at hu
  change offset x ^ 2 + w ≤ 4*e^2*pairEnergy R x
  nlinarith only [hu,hw,mul_le_mul_of_nonneg_right he2 (sq_nonneg (offset x))]

end WholeLines
