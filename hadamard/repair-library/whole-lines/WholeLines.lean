import ButsonTowers.ScalarFrame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

open scoped BigOperators
open Finset Matrix

namespace WholeLines

section Borders

variable {R C S T : Type*} [Fintype R] [Fintype C] [Fintype S] [Fintype T]

theorem row_space_from_gram (B : Matrix R C ℚ) :
    LinearMap.range (B.transpose * B).mulVecLin = LinearMap.range B.transpose.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact LinearMap.map_le_range
  · rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin,
      Matrix.rank_transpose_mul_self, Matrix.rank_transpose]

theorem equal_border_spaces {B B' : Matrix R C ℚ} (h : B.transpose * B = B'.transpose * B') :
    LinearMap.range B.transpose.mulVecLin = LinearMap.range B'.transpose.mulVecLin := by
  rw [← row_space_from_gram, ← row_space_from_gram, h]

theorem border_gram_from_rectangle (A : Matrix S C ℚ) (B : Matrix R C ℚ)
    (X : Matrix S T ℚ) (D : Matrix R T ℚ) [DecidableEq C] (n : ℚ)
    (h : ((Matrix.fromBlocks A X B D).transpose * Matrix.fromBlocks A X B D).toBlocks₁₁ =
      n • (1 : Matrix C C ℚ)) :
    B.transpose * B = n • (1 : Matrix C C ℚ) - A.transpose * A := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁] at h
  exact eq_sub_of_add_eq (by simpa [add_comm] using h)

theorem corner_forced (A : Matrix S C ℚ) (X : Matrix S T ℚ) (B : Matrix R C ℚ)
    (D D' : Matrix R T ℚ) (hX : Function.Injective X.mulVecLin)
    (h : A * B.transpose + X * D.transpose = 0)
    (h' : A * B.transpose + X * D'.transpose = 0) :
    D = D' := by
  have hm : X * D.transpose = X * D'.transpose :=
    add_left_cancel (h.trans h'.symm)
  have ht : D.transpose = D'.transpose := by
    ext j i
    have he := congrArg (fun Z => fun k => Z k i) hm
    have hv : X.mulVecLin (fun k => D.transpose k i) =
        X.mulVecLin (fun k => D'.transpose k i) := by
      funext k
      change (∑ j, X k j * D i j) = ∑ j, X k j * D' i j
      exact congrFun he k
    exact congrFun (hX hv) j
  exact Matrix.transpose_injective ht

end Borders

section PairProducts

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev order (I : Type*) [Fintype I] : ℚ := Fintype.card I

def pairProduct (H : Matrix I I ℚ) (a b j : I) := H a j * H b j

def correlation (H : Matrix I I ℚ) (a b c d : I) : ℚ :=
  (∑ j, pairProduct H a b j * pairProduct H c d j) / order I

variable {H : Matrix I I ℚ}

theorem entry_square (h : ButsonTowers.IsHadamard H) (i j : I) :
    H i j * H i j = 1 := by
  rcases h.2.1 i j with e | e <;> rw [e] <;> norm_num

theorem row_dot (h : ButsonTowers.IsHadamard H) (i k : I) :
    (∑ j, H i j * H k j) = if i = k then order I else 0 := by
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun M : Matrix I I ℚ => M i k) h.2.2

theorem col_dot (h : ButsonTowers.IsHadamard H) (j l : I) :
    (∑ k, H k j * H k l) = if j = l then order I else 0 := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  have hr : H * ((order I)⁻¹ • H.transpose) = 1 := by
    rw [Matrix.mul_smul, h.2.2, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have hc := mul_eq_one_comm.mp hr
  rw [Matrix.smul_mul] at hc
  have hg : H.transpose * H = order I • (1 : Matrix I I ℚ) := by
    calc
      H.transpose * H = order I • ((order I)⁻¹ • (H.transpose * H)) := by
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = _ := by rw [hc]
  simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, mul_ite] using
    congrArg (fun M : Matrix I I ℚ => M j l) hg

theorem correlation_reverse (H : Matrix I I ℚ) (a b c d : I) :
    correlation H a b c d = correlation H c d a b := by
  simp [correlation, mul_comm]

theorem correlation_swap_right (H : Matrix I I ℚ) (a b c d : I) :
    correlation H a b c d = correlation H a b d c := by
  simp [correlation, pairProduct, mul_comm (H c _) (H d _)]

theorem correlation_star (h : ButsonTowers.IsHadamard H) (a b d : I) :
    correlation H a b a d = if b = d then 1 else 0 := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  unfold correlation
  have ht (j : I) : pairProduct H a b j * pairProduct H a d j = H b j * H d j := by
    calc
      _ = (H a j * H a j) * (H b j * H d j) := by unfold pairProduct; ring
      _ = _ := by rw [entry_square h, one_mul]
  simp_rw [ht, row_dot h]
  split_ifs <;> simp [hn]

theorem correlation_constant (h : ButsonTowers.IsHadamard H) (a b v : I) (hab : a ≠ b) :
    correlation H a b v v = 0 := by
  simp [correlation, pairProduct, entry_square h, row_dot h, hab]

private theorem star_columns (h : ButsonTowers.IsHadamard H) (v j l : I) :
    (∑ i, pairProduct H v i j * pairProduct H v i l) =
      if j = l then order I else 0 := by
  simp_rw [pairProduct, show ∀ i, H v j * H i j * (H v l * H i l) =
    (H v j * H v l) * (H i j * H i l) from fun i => by ring]
  rw [← mul_sum, col_dot h]
  split_ifs with he
  · subst l
    rw [entry_square h, one_mul]
  · simp

theorem star_resolution (h : ButsonTowers.IsHadamard H) (a b c d v : I) :
    (∑ i, correlation H a b v i * correlation H v i c d) = correlation H a b c d := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  unfold correlation
  simp_rw [div_mul_div_comm, ← sum_div, Finset.sum_mul_sum]
  rw [sum_comm]
  have he :
    (∑ j, ∑ i, ∑ l,
      (pairProduct H a b j * pairProduct H v i j) *
        (pairProduct H v i l * pairProduct H c d l)) =
        ∑ j, ∑ l, (pairProduct H a b j * pairProduct H c d l) *
          ∑ i, pairProduct H v i j * pairProduct H v i l := by
    apply sum_congr rfl
    intro j _
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [he]
  simp_rw [star_columns h, mul_ite, mul_zero]
  simp only [sum_ite_eq, mem_univ, ite_true]
  rw [← sum_mul]
  field_simp

theorem cross_star_orthogonality (h : ButsonTowers.IsHadamard H)
    (x y a b : I) (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    (∑ l ∈ univ.filter (fun l => l ≠ x ∧ l ≠ y),
      correlation H x a y l * correlation H y l x b) =
      if a = b then 1 else 0 := by
  rw [← correlation_star h x a b, ← star_resolution h x a x b y]
  apply sum_subset (filter_subset _ _)
  intro l _ hl
  have he : l = x ∨ l = y := by
    by_cases hx : l = x
    · exact Or.inl hx
    · exact Or.inr (by simpa [hx] using hl)
  rcases he with he | he
  · rw [he, correlation_swap_right H x a y x, correlation_star h x a y,
      ite_eq_right hya.symm, zero_mul]
  · rw [he, correlation_constant h x a y hxa, zero_mul]


variable [LinearOrder I]

def pairs (I : Type*) [Fintype I] [LinearOrder I] : Finset (I × I) :=
  univ.filter fun A => A.1 < A.2

theorem symmetric_pair_sum (f : I → I → ℚ) (hf : ∀ a b, f a b = f b a) :
    (∑ a, ∑ b, f a b) = (∑ a, f a a) + 2 * ∑ A ∈ pairs I, f A.1 A.2 := by
  have hdecompose : (∑ A : I × I, f A.1 A.2) =
      (∑ A : I × I, if A.1 = A.2 then f A.1 A.2 else 0) +
      (∑ A : I × I, if A.1 < A.2 then f A.1 A.2 else 0) +
      (∑ A : I × I, if A.2 < A.1 then f A.1 A.2 else 0) := by
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro A _
    rcases lt_trichotomy A.1 A.2 with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · simp [h]
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  have hswap : (∑ A : I × I, if A.2 < A.1 then f A.1 A.2 else 0) =
      ∑ A : I × I, if A.1 < A.2 then f A.1 A.2 else 0 := by
    calc
      _ = ∑ A : I × I, if A.1 < A.2 then f A.2 A.1 else 0 :=
        ((Equiv.prodComm I I).sum_comp (fun A : I × I =>
          if A.2 < A.1 then f A.1 A.2 else 0)).symm
      _ = _ := by simp only [hf _ _]
  rw [hswap, ← sum_filter, ← sum_filter] at hdecompose
  rw [← Fintype.sum_prod_type (f := fun A : I × I => f A.1 A.2), hdecompose]
  have hd : (∑ A ∈ (univ : Finset (I × I)).filter (fun A => A.1 = A.2),
      f A.1 A.2) = ∑ a, f a a := by
    rw [sum_filter]
    simp [Fintype.sum_prod_type]
  rw [hd, pairs, two_mul]
  ring

theorem full_pair_frame (h : ButsonTowers.IsHadamard H) (a b c d : I) (hab : a ≠ b) :
    (∑ A ∈ pairs I, correlation H a b A.1 A.2 * correlation H A.1 A.2 c d) =
      (order I / 2) * correlation H a b c d := by
  let f (v i : I) := correlation H a b v i * correlation H v i c d
  have hf (v i : I) : f v i = f i v := by
    dsimp [f]
    rw [correlation_swap_right H a b v i,
      correlation_reverse H v i c d, correlation_swap_right H c d v i,
      correlation_reverse H c d i v]
  have hdiag (v : I) : f v v = 0 := by simp [f, correlation_constant h a b v hab]
  have hsum (v : I) : ∑ i, f v i = correlation H a b c d :=
    star_resolution h a b c d v
  have hh := symmetric_pair_sum f hf
  simp [hsum, hdiag] at hh
  change (∑ A ∈ pairs I, f A.1 A.2) = _
  linarith

end PairProducts

section Schur

variable {I J : Type*} [Fintype I] [LinearOrder I]

def SchurIndependent (B : Matrix I J ℚ) : Prop :=
  ∀ (d : ℚ) (w : I × I → ℚ),
    (∀ j, d + ∑ A ∈ pairs I, w A * (B A.1 j * B A.2 j) = 0) →
      d = 0 ∧ ∀ A ∈ pairs I, w A = 0

theorem schur_sign_combination (B : Matrix I J ℚ) [Nonempty J]
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hSchur : SchurIndependent B) (x : I → ℚ)
    (hx : ∀ j, (∑ i, x i * B i j) = 1 ∨ (∑ i, x i * B i j) = -1) :
    ∃ i, (x i = 1 ∨ x i = -1) ∧ ∀ k, k ≠ i → x k = 0 := by
  let w (A : I × I) := 2 * (x A.1 * x A.2)
  have he j : (∑ i, (x i)^2) - 1 +
      ∑ A ∈ pairs I, w A * (B A.1 j * B A.2 j) = 0 := by
    let f (a b : I) := (x a * B a j) * (x b * B b j)
    have hf (a b : I) : f a b = f b a := by dsimp [f]; ring
    have hsum := symmetric_pair_sum f hf
    have hleft : ∑ a, ∑ b, f a b = 1 := by
      dsimp [f]
      simp_rw [← mul_sum, ← sum_mul]
      rcases hx j with h | h <;> norm_num [h]
    have hdiag (a : I) : f a a = (x a)^2 := by
      rcases hB a j with h | h <;> simp only [f,h] <;> ring
    have hterm (A : I × I) : w A * (B A.1 j * B A.2 j) = 2 * f A.1 A.2 := by
      dsimp [w,f]
      ring
    simp_rw [hleft, hdiag] at hsum
    simp_rw [hterm, ← mul_sum]
    linarith
  obtain ⟨h1, hw⟩ := hSchur _ w he
  have hnz : ∃ i, x i ≠ 0 := by
    by_contra! hz
    simp [hz] at h1
  obtain ⟨i, hi⟩ := hnz
  have hzero (k : I) (hk : k ≠ i) : x k = 0 := by
    rcases lt_or_gt_of_ne hk with h | h
    · have hv := hw (k,i) (by simp [pairs,h])
      have hg : x k * x i = 0 := by dsimp [w] at hv; linarith
      exact (mul_eq_zero.mp hg).resolve_right hi
    · have hv := hw (i,k) (by simp [pairs,h])
      have hg : x i * x k = 0 := by dsimp [w] at hv; linarith
      exact (mul_eq_zero.mp hg).resolve_left hi
  have hsq : (x i)^2 = 1 := by
    rw [sum_eq_single i (fun k _ hk => by simp [hzero k hk]) (by simp)] at h1
    linarith
  have hfactor : (x i - 1) * (x i + 1) = 0 := by nlinarith
  exact ⟨i, by rcases mul_eq_zero.mp hfactor with e | e <;> simp_all, hzero⟩

end Schur

section CriticalEstimates

theorem row_remainder_sq {J : Type*} (S : Finset J) (q : J → ℚ) (m : ℚ)
    (hq : ∀ j ∈ S, 0 ≤ q j ∧ q j ≤ m) (hm : 0 ≤ m ∧ m ≤ ∑ j ∈ S, q j) :
    ((∑ j ∈ S, q j) - m)^2 ≤ (∑ j ∈ S, q j)^2 - ∑ j ∈ S, (q j)^2 := by
  have hsq : ∑ j ∈ S, (q j)^2 ≤ m * ∑ j ∈ S, q j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    nlinarith [mul_nonneg (hq j hj).1 (sub_nonneg.mpr (hq j hj).2)]
  nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hm.2)]

variable {I : Type*} [Fintype I] [DecidableEq I]

def cycle (M : Matrix I I ℚ) (a b c d : I) :=
  M a c * M b c * M a d * M b d

theorem overlap_cycle_sum (M : Matrix I I ℚ)
    (hrow : ∀ a b, (∑ c, M a c * M b c) = if a = b then 1 else 0)
    (hcol : ∀ c d, (∑ a, M a c * M a d) = if c = d then 1 else 0) :
    (∑ a, ∑ b, ∑ c, ∑ d, if a ≠ b ∧ c ≠ d then cycle M a b c d else 0) =
      (∑ a, ∑ c, (M a c)^4) - order I := by
  have hrows (a b : I) : ∑ c, ∑ d, cycle M a b c d = if a = b then 1 else 0 := by
    have hz (c d : I) : cycle M a b c d = (M a c * M b c) * (M a d * M b d) := by
      unfold cycle
      ring
    simp_rw [hz, ← mul_sum, ← sum_mul, hrow]
    split_ifs <;> norm_num
  have hcols (c d : I) : ∑ a, ∑ b, cycle M a b c d = if c = d then 1 else 0 := by
    have hz (a b : I) : cycle M a b c d = (M a c * M a d) * (M b c * M b d) := by
      unfold cycle
      ring
    simp_rw [hz, ← mul_sum, ← sum_mul, hcol]
    split_ifs <;> norm_num
  have hsplit (a b c d : I) :
      (if a ≠ b ∧ c ≠ d then cycle M a b c d else 0) = cycle M a b c d -
        (if a = b then cycle M a a c d else 0) -
        (if c = d then cycle M a b c c else 0) +
        (if a = b ∧ c = d then cycle M a a c c else 0) := by
    by_cases h : a = b <;> by_cases h' : c = d <;> simp [h,h']
  have h1 : (∑ a, ∑ b, ∑ c, ∑ d, cycle M a b c d) = order I := by
    simp [hrows]
  have h2 : (∑ a, ∑ b, ∑ c, ∑ d, if a = b then cycle M a a c d else 0) =
      order I := by
    apply Eq.trans _ (show (∑ a : I, (1 : ℚ)) = order I by simp)
    apply sum_congr rfl
    intro a _
    rw [show (∑ b, ∑ c, ∑ d, if a = b then cycle M a a c d else 0) =
      ∑ b, if a = b then (∑ c, ∑ d, cycle M a a c d) else 0 by
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp]
    simp [hrows]
  have h3 : (∑ a, ∑ b, ∑ c, ∑ d, if c = d then cycle M a b c c else 0) =
      order I := by
    simp only [sum_ite_eq, mem_univ, ite_true]
    have he : (∑ a, ∑ b, ∑ c, cycle M a b c c) =
        ∑ a, ∑ c, ∑ b, cycle M a b c c := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [he, sum_comm]
    simp [hcols]
  have h4 : (∑ a, ∑ b, ∑ c, ∑ d, if a = b ∧ c = d then cycle M a a c c else 0) =
      ∑ a, ∑ c, (M a c)^4 := by
    have hh (a b c : I) : (∑ d, if a = b ∧ c = d then cycle M a a c c else 0) =
        if a = b then cycle M a a c c else 0 := by
      by_cases he : a = b <;> simp [he]
    simp_rw [hh]
    apply sum_congr rfl
    intro a _
    rw [show (∑ b, ∑ c, if a = b then cycle M a a c c else 0) =
      ∑ b, if a = b then (∑ c, cycle M a a c c) else 0 by
      apply sum_congr rfl
      intro b _
      split_ifs <;> simp]
    simp only [sum_ite_eq, mem_univ, ite_true]
    apply sum_congr rfl
    intro c _
    unfold cycle
    ring
  simp_rw [hsplit, sum_add_distrib, sum_sub_distrib, h1, h2, h3, h4]
  ring

theorem four_even_signs (v : Fin 4 → ℚ)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hprod : ∏ i, v i = 1) :
    (∑ i, v i) = -4 ∨ (∑ i, v i) = 0 ∨ (∑ i, v i) = 4 := by
  simp only [Fin.prod_univ_four] at hprod
  simp only [Fin.sum_univ_four]
  rcases hv 0 with h0 | h0 <;> rcases hv 1 with h1 | h1 <;>
    rcases hv 2 with h2 | h2 <;> rcases hv 3 with h3 | h3 <;>
    norm_num [h0,h1,h2,h3] at hprod
  all_goals norm_num [h0,h1,h2,h3]

theorem surviving_minority_obstructs (v x : Fin 4 → ℚ) (tail : ℚ)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hprod : ∏ i, v i = 1)
    (hx : ∀ i, |x i - v i / 2| ≤ 1 / 16) (ht : |tail| ≤ 1 / 8) :
    (∑ i, x i) + tail ≠ 1 ∧ (∑ i, x i) + tail ≠ -1 := by
  have hsum : |(∑ i, x i) - (∑ i, v i) / 2| ≤ 1 / 4 := by
    rw [sum_div, ← sum_sub_distrib]
    calc
      _ ≤ ∑ i, |x i - v i / 2| := abs_sum_le_sum_abs ..
      _ ≤ ∑ _i : Fin 4, (1 : ℚ) / 16 := sum_le_sum fun i _ => hx i
      _ = _ := by norm_num
  have hxb := abs_le.mp hsum
  have htb := abs_le.mp ht
  rcases four_even_signs v hv hprod with h | h | h <;> constructor <;> intro hz <;>
    linarith [hxb.1,hxb.2,htb.1,htb.2]

theorem avoidance_error_telescope (prob avoid err : ℕ → ℝ) (h₀ : avoid 0 = 1)
    (hp : ∀ j, 0 ≤ prob j ∧ prob j ≤ 1)
    (hstep : ∀ j, |avoid (j+1) - (1 - prob j) * avoid j| ≤ err j) (m : ℕ) :
    |avoid m - ∏ j ∈ range m, (1 - prob j)| ≤ ∑ j ∈ range m, err j := by
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    rw [prod_range_succ, sum_range_succ]
    let P := ∏ j ∈ range m, (1 - prob j)
    let p := 1 - prob m
    have hp' : 0 ≤ p ∧ p ≤ 1 := by dsimp [p]; constructor <;> linarith [(hp m).1,(hp m).2]
    change |avoid (m+1) - P*p| ≤ _
    calc
      _ = |(avoid (m+1) - p*avoid m) + p*(avoid m - P)| := by
        congr 1
        ring
      _ ≤ |avoid (m+1) - p*avoid m| + |p*(avoid m - P)| := abs_add_le ..
      _ ≤ err m + ∑ j ∈ range m, err j := by
        rw [abs_mul, abs_of_nonneg hp'.1]
        have hm := hstep m
        have hmul := mul_le_mul_of_nonneg_right hp'.2 (abs_nonneg (avoid m - P))
        simp only [one_mul] at hmul
        linarith
      _ = _ := by ring

end CriticalEstimates

section FiniteBounds

variable {I J : Type*} [Fintype I]

theorem no_kernel_of_frobenius (W : Matrix I I ℚ)
    (hW : ∑ a, ∑ b, (W a b)^2 < 1) (x : I → ℚ)
    (h : ∀ a, x a + ∑ b, W a b * x b = 0) : x = 0 := by
  let t := ∑ b, (x b)^2
  have ht : 0 ≤ t := sum_nonneg fun b _ => sq_nonneg (x b)
  have hpoint (a : I) : (x a)^2 ≤ (∑ b, (W a b)^2) * t := by
    have hu : x a = -(∑ b, W a b * x b) := by linarith [h a]
    nth_rw 1 [hu]
    rw [neg_sq]
    exact sum_mul_sq_le_sq_mul_sq univ (W a) x
  have hsum := sum_le_sum fun a (_ : a ∈ (univ : Finset I)) => hpoint a
  rw [← sum_mul] at hsum
  change t ≤ (∑ a, ∑ b, (W a b)^2) * t at hsum
  have hz : t = 0 := by
    by_contra hh
    have hp : 0 < t := lt_of_le_of_ne ht (Ne.symm hh)
    have hb := mul_lt_mul_of_pos_right hW hp
    linarith
  funext a
  have ha : (x a)^2 ≤ t :=
    single_le_sum (fun b _ => sq_nonneg (x b)) (mem_univ a)
  simp only [Pi.zero_apply]
  nlinarith

theorem erased_coordinate_bound (B : Matrix I J ℚ) (C : Finset J)
    (hB : ∀ a j, B a j = 1 ∨ B a j = -1) (x : I → ℚ) :
    (∑ j ∈ C, (∑ a, B a j * x a)^2) ≤
      (C.card : ℚ) * order I * ∑ a, (x a)^2 := by
  calc
    _ ≤ ∑ _j ∈ C, order I * ∑ a, (x a)^2 := by
      apply sum_le_sum
      intro j _
      have hd (a : I) : (B a j)^2 = 1 := by
        rcases hB a j with e | e <;> norm_num [e]
      simpa [hd] using sum_mul_sq_le_sq_mul_sq univ (fun a => B a j) x
    _ = _ := by simp [mul_assoc]

variable [DecidableEq I]

theorem normalized_row_combo_dot {H : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H)
    (w : I → ℚ) (k : I) :
    (∑ j, (∑ a, w a * H a j) * H k j) / order I = w k := by
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, row_dot h, mul_ite, mul_zero]
  simp [hn]

theorem closed_partner_unique {H : Matrix I I ℚ} (h : ButsonTowers.IsHadamard H)
    (a b c d e : I) (s t : ℚ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hd : ∀ j, H d j = s * (H a j * H b j * H c j))
    (he : ∀ j, H e j = t * (H a j * H b j * H c j)) : d = e := by
  by_contra hne
  have hterm (j : I) : H d j * H e j = s*t := by
    rw [hd j, he j]
    calc
      _ = s * t * ((H a j * H a j) * (H b j * H b j) * (H c j * H c j)) := by ring
      _ = _ := by simp [entry_square h]
  have hn : order I ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h.1)
  have hdot := row_dot h d e
  simp only [hne, ite_false, hterm, sum_const, card_univ, nsmul_eq_mul] at hdot
  rcases hs with hS | hS <;> rcases ht with hT | hT <;> simp_all [hn]

end FiniteBounds

section Reconstruction

variable {I J : Type*} [Fintype I] [Fintype J]

def OnlyOriginalSignLines (B : Matrix I J ℚ) : Prop :=
  ∀ z ∈ LinearMap.range B.transpose.mulVecLin, (∀ j, z j = 1 ∨ z j = -1) →
    ∃ (i : I) (s : ℚ), (s = 1 ∨ s = -1) ∧ z = s • B.row i

theorem schur_only_original_lines [LinearOrder I] [Nonempty J]
    (B : Matrix I J ℚ) (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hSchur : SchurIndependent B) :
    OnlyOriginalSignLines B := by
  intro z hz hsign
  obtain ⟨x, hx⟩ := hz
  have he (j : J) : (∑ i, x i * B i j) = z j := by
    calc
      _ = ∑ i, B i j * x i := sum_congr rfl fun i _ => mul_comm _ _
      _ = _ := congrFun hx j
  obtain ⟨i, hi, hzero⟩ := schur_sign_combination B hB hSchur x
    (fun j => by rw [he]; exact hsign j)
  refine ⟨i, x i, hi, ?_⟩
  funext j
  rw [← he, sum_eq_single i (fun k _ hk => by simp [hzero k hk]) (by simp)]
  rfl

theorem borders_equivalent (B B' : Matrix I J ℚ)
    (hfull : LinearIndependent ℚ B.row) (hline : OnlyOriginalSignLines B)
    (hB' : ∀ i j, B' i j = 1 ∨ B' i j = -1)
    (hGram : B.transpose * B = B'.transpose * B') :
    ∃ p : Equiv.Perm I, ∃ s : I → ℚ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ∀ i, B'.row i = s i • B.row (p i) := by
  classical
  have hr : B'.rank = Fintype.card I := by
    rw [← Matrix.rank_transpose_mul_self B', ← hGram, Matrix.rank_transpose_mul_self]
    exact hfull.rank_matrix
  have hind : LinearIndependent ℚ B'.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, Matrix.finrank_span_range_row, hr]
  have hmem (i : I) : B'.row i ∈ LinearMap.range B.transpose.mulVecLin := by
    rw [equal_border_spaces hGram]
    refine ⟨fun a => if a = i then 1 else 0, ?_⟩
    funext j
    change (∑ a, B' a j * (if a = i then (1 : ℚ) else 0)) = B' i j
    simp [mul_ite]
  choose f s hs hh using fun i => hline (B'.row i) (hmem i) (hB' i)
  have hf : Function.Injective f := by
    intro a b hab
    by_contra hne
    have he : s b • B'.row a = s a • B'.row b := by
      rw [hh a, hh b, hab, smul_smul, smul_smul, mul_comm]
    have hs_mem : s b • B'.row a ∈ Submodule.span ℚ (B'.row '' (Set.univ \ {a})) := by
      rw [he]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨b, by simp [Ne.symm hne], rfl⟩
    have hsz := hind.eq_zero_of_smul_mem_span a (s b) hs_mem
    rcases hs b with hb | hb <;> rw [hb] at hsz <;> norm_num at hsz
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩, s, hs, hh⟩

end Reconstruction

section Balance

private theorem abs_near_half {a b c d e : ℚ}
    (hA : 0 < a) (hba : b ≤ a) (hca : c ≤ a) (hda : d ≤ a)
    (hb : 31/32*a ≤ b) (hc : 31/32*a ≤ c) (hd : 31/32*a ≤ d)
    (he : 0 ≤ e ∧ e ≤ a^2/32)
    (hn : |a^2+b^2+c^2+d^2+e-1| ≤ a^2/32) :
    7/16 ≤ a ∧ a ≤ 9/16 ∧ 7/16 ≤ b ∧ b ≤ 9/16 ∧
      7/16 ≤ c ∧ c ≤ 9/16 ∧ 7/16 ≤ d ∧ d ≤ 9/16 := by
  have hb₀ : 0 ≤ b := by linarith
  have hc₀ : 0 ≤ c := by linarith
  have hd₀ : 0 ≤ d := by linarith
  have hnorm := abs_le.mp hn
  have hba₂ := pow_le_pow_left₀ hb₀ hba 2
  have hca₂ := pow_le_pow_left₀ hc₀ hca 2
  have hda₂ := pow_le_pow_left₀ hd₀ hda 2
  have hb₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (31/32 : ℚ)*a) hb 2
  have hc₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (31/32 : ℚ)*a) hc 2
  have hd₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (31/32 : ℚ)*a) hd 2
  have hupper : a ≤ 9/16 := by
    by_contra! hlarge
    have hs := pow_le_pow_left₀ (by norm_num : 0 ≤ (9/16 : ℚ)) hlarge.le 2
    nlinarith [hnorm.2, he.1]
  have hlower : 15/32 ≤ a := by
    by_contra! hsmall
    have hs := pow_le_pow_left₀ hA.le hsmall.le 2
    nlinarith [hnorm.1, he.2]
  constructor
  · linarith
  exact ⟨hupper, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

theorem largest_pair_balances {a b c d e t : ℚ}
    (hb₀ : 0 < b) (hba : b ≤ a) (hcb : 0 ≤ c ∧ c ≤ b) (hdb : 0 ≤ d ∧ d ≤ b)
    (ht : |t| ≤ 1) (hpair : 31/32 * (a*b) ≤ |t| * (c*d))
    (he : 0 ≤ e ∧ e ≤ a^2/32)
    (hn : |a^2+b^2+c^2+d^2+e-1| ≤ a^2/32) :
    7/16 ≤ a ∧ a ≤ 9/16 ∧ 7/16 ≤ b ∧ b ≤ 9/16 ∧
      7/16 ≤ c ∧ c ≤ 9/16 ∧ 7/16 ≤ d ∧ d ≤ 9/16 := by
  have ha : 0 < a := hb₀.trans_le hba
  have hl : 31/32 * (a*b) ≤ c*d :=
    hpair.trans (by simpa using mul_le_mul_of_nonneg_right ht (mul_nonneg hcb.1 hdb.1))
  have hc : 31/32 * a ≤ c := by
    have hh := hl.trans (mul_le_mul_of_nonneg_left hdb.2 hcb.1)
    exact le_of_mul_le_mul_right (by linarith : (31/32 * a)*b ≤ c*b) hb₀
  have hd : 31/32 * a ≤ d := by
    have hh := hl.trans (mul_le_mul_of_nonneg_right hcb.2 hdb.1)
    exact le_of_mul_le_mul_right (by linarith : (31/32 * a)*b ≤ d*b) hb₀
  exact abs_near_half ha hba (hcb.2.trans hba) (hdb.2.trans hba)
    (hc.trans hcb.2) hc hd he hn

theorem pair_residual_bounds {a b c d t : ℚ} (ha : a*b ≠ 0)
    (h : |a*b + t*(c*d)| ≤ |a*b|/32) :
    31/32 * (|a| * |b|) ≤ |t| * (|c| * |d|) ∧ (a*b)*(t*(c*d)) < 0 := by
  let u := a*b
  let v := t*(c*d)
  have hl : |u| ≤ |u+v| + |v| := by
    simpa using abs_add_le (u+v) (-v)
  have hh : (31/32 : ℚ)*|u| ≤ |v| := by
    change |u+v| ≤ |u|/32 at h
    linarith
  constructor
  · simpa [u,v,abs_mul] using hh
  · change u*v < 0
    have hu : 0 < |u| := abs_pos.mpr ha
    have hv : |u+v| < |u| := by
      change |u+v| ≤ |u|/32 at h
      linarith
    rcases lt_or_gt_of_ne ha with h₁ | h₁
    · change u < 0 at h₁
      have he : 0 < v := by
        have hm := neg_le_abs (u+v)
        rw [abs_of_neg h₁] at hv
        linarith
      exact mul_neg_of_neg_of_pos h₁ he
    · change 0 < u at h₁
      have he : v < 0 := by
        have hm := le_abs_self (u+v)
        rw [abs_of_pos h₁] at hv
        linarith
      exact mul_neg_of_pos_of_neg h₁ he

end Balance

section PairGram

variable {I : Type*} [Fintype I] [LinearOrder I]

abbrev PairIndex (I : Type*) [Fintype I] [LinearOrder I] := {A // A ∈ pairs I}

def pairGram (H : Matrix I I ℚ) : Matrix (PairIndex I) (PairIndex I) ℚ :=
  fun A B => correlation H A.1.1 A.1.2 B.1.1 B.1.2

theorem pair_gram_square (H : Matrix I I ℚ) (h : ButsonTowers.IsHadamard H) :
    pairGram H * pairGram H = (order I / 2) • pairGram H := by
  ext A B
  change (∑ K : PairIndex I, correlation H A.1.1 A.1.2 K.1.1 K.1.2 *
      correlation H K.1.1 K.1.2 B.1.1 B.1.2) =
      (order I / 2) * correlation H A.1.1 A.1.2 B.1.1 B.1.2
  have hA : A.1.1 < A.1.2 := (mem_filter.mp A.2).2
  let f (K : I × I) := correlation H A.1.1 A.1.2 K.1 K.2 *
      correlation H K.1 K.2 B.1.1 B.1.2
  change (∑ K : PairIndex I, f K.1) = _
  calc
    _ = ∑ K ∈ pairs I, f K := Finset.sum_coe_sort _ _
    _ = _ := full_pair_frame h _ _ _ _ (ne_of_lt hA)

theorem centered_pair_gram_square (H : Matrix I I ℚ) (h : ButsonTowers.IsHadamard H) :
    let W := pairGram H - 1
    W * W = (order I / 2 - 2) • W + (order I / 2 - 1) • (1 : Matrix (PairIndex I) _ ℚ) := by
  dsimp only
  rw [sub_mul, mul_sub, mul_one, one_mul, pair_gram_square H h]
  rw [smul_sub, sub_smul, sub_smul]
  module

end PairGram

section Minority

theorem positive_product_obstructs (y : Fin 4 → ℚ) (tail : ℚ)
    (hy : ∀ i, 7/16 ≤ |y i| ∧ |y i| ≤ 9/16) (hprod : 0 < ∏ i, y i)
    (htail : |tail| ≤ 1/8) :
    (∑ i, y i) + tail ≠ 1 ∧ (∑ i, y i) + tail ≠ -1 := by
  let v (i : Fin 4) : ℚ := if 0 ≤ y i then 1 else -1
  have hv (i : Fin 4) : v i = 1 ∨ v i = -1 := by dsimp [v]; split_ifs <;> simp
  have he (i : Fin 4) : y i = v i * |y i| := by
    by_cases h : 0 ≤ y i
    · simp [v, h, abs_of_nonneg h]
    · simp [v, h, abs_of_neg (lt_of_not_ge h)]
  have hps : (∏ i, v i) * (∏ i, |y i|) = ∏ i, y i := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact (he i).symm
  have hp : 0 < ∏ i, v i := by
    by_contra! hn
    have hn' := mul_nonpos_of_nonpos_of_nonneg hn
      (Finset.prod_nonneg fun i (_ : i ∈ (univ : Finset (Fin 4))) => abs_nonneg (y i))
    rw [hps] at hn'
    exact (not_le_of_gt hprod) hn'
  have hs : (∏ i, v i)*(∏ i, v i) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    rcases hv i with h | h <;> norm_num [h]
  have hq : ∏ i, v i = 1 := by
    have hh : ((∏ i, v i) - 1) * ((∏ i, v i) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with hx | hx <;> linarith
  apply surviving_minority_obstructs v y tail hv hq _ htail
  intro i
  obtain ⟨hl,hu⟩ := hy i
  by_cases h : 0 ≤ y i
  · rw [abs_of_nonneg h] at hl hu
    simpa [v, h, abs_le] using
      (show -(1/16 : ℚ) ≤ y i - 1/2 ∧ y i - 1/2 ≤ 1/16 from ⟨by linarith, by linarith⟩)
  · rw [abs_of_neg (lt_of_not_ge h)] at hl hu
    simpa [v, h, abs_le] using
      (show -(1/16 : ℚ) ≤ y i - (-1)/2 ∧ y i - (-1)/2 ≤ 1/16 from ⟨by linarith, by linarith⟩)

end Minority

theorem minority_residual_obstruction (x v : Fin 4 → ℚ) (t e tail : ℚ)
    (h0 : 0 < |x 1|) (h1 : |x 1| ≤ |x 0|)
    (h2 : |x 2| ≤ |x 1|) (h3 : |x 3| ≤ |x 1|) (ht : |t| ≤ 1)
    (hres : |x 0 * x 1 + t * (x 2 * x 3)| ≤ |x 0 * x 1| / 32)
    (he : 0 ≤ e ∧ e ≤ (|x 0|)^2/32)
    (hn : |(∑ i, (x i)^2) + e - 1| ≤ (|x 0|)^2/32)
    (hv : ∀ i, v i = 1 ∨ v i = -1) (hprod : (∏ i, v i)*t < 0)
    (htail : |tail| ≤ 1/8) :
    (∑ i, x i * v i) + tail ≠ 1 ∧ (∑ i, x i * v i) + tail ≠ -1 := by
  have hne : x 0 * x 1 ≠ 0 :=
    mul_ne_zero (abs_pos.mp (h0.trans_le h1)) (abs_pos.mp h0)
  obtain ⟨hpair, hneg⟩ := pair_residual_bounds hne hres
  have hn' : |(|x 0|)^2 + (|x 1|)^2 + (|x 2|)^2 + (|x 3|)^2 + e - 1|
      ≤ (|x 0|)^2/32 := by
    simpa [Fin.sum_univ_four, sq_abs] using hn
  obtain ⟨h0a,h0b,h1a,h1b,h2a,h2b,h3a,h3b⟩ :=
    largest_pair_balances h0 h1 ⟨abs_nonneg _,h2⟩ ⟨abs_nonneg _,h3⟩ ht hpair he hn'
  have hiz (i : Fin 4) : 7/16 ≤ |x i| ∧ |x i| ≤ 9/16 := by
    fin_cases i
    · exact ⟨h0a,h0b⟩
    · exact ⟨h1a,h1b⟩
    · exact ⟨h2a,h2b⟩
    · exact ⟨h3a,h3b⟩
  have hhneg : (∏ i, x i)*t < 0 := by
    rw [Fin.prod_univ_four]
    convert hneg using 1 <;> ring
  have hhpos : 0 < ((∏ i, x i) * (∏ i, v i)) * (t*t) := by
    convert mul_pos_of_neg_of_neg hhneg hprod using 1 <;> ring
  apply positive_product_obstructs (fun i => x i * v i) tail _ _ htail
  · intro i
    rcases hv i with hh | hh <;> simpa [hh] using hiz i
  · rw [prod_mul_distrib]
    by_contra! hc
    exact (not_le_of_gt hhpos) (mul_nonpos_of_nonpos_of_nonneg hc (mul_self_nonneg t))

end WholeLines
