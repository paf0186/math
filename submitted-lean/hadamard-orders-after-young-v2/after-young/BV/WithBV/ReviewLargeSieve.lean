/- Source: claude-review-cutoff, Young/Analytic/ReviewLargeSieve.lean. -/
/- Copied unchanged from claude-review-cutoff, ~/young-work/review-cutoff/lean/ReviewLargeSieve.lean (2026-12-27 00:18). -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Chebyshev

/-!
# An additive large sieve with numerator N + O(Q² log Q) (claude-review-cutoff)

Mathlib only. For Farey fractions `a/q` (`q ≤ Q`, `(a,q) = 1`) and any
complex `c_0, …, c_{N-1}`,
  Σ_{q≤Q} Σ_a |Σ_k c_k e(k a/q)|² ≤ (N + 3 Q² (2 log₂ Q + 3)) Σ_k |c_k|².
Proof: duality, the Gram matrix with diagonal N and off-diagonal entries
bounded by 1/(2‖α_r − α_s‖), Schur's test, and dyadic row sums using the
spacing 1/Q² of Farey fractions (the argument of smaller-full.tex App. B-C).
-/

open Real Complex Finset

namespace ReviewLargeSieve

noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * x * I)

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [show (2 * π * x * I : ℂ) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_nat_mul (n : ℕ) (x : ℝ) : ee (n * x) = ee x ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [show (2 * π * (k : ℝ) * I : ℂ) = k * (2 * π * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Distance to the nearest integer. -/
noncomputable def dz (x : ℝ) : ℝ := |x - round x|

lemma dz_le_half (x : ℝ) : dz x ≤ 1 / 2 := abs_sub_round x

lemma dz_nonneg (x : ℝ) : 0 ≤ dz x := abs_nonneg _

lemma ee_sub_round (x : ℝ) : ee x = ee (x - round x) := by
  rw [show x = (x - round x) + ((round x : ℤ) : ℝ) by ring, ee_add, ee_int, mul_one]; ring_nf

/-- `|e(x) − 1| ≥ 4 ‖x‖`. -/
lemma norm_ee_sub_one (x : ℝ) : 4 * dz x ≤ ‖ee x - 1‖ := by
  rw [ee_sub_round]
  set y := x - round x with hy
  have hy2 : |y| ≤ 1 / 2 := abs_sub_round x
  -- |e(y) - 1|^2 = 2 - 2 cos(2πy) = 4 sin(πy)^2
  have key : ‖ee y - 1‖ = 2 * |Real.sin (π * y)| := by
    unfold ee
    rw [show (2 * π * y * I : ℂ) = I * ((2 * π * y : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * y / 2 = π * y by ring,
      Real.norm_eq_abs, abs_mul, abs_two]
  rw [key]
  -- Jordan: |sin(π y)| ≥ 2|y| for |y| ≤ 1/2
  have hj : 2 * |y| ≤ |Real.sin (π * y)| := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      have h1 : π * y ≤ π / 2 := by nlinarith [Real.pi_pos, abs_of_nonneg h ▸ hy2]
      have := Real.mul_le_sin (by positivity : 0 ≤ π * y) h1
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))]
      have hp : 2 / π * (π * y) = 2 * y := by field_simp
      linarith
    · rw [abs_of_nonpos h]
      have h1 : π * (-y) ≤ π / 2 := by nlinarith [Real.pi_pos, abs_of_nonpos h ▸ hy2]
      have := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ π * (-y)) h1
      rw [show π * y = -(π * (-y)) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))]
      have hp : 2 / π * (π * -y) = 2 * -y := by field_simp
      linarith
  unfold dz; rw [← hy]; linarith

/-- `|Σ_{n<N} e(nθ)| ≤ 1/(2‖θ‖)` when `θ ∉ ℤ`. -/
lemma geom_bound (N : ℕ) (θ : ℝ) (hθ : 0 < dz θ) :
    ‖∑ n ∈ range N, ee (n * θ)‖ ≤ 1 / (2 * dz θ) := by
  have h1 : ee θ ≠ 1 := by
    intro h
    have := norm_ee_sub_one θ
    rw [h, sub_self, norm_zero] at this; linarith
  simp only [ee_nat_mul]
  rw [geom_sum_eq h1]
  rw [norm_div]
  have hnum : ‖ee θ ^ N - 1‖ ≤ 2 := by
    calc ‖ee θ ^ N - 1‖ ≤ ‖ee θ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ee, one_pow, norm_one]; norm_num
  have hden := norm_ee_sub_one θ
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

open ComplexConjugate

lemma conj_ee (x : ℝ) : conj (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

lemma sq_norm_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
  rw [Complex.mul_conj']; norm_cast

/-- Gram bound with Schur's test, for arbitrary points with the row and
column sums of `1/(2‖α_r − α_s‖)` bounded by `K`. -/
theorem gram {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (N : ℕ) (K : ℝ)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → 0 < dz (α r - α s))
    (hrow : ∀ r ∈ R, ∑ s ∈ R.erase r, 1 / (2 * dz (α r - α s)) ≤ K)
    (hcol : ∀ s ∈ R, ∑ r ∈ R.erase s, 1 / (2 * dz (α r - α s)) ≤ K)
    (b : ι → ℂ) :
    ∑ n ∈ range N, ‖∑ r ∈ R, b r * ee (n * α r)‖ ^ 2 ≤ (N + K) * ∑ r ∈ R, ‖b r‖ ^ 2 := by
  set G : ι → ι → ℂ := fun r s => ∑ n ∈ range N, ee (n * (α r - α s))
  set g : ι → ι → ℝ := fun r s => 1 / (2 * dz (α r - α s))
  have hterm : ∀ (n : ℕ) (r s : ι), b r * ee (n * α r) * conj (b s * ee (n * α s))
      = b r * conj (b s) * ee (n * (α r - α s)) := by
    intro n r s
    rw [map_mul, conj_ee, show (n : ℝ) * (α r - α s) = n * α r + -(n * α s) by ring, ee_add]
    ring
  have cplx : ∑ n ∈ range N, (∑ r ∈ R, b r * ee (n * α r)) * conj (∑ s ∈ R, b s * ee (n * α s))
      = ∑ r ∈ R, ∑ s ∈ R, b r * conj (b s) * G r s := by
    have lhs : ∀ n : ℕ, (∑ r ∈ R, b r * ee (n * α r)) * conj (∑ s ∈ R, b s * ee (n * α s))
        = ∑ r ∈ R, ∑ s ∈ R, b r * conj (b s) * ee (n * (α r - α s)) := by
      intro n
      rw [map_sum, Finset.sum_mul_sum]
      apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _; exact hterm n r s
    rw [sum_congr rfl (fun n _ => lhs n)]
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro r _
    rw [Finset.sum_comm]
  have expand : ∑ n ∈ range N, ‖∑ r ∈ R, b r * ee (n * α r)‖ ^ 2
      = (∑ r ∈ R, ∑ s ∈ R, b r * conj (b s) * G r s).re := by
    simp only [sq_norm_eq_re, ← Complex.re_sum]
    rw [cplx]
  rw [expand]
  have hGdiag : ∀ r, ‖G r r‖ = N := by
    intro r; simp only [G, sub_self, mul_zero]; unfold ee; simp
  have hGoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → ‖G r s‖ ≤ g r s :=
    fun r hr s hs hne => geom_bound N _ (hsep r hr s hs hne)
  have step1 : (∑ r ∈ R, ∑ s ∈ R, b r * conj (b s) * G r s).re
      ≤ ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * ‖G r s‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (sum_le_sum fun r _ => (norm_sum_le _ _).trans ?_))
    apply le_of_eq; apply sum_congr rfl; intro s _
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have step2 : ∑ r ∈ R, ∑ s ∈ R, ‖b r‖ * ‖b s‖ * ‖G r s‖
      ≤ ∑ r ∈ R, (‖b r‖ ^ 2 * N + ∑ s ∈ R.erase r, (‖b r‖ ^ 2 / 2 + ‖b s‖ ^ 2 / 2) * g r s) := by
    apply sum_le_sum; intro r hr
    rw [← Finset.add_sum_erase R _ hr, hGdiag]
    have : ‖b r‖ * ‖b r‖ * (N : ℝ) = ‖b r‖ ^ 2 * N := by ring
    rw [this]
    gcongr with s hs
    · nlinarith [sq_nonneg (‖b r‖ - ‖b s‖)]
    · exact hGoff r hr s (Finset.mem_of_mem_erase hs) (Ne.symm (Finset.ne_of_mem_erase hs))
  have split : ∑ r ∈ R, (‖b r‖ ^ 2 * N + ∑ s ∈ R.erase r, (‖b r‖ ^ 2 / 2 + ‖b s‖ ^ 2 / 2) * g r s)
      = (∑ r ∈ R, ‖b r‖ ^ 2) * N + ∑ r ∈ R, ‖b r‖ ^ 2 / 2 * ∑ s ∈ R.erase r, g r s +
        ∑ r ∈ R, ∑ s ∈ R.erase r, ‖b s‖ ^ 2 / 2 * g r s := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro r _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro s _; ring
  have hA : ∑ r ∈ R, ‖b r‖ ^ 2 / 2 * ∑ s ∈ R.erase r, g r s ≤ ∑ r ∈ R, ‖b r‖ ^ 2 / 2 * K :=
    sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (by positivity)
  have swap : ∑ r ∈ R, ∑ s ∈ R.erase r, ‖b s‖ ^ 2 / 2 * g r s
      = ∑ s ∈ R, ‖b s‖ ^ 2 / 2 * ∑ r ∈ R.erase s, g r s := by
    simp only [Finset.mul_sum]
    have e1 : ∀ r ∈ R, ∑ s ∈ R.erase r, ‖b s‖ ^ 2 / 2 * g r s
        = ∑ s ∈ R, if s = r then 0 else ‖b s‖ ^ 2 / 2 * g r s := by
      intro r hr
      rw [← Finset.add_sum_erase R _ hr, if_pos rfl, zero_add]
      apply sum_congr rfl; intro s hs; rw [if_neg (Finset.ne_of_mem_erase hs)]
    have e2 : ∀ s ∈ R, ∑ r ∈ R.erase s, ‖b s‖ ^ 2 / 2 * g r s
        = ∑ r ∈ R, if s = r then 0 else ‖b s‖ ^ 2 / 2 * g r s := by
      intro s hs
      rw [← Finset.add_sum_erase R _ hs, if_pos rfl, zero_add]
      apply sum_congr rfl; intro r hr; rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hr))]
    rw [sum_congr rfl e1, sum_congr rfl e2, Finset.sum_comm]
  have hB : ∑ s ∈ R, ‖b s‖ ^ 2 / 2 * ∑ r ∈ R.erase s, g r s ≤ ∑ s ∈ R, ‖b s‖ ^ 2 / 2 * K :=
    sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hcol s hs) (by positivity)
  have fin : ∑ r ∈ R, ‖b r‖ ^ 2 / 2 * K + ∑ s ∈ R, ‖b s‖ ^ 2 / 2 * K = K * ∑ r ∈ R, ‖b r‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; apply sum_congr rfl; intro r _; ring
  have := step1.trans step2
  rw [split, swap] at this
  nlinarith [hA, hB, fin]

/-- Duality: the large sieve inequality from the Gram bound. -/
theorem large_sieve_of_gram {ι : Type*} [DecidableEq ι] (R : Finset ι) (α : ι → ℝ) (N : ℕ) (K : ℝ)
    (hK : 0 ≤ K)
    (hsep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → 0 < dz (α r - α s))
    (hrow : ∀ r ∈ R, ∑ s ∈ R.erase r, 1 / (2 * dz (α r - α s)) ≤ K)
    (hcol : ∀ s ∈ R, ∑ r ∈ R.erase s, 1 / (2 * dz (α r - α s)) ≤ K)
    (c : ℕ → ℂ) :
    ∑ r ∈ R, ‖∑ n ∈ range N, c n * ee (n * α r)‖ ^ 2 ≤ (N + K) * ∑ n ∈ range N, ‖c n‖ ^ 2 := by
  set S : ι → ℂ := fun r => ∑ n ∈ range N, c n * ee (n * α r)
  set V := ∑ r ∈ R, ‖S r‖ ^ 2
  set B : ℕ → ℂ := fun n => ∑ r ∈ R, conj (S r) * ee (n * α r)
  set C := ∑ n ∈ range N, ‖c n‖ ^ 2
  have hV : V = (∑ n ∈ range N, c n * B n).re := by
    simp only [V, sq_norm_eq_re, ← Complex.re_sum]
    congr 1
    simp only [B, S, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro r _
    apply sum_congr rfl; intro n _
    ring
  have hB := gram R α N K hsep hrow hcol (fun r => conj (S r))
  simp only [Complex.norm_conj] at hB
  have hcs : V ≤ Real.sqrt C * Real.sqrt (∑ n ∈ range N, ‖B n‖ ^ 2) := by
    rw [hV]
    calc (∑ n ∈ range N, c n * B n).re ≤ ‖∑ n ∈ range N, c n * B n‖ := Complex.re_le_norm _
      _ ≤ ∑ n ∈ range N, ‖c n‖ * ‖B n‖ := (norm_sum_le _ _).trans (by simp [norm_mul])
      _ ≤ Real.sqrt C * Real.sqrt (∑ n ∈ range N, ‖B n‖ ^ 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          apply Real.le_sqrt_of_sq_le
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have V0 : 0 ≤ V := by positivity
  have hV2 : V ^ 2 ≤ C * ((N + K) * V) := by
    have h1 : V ^ 2 ≤ (Real.sqrt C * Real.sqrt (∑ n ∈ range N, ‖B n‖ ^ 2)) ^ 2 :=
      pow_le_pow_left₀ V0 hcs 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hB (by positivity))
  rcases V0.lt_or_eq with hpos | hzero
  · have : V ≤ C * (N + K) := by nlinarith
    linarith
  · rw [← hzero]; positivity

/-! ## Spacing and row sums -/

lemma dz_le_abs_sub (x : ℝ) (z : ℤ) : dz x ≤ |x - z| := round_le x z

lemma dz_sub_int (x : ℝ) (z : ℤ) : dz (x - z) = dz x := by
  unfold dz
  rw [show x - z - round (x - (z : ℝ)) = x - round x by
    rw [round_sub_intCast]; push_cast; ring]

/-- A `δ`-separated set inside `(-t, t)` has at most `2t/δ + 1` points. -/
lemma sep_count {ι : Type*} (S : Finset ι) (y : ι → ℝ) (δ t : ℝ) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hin : ∀ s ∈ S, |y s| < t) (hsep : ∀ s ∈ S, ∀ u ∈ S, s ≠ u → δ ≤ |y s - y u|) :
    (S.card : ℝ) ≤ 2 * t / δ + 1 := by
  rcases S.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
  · rw [h]; simp only [card_empty, Nat.cast_zero]; positivity
  have t0 : 0 < t := lt_of_le_of_lt (abs_nonneg _) (hin s0 hs0)
  let f : ι → ℕ := fun s => ⌊(y s + t) / δ⌋₊
  have hmap : ∀ s ∈ S, f s ∈ range (⌊2 * t / δ⌋₊ + 1) := by
    intro s hs
    simp only [mem_range, f]
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_floor
    have := (abs_lt.mp (hin s hs)).2
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith
  have hinj : Set.InjOn f S := by
    intro s hs u hu hfe
    by_contra hne
    have h1 := hsep s hs u hu hne
    have l1 := (abs_lt.mp (hin s hs)).1
    have l2 := (abs_lt.mp (hin u hu)).1
    have a1 := Nat.floor_le (show 0 ≤ (y s + t) / δ by apply div_nonneg <;> linarith)
    have b1 := Nat.lt_floor_add_one ((y s + t) / δ)
    have a2 := Nat.floor_le (show 0 ≤ (y u + t) / δ by apply div_nonneg <;> linarith)
    have b2 := Nat.lt_floor_add_one ((y u + t) / δ)
    simp only [f] at hfe
    rw [hfe] at a1 b1
    have : |(y s + t) / δ - (y u + t) / δ| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ,
      show y s + t - (y u + t) = y s - y u by ring] at this
    linarith
  have := Finset.card_le_card_of_injOn f hmap hinj
  simp only [card_range] at this
  have h2 : ((⌊2 * t / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * t / δ + 1 := by
    push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * t / δ by positivity)]
  exact (Nat.cast_le.mpr this).trans h2

/-- Dyadic row sums: if the `β_s` are `δ`-separated modulo one and at
distance `≥ δ` from the integers, and `1/(2δ) < 2^I`, then
`Σ_s 1/(2‖β_s‖) ≤ 2.5 I/δ`. -/
lemma row_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (β : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (I : ℕ) (hI : 1 / (2 * δ) < 2 ^ I)
    (hlow : ∀ s ∈ S, δ ≤ dz (β s))
    (hsep : ∀ s ∈ S, ∀ u ∈ S, s ≠ u → δ ≤ dz (β s - β u)) :
    ∑ s ∈ S, 1 / (2 * dz (β s)) ≤ 2.5 * I / δ := by
  set y : ι → ℝ := fun s => β s - round (β s)
  have hy : ∀ s, |y s| = dz (β s) := fun s => rfl
  have ysep : ∀ s ∈ S, ∀ u ∈ S, s ≠ u → δ ≤ |y s - y u| := by
    intro s hs u hu hne
    have h := hsep s hs u hu hne
    have e : y s - y u = (β s - β u) - ((round (β s) - round (β u) : ℤ) : ℝ) := by
      simp only [y]; push_cast; ring
    rw [e]
    have h2 := dz_le_abs_sub ((β s - β u) - ((round (β s) - round (β u) : ℤ) : ℝ)) 0
    rw [dz_sub_int] at h2
    simp only [Int.cast_zero, sub_zero] at h2
    linarith
  set idx : ι → ℕ := fun s => Nat.log 2 ⌊dz (β s) / δ⌋₊
  have hidx : ∀ s ∈ S, idx s ∈ range I := by
    intro s hs
    simp only [mem_range, idx]
    have h1 : dz (β s) / δ ≤ 1 / (2 * δ) := by
      rw [div_le_div_iff₀ hδ (by positivity)]
      have := dz_le_half (β s); nlinarith
    have h2 : ⌊dz (β s) / δ⌋₊ < 2 ^ I := by
      have := Nat.floor_le (show 0 ≤ dz (β s) / δ by have := dz_nonneg (β s); positivity)
      have : (⌊dz (β s) / δ⌋₊ : ℝ) < 2 ^ I := by linarith
      exact_mod_cast this
    exact Nat.log_lt_of_lt_pow (by
      have : 1 ≤ dz (β s) / δ := by rw [le_div_iff₀ hδ]; linarith [hlow s hs]
      have : 1 ≤ ⌊dz (β s) / δ⌋₊ := Nat.le_floor (by exact_mod_cast this)
      omega) h2
  rw [← Finset.sum_fiberwise_of_maps_to hidx]
  have shell : ∀ i ∈ range I, ∑ s ∈ S.filter (fun s => idx s = i), 1 / (2 * dz (β s)) ≤ 2.5 / δ := by
    intro i _
    set F := S.filter (fun s => idx s = i)
    -- each member: 2^i δ ≤ dz < 2^(i+1) δ
    have mem : ∀ s ∈ F, (2 : ℝ) ^ i * δ ≤ dz (β s) ∧ dz (β s) < 2 ^ (i + 1) * δ := by
      intro s hs
      simp only [F, mem_filter] at hs
      obtain ⟨hs, hi⟩ := hs
      have h1 : 1 ≤ dz (β s) / δ := by rw [le_div_iff₀ hδ]; linarith [hlow s hs]
      have hn : 1 ≤ ⌊dz (β s) / δ⌋₊ := Nat.le_floor (by exact_mod_cast h1)
      have a := Nat.pow_log_le_self 2 (show ⌊dz (β s) / δ⌋₊ ≠ 0 by omega)
      have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊dz (β s) / δ⌋₊
      simp only [idx] at hi
      rw [hi] at a b
      have a' : ((2 ^ i : ℕ) : ℝ) ≤ ⌊dz (β s) / δ⌋₊ := by exact_mod_cast a
      have b' : ((⌊dz (β s) / δ⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by exact_mod_cast b
      push_cast at a' b'
      have f1 := Nat.floor_le (show 0 ≤ dz (β s) / δ by positivity)
      have f2 := Nat.lt_floor_add_one (dz (β s) / δ)
      constructor
      · rw [← le_div_iff₀ hδ]; linarith
      · rw [← div_lt_iff₀ hδ]; linarith
    have card : (F.card : ℝ) ≤ 5 * 2 ^ i := by
      have := sep_count F y δ (2 ^ (i + 1) * δ) hδ (by positivity)
        (fun s hs => by rw [hy]; exact (mem s hs).2)
        (fun s hs u hu hne => ysep s (mem_filter.mp hs).1 u (mem_filter.mp hu).1 hne)
      rw [show 2 * (2 ^ (i + 1) * δ) / δ = 4 * 2 ^ i by field_simp; ring] at this
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      linarith
    have each : ∀ s ∈ F, 1 / (2 * dz (β s)) ≤ 1 / (2 * (2 ^ i * δ)) := by
      intro s hs
      apply one_div_le_one_div_of_le (by positivity)
      linarith [(mem s hs).1]
    calc ∑ s ∈ F, 1 / (2 * dz (β s)) ≤ F.card * (1 / (2 * (2 ^ i * δ))) := by
          rw [← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ each
      _ ≤ 5 * 2 ^ i * (1 / (2 * (2 ^ i * δ))) := mul_le_mul_of_nonneg_right card (by positivity)
      _ = 2.5 / δ := by field_simp; ring
  calc ∑ i ∈ range I, ∑ s ∈ S.filter (fun s => idx s = i), 1 / (2 * dz (β s))
      ≤ ∑ i ∈ range I, 2.5 / δ := sum_le_sum shell
    _ = 2.5 * I / δ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

/-! ## Farey fractions -/

/-- Pairs `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a < q`, `(a, q) = 1`. -/
def farey (Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (range Q)).filter (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

noncomputable def fpt (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / p.1

lemma farey_eq {q a q' a' : ℕ} (hq : 0 < q) (hq' : 0 < q') (ha : Nat.Coprime a q)
    (ha' : Nat.Coprime a' q') (h : a * q' = a' * q) : q = q' ∧ a = a' := by
  have h1 : q ∣ a' * q := dvd_mul_left q a'
  rw [← h] at h1
  have hqq : q ∣ q' := (Nat.Coprime.symm ha).dvd_of_dvd_mul_left h1
  have h2 : q' ∣ a * q' := dvd_mul_left q' a
  rw [h] at h2
  have hqq' : q' ∣ q := (Nat.Coprime.symm ha').dvd_of_dvd_mul_left h2
  have e : q = q' := Nat.dvd_antisymm hqq hqq'
  subst e
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hq h⟩

/-- Distinct Farey points are `1/Q²` apart modulo one. -/
lemma farey_sep (Q : ℕ) (r s : ℕ × ℕ) (hr : r ∈ farey Q) (hs : s ∈ farey Q) (hne : r ≠ s) :
    1 / ((Q : ℝ) ^ 2) ≤ dz (fpt r - fpt s) := by
  obtain ⟨q, a⟩ := r
  obtain ⟨q', a'⟩ := s
  simp only [farey, mem_filter, mem_product, mem_Icc, mem_range] at hr hs
  obtain ⟨⟨⟨hq1, hqQ⟩, -⟩, haq, hcop⟩ := hr
  obtain ⟨⟨⟨hq1', hqQ'⟩, -⟩, haq', hcop'⟩ := hs
  simp only [fpt]
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have q0' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  set k := round ((a : ℝ) / q - a' / q')
  set m : ℤ := (a : ℤ) * q' - a' * q - k * q * q'
  have hm : (a : ℝ) / q - a' / q' - k = m / (q * q') := by
    simp only [m]; push_cast; field_simp
  have m0 : m ≠ 0 := by
    intro hm0
    -- then a/q - a'/q' = k is an integer; both in [0,1), so k = 0
    have hk : (a : ℝ) / q - a' / q' = k := by
      have h0 := hm; rw [hm0, Int.cast_zero, zero_div] at h0; linarith
    have l1 : (a : ℝ) / q < 1 := by rw [div_lt_one q0]; exact_mod_cast haq
    have l2 : (a' : ℝ) / q' < 1 := by rw [div_lt_one q0']; exact_mod_cast haq'
    have p1 : 0 ≤ (a : ℝ) / q := by positivity
    have p2 : 0 ≤ (a' : ℝ) / q' := by positivity
    have hk0 : k = 0 := by
      have h1 : (k : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < k := by linarith
      have : k < 1 := by exact_mod_cast h1
      have : -1 < k := by exact_mod_cast h2
      omega
    rw [hk0] at hk; simp at hk
    have : (a : ℝ) * q' = a' * q := by
      field_simp at hk; linarith
    have : a * q' = a' * q := by exact_mod_cast this
    obtain ⟨e1, e2⟩ := farey_eq hq1 hq1' hcop hcop' this
    exact hne (by rw [e1, e2])
  unfold dz
  rw [hm, abs_div, abs_of_pos (mul_pos q0 q0')]
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs m0
    exact_mod_cast this
  have hqq : (q : ℝ) * q' ≤ (Q : ℝ) ^ 2 := by
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have : (q' : ℝ) ≤ Q := by exact_mod_cast hqQ'
    nlinarith
  have Q0 : (0 : ℝ) < (Q : ℝ) ^ 2 := lt_of_lt_of_le (mul_pos q0 q0') hqq
  rw [div_le_div_iff₀ Q0 (mul_pos q0 q0')]
  nlinarith

/-- **Additive large sieve** over Farey fractions of order `Q`:
`Σ |Σ_{n<N} c_n e(n a/q)|² ≤ (N + 5 Q² (log₂ Q + 2)) Σ |c_n|²`. -/
theorem additive_large_sieve (N Q : ℕ) (hQ : 1 ≤ Q) (c : ℕ → ℂ) :
    ∑ p ∈ farey Q, ‖∑ n ∈ range N, c n * ee (n * fpt p)‖ ^ 2 ≤
      (N + 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 2)) * ∑ n ∈ range N, ‖c n‖ ^ 2 := by
  set δ : ℝ := 1 / (Q : ℝ) ^ 2
  have Q0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  set I := 2 * (Nat.log 2 Q + 1)
  have hI : 1 / (2 * δ) < 2 ^ I := by
    have hQl : Q < 2 ^ (Nat.log 2 Q + 1) := Nat.lt_pow_succ_log_self (by norm_num) Q
    have : (Q : ℝ) < 2 ^ (Nat.log 2 Q + 1) := by exact_mod_cast hQl
    have e : 1 / (2 * δ) = (Q : ℝ) ^ 2 / 2 := by simp only [δ]; field_simp
    rw [e, show I = 2 * (Nat.log 2 Q + 1) from rfl]
    have h2 : (Q : ℝ) ^ 2 < (2 ^ (Nat.log 2 Q + 1)) ^ 2 := pow_lt_pow_left₀ this Q0.le (by norm_num)
    have e2 : ((2 : ℝ) ^ (Nat.log 2 Q + 1)) ^ 2 = 2 ^ (2 * (Nat.log 2 Q + 1)) := by
      rw [← pow_mul, mul_comm]
    have : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := sq_nonneg _
    rw [e2] at h2; linarith
  have hK : 0 ≤ 2.5 * (I : ℝ) / δ := by positivity
  have sep := fun r hr s hs hne => farey_sep Q r s hr hs hne
  have key := large_sieve_of_gram (farey Q) fpt N (2.5 * I / δ) hK
    (fun r hr s hs hne => lt_of_lt_of_le hδ (sep r hr s hs hne))
    (fun r hr => row_sum ((farey Q).erase r) (fun s => fpt r - fpt s) δ hδ I hI
      (fun s hs => sep r hr s (mem_of_mem_erase hs) (Ne.symm (ne_of_mem_erase hs)))
      (fun s hs u hu hne => by
        have := sep u (mem_of_mem_erase hu) s (mem_of_mem_erase hs) (Ne.symm hne)
        show δ ≤ dz ((fpt r - fpt s) - (fpt r - fpt u))
        rw [show (fpt r - fpt s) - (fpt r - fpt u) = fpt u - fpt s by ring]; exact this))
    (fun s hs => row_sum ((farey Q).erase s) (fun r => fpt r - fpt s) δ hδ I hI
      (fun r hr => sep r (mem_of_mem_erase hr) s hs (ne_of_mem_erase hr))
      (fun r hr u hu hne => by
        have := sep r (mem_of_mem_erase hr) u (mem_of_mem_erase hu) hne
        show δ ≤ dz ((fpt r - fpt s) - (fpt u - fpt s))
        rw [show (fpt r - fpt s) - (fpt u - fpt s) = fpt r - fpt u by ring]; exact this))
    c
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : 2.5 * (I : ℝ) / δ = 5 * (Q : ℝ) ^ 2 * (Nat.log 2 Q + 1) := by
    simp only [δ, I]; push_cast; field_simp; ring
  rw [this]
  have : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := sq_nonneg _
  nlinarith

end ReviewLargeSieve

#print axioms ReviewLargeSieve.geom_bound
#print axioms ReviewLargeSieve.large_sieve_of_gram
#print axioms ReviewLargeSieve.row_sum
#print axioms ReviewLargeSieve.additive_large_sieve
