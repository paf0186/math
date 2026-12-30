/- Source: claude-review-four, Young/Review/MertensLite.lean. -/
import Mathlib

/-!
# A lower bound for `prod_{p < N} (1 - 1/p)^{-1}`

`prod_{p < N} (1 - 1/p)^{-1} >= e^{-1} log N`, from the Euler product of
`n^{-s}` at `s = 1 + 1/log N` over `N`-smooth numbers (Mathlib).
-/

open Finset Real
namespace Young.Review.Mertens

/-- `n ↦ n^{-s}` as a multiplicative map. -/
noncomputable def powHom (s : ℝ) (hs : s ≠ 0) : ℕ →* ℝ where
  toFun n := (n:ℝ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by push_cast; exact mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prod_lower (N : ℕ) (hN : 3 ≤ N) :
    exp (-1) * log N ≤ ∏ p ∈ N.primesBelow, (1 - 1/(p:ℝ))⁻¹ := by
  have N3 : (3:ℝ) ≤ N := by exact_mod_cast hN
  have lN : 0 < log (N:ℝ) := log_pos (by linarith)
  set s : ℝ := 1 + 1 / log N
  have s1 : 1 < s := by simp only [s]; have : 0 < 1 / log (N:ℝ) := by positivity
                        linarith
  set f := powHom s (by linarith)
  have hf : ∀ n : ℕ, f n = (n:ℝ) ^ (-s) := fun n => rfl
  have summ : Summable f := by
    show Summable (fun n : ℕ => (n:ℝ) ^ (-s))
    exact Real.summable_nat_rpow.mpr (by linarith)
  have euler := EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers summ N
  -- compare the products
  have cmp : ∏ p ∈ N.primesBelow, (1 - f p)⁻¹ ≤ ∏ p ∈ N.primesBelow, (1 - 1/(p:ℝ))⁻¹ := by
    refine prod_le_prod₀ (fun p hp => ?_) fun p hp => ?_
    · have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      rw [hf]
      have : (p:ℝ) ^ (-s) < 1 := rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      exact inv_nonneg.mpr (by linarith)
    · have p2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
      rw [hf]
      have h1 : (p:ℝ) ^ (-s) ≤ 1/(p:ℝ) := by
        rw [one_div, ← rpow_neg_one]
        exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : 0 < 1 - 1/(p:ℝ) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      exact inv_anti₀ h2 (by linarith)
  -- the smooth sum dominates the first N terms
  have low : ∑ m ∈ Ico 1 N, f m ≤ ∑' m : N.smoothNumbers, f m := by
    rw [_root_.tsum_subtype]
    have : ∑ m ∈ Ico 1 N, f m = ∑ m ∈ Ico 1 N, (N.smoothNumbers).indicator f m := by
      refine sum_congr rfl fun m hm => ?_
      have hs : m ∈ N.smoothNumbers := by
        obtain ⟨h1, h2⟩ := mem_Ico.mp hm
        rw [Nat.mem_smoothNumbers]
        refine ⟨by omega, fun p hp => ?_⟩
        exact lt_of_le_of_lt (Nat.le_of_mem_primeFactorsList hp) h2
      rw [Set.indicator_of_mem hs]
    rw [this]
    refine Summable.sum_le_tsum _ (fun m _ => ?_) (summ.indicator _)
    by_cases hm : m ∈ N.smoothNumbers
    · rw [Set.indicator_of_mem hm, hf]; positivity
    · rw [Set.indicator_of_notMem hm]
  -- each term is at least e^{-1}/m
  have term : ∀ m ∈ Ico 1 N, exp (-1) * (1/(m:ℝ)) ≤ f m := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Ico.mp hm
    have m1 : (1:ℝ) ≤ m := by exact_mod_cast h1
    have mN : (m:ℝ) ≤ N := by exact_mod_cast h2.le
    rw [hf]
    have e : (m:ℝ) ^ (-s) = (1/(m:ℝ)) * (m:ℝ) ^ (-(1/log N)) := by
      rw [show -s = -1 + -(1/log (N:ℝ)) by simp [s]; ring, rpow_add (by linarith), rpow_neg_one]
      ring
    rw [e, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [rpow_def_of_pos (by linarith)]
    apply exp_le_exp.mpr
    have : log (m:ℝ) ≤ log N := log_le_log (by linarith) mN
    have : log (m:ℝ) * (1 / log N) ≤ 1 := by
      rw [mul_one_div, div_le_one lN]; exact this
    linarith
  have harm : log (N:ℝ) ≤ ∑ m ∈ Ico 1 N, 1/(m:ℝ) := by
    have := log_add_one_le_harmonic (N-1)
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at this
    have e : ∑ i ∈ Icc 1 (N-1), ((i:ℝ))⁻¹ = ∑ m ∈ Ico 1 N, 1/(m:ℝ) := by
      rw [show Icc 1 (N-1) = Ico 1 N by ext x; simp only [mem_Icc, mem_Ico]; omega]
      exact sum_congr rfl fun i _ => by rw [one_div]
    linarith
  calc exp (-1) * log N ≤ exp (-1) * ∑ m ∈ Ico 1 N, 1/(m:ℝ) :=
        mul_le_mul_of_nonneg_left harm (exp_pos _).le
    _ = ∑ m ∈ Ico 1 N, exp (-1) * (1/(m:ℝ)) := mul_sum ..
    _ ≤ ∑ m ∈ Ico 1 N, f m := sum_le_sum term
    _ ≤ _ := low
    _ = ∏ p ∈ N.primesBelow, (1 - f p)⁻¹ := euler.symm
    _ ≤ _ := cmp

end Young.Review.Mertens
