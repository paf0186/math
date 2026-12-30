/- Source: claude-lean-analytic, LinBasic.lean. -/
/-
Exponential sums for the LinearForms count p3 = p1 + 2 p2 + 2 with
p1 = p2 = 1 mod 4: the restricted sums `F a b`, the identity expressing them
through the unrestricted prime sum `S` at four shifts, periodicity and Parseval.
-/
import WithBV.Circle.VinogradovParseval

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

/-- Primes in `(a, b]` congruent to one modulo four. -/
def P1 (a b : ℕ) : Finset ℕ := (Ioc a b).filter fun p => p.Prime ∧ p % 4 = 1

/-- `F a b α = ∑_{p ∈ (a,b], p ≡ 1 (4)} log p e(p α)`. -/
def F (a b : ℕ) (α : ℝ) : ℂ := ∑ p ∈ P1 a b, (Real.log p : ℂ) * e ((p : ℝ) * α)

theorem e_nat_mul (j : ℕ) (x : ℝ) : e ((j : ℝ) * x) = e x ^ j := by
  induction j with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, e_add, ih, pow_succ]

theorem e_int_mul_period (k : ℤ) (x : ℝ) : e (x + k) = e x := by
  rw [e_add, e_intCast, mul_one]

/-- `∑_{j<4} e(j m / 4) = 4·[4 ∣ m]`. -/
theorem sum_roots_four (m : ℤ) :
    ∑ j ∈ range 4, e ((j : ℝ) * ((m : ℝ) / 4)) = if (4 : ℤ) ∣ m then 4 else 0 := by
  simp_rw [e_nat_mul]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : e (((4 * t : ℤ) : ℝ) / 4) = 1 := by
      rw [show (((4 * t : ℤ) : ℝ) / 4) = ((t : ℤ) : ℝ) by push_cast; ring, e_intCast]
    simp [this]
  · have hz : e ((m : ℝ) / 4) ^ 4 = 1 := by
      rw [← e_nat_mul, show ((4 : ℕ) : ℝ) * ((m : ℝ) / 4) = ((m : ℤ) : ℝ) by push_cast; ring,
        e_intCast]
    have hne : e ((m : ℝ) / 4) ≠ 1 := by
      intro h1
      simp only [e, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have h2 : (2 * Real.pi * ((m : ℝ) / 4) : ℂ) = (n : ℂ) * (2 * Real.pi) := by
        have := hn
        apply mul_right_cancel₀ Complex.I_ne_zero
        push_cast at this ⊢
        linear_combination this
      have h3 : ((m : ℝ) / 4) = n := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have : ((m : ℝ) / 4 : ℂ) = (n : ℂ) := by
          apply mul_left_cancel₀ (show (2 * Real.pi : ℂ) ≠ 0 by
            exact mul_ne_zero two_ne_zero hpi)
          push_cast at h2 ⊢; linear_combination h2
        exact_mod_cast this
      apply h
      exact ⟨n, by have := h3; field_simp at this; exact_mod_cast (by linarith : (m : ℝ) = 4 * n)⟩
    rw [geom_sum_eq hne, hz, sub_self, zero_div]

theorem S_sub_S {a b : ℕ} (hab : a ≤ b) (α : ℝ) :
    S b α - S a α =
      ∑ p ∈ (Ioc a b).filter Nat.Prime, (Real.log p : ℂ) * e ((p : ℝ) * α) := by
  rw [S, S]
  have u : range (b + 1) = range (a + 1) ∪ Ioc a b := by
    ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
  have d : Disjoint (range (a + 1)) (Ioc a b) := by
    rw [disjoint_left]; intro n h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
  rw [u, filter_union, sum_union (disjoint_filter_filter d), add_sub_cancel_left]

/-- `F` through the unrestricted sum at the four shifts `α + j/4`. -/
theorem F_eq_shift {a b : ℕ} (hab : a ≤ b) (α : ℝ) :
    F a b α = (1 / 4 : ℂ) * ∑ j ∈ range 4, e (-((j : ℝ) / 4)) *
      (S b (α + (j : ℝ) / 4) - S a (α + (j : ℝ) / 4)) := by
  simp_rw [S_sub_S hab, mul_sum]
  rw [sum_comm]
  rw [F, P1, sum_filter, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have p1 : 1 ≤ p := by have := (mem_Ioc.mp hp).1; omega
  have key : ∑ j ∈ range 4, e (-((j : ℝ) / 4)) * e ((p : ℝ) * (α + (j : ℝ) / 4)) =
      e ((p : ℝ) * α) * (if (4 : ℤ) ∣ ((p : ℤ) - 1) then 4 else 0) := by
    rw [← sum_roots_four, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← e_add, ← e_add]; congr 1; push_cast; ring
  by_cases hpr : p.Prime
  · have iff : ((4 : ℤ) ∣ ((p : ℤ) - 1)) ↔ p % 4 = 1 := by omega
    simp only [hpr, true_and, if_true]
    have hs : ∑ x ∈ range 4, (1 / 4 : ℂ) * (e (-((x : ℝ) / 4)) *
        ((Real.log p : ℂ) * e ((p : ℝ) * (α + (x : ℝ) / 4)))) =
        (1 / 4 : ℂ) * (Real.log p : ℂ) *
          ∑ j ∈ range 4, e (-((j : ℝ) / 4)) * e ((p : ℝ) * (α + (j : ℝ) / 4)) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hs, key]
    by_cases h4 : p % 4 = 1
    · rw [if_pos (iff.mpr h4), if_pos h4]; ring
    · rw [if_neg (fun h => h4 (iff.mp h)), if_neg h4]; ring
  · simp [hpr]

theorem F_add_one (a b : ℕ) (α : ℝ) : F a b (α + 1) = F a b α := by
  unfold F
  refine sum_congr rfl fun p _ => ?_
  rw [show (p : ℝ) * (α + 1) = (p : ℝ) * α + ((p : ℤ) : ℝ) by push_cast; ring,
    e_int_mul_period]

theorem S_add_one (N : ℕ) (α : ℝ) : S N (α + 1) = S N α := by
  unfold S
  refine sum_congr rfl fun p _ => ?_
  rw [show (p : ℝ) * (α + 1) = (p : ℝ) * α + ((p : ℤ) : ℝ) by push_cast; ring,
    e_int_mul_period]

theorem continuous_e : Continuous e := by unfold e; fun_prop

theorem F_continuous (a b : ℕ) : Continuous (F a b) := by
  unfold F; have := continuous_e; fun_prop

theorem S_continuous (N : ℕ) : Continuous (S N) := by
  unfold S; have := continuous_e; fun_prop

theorem norm_F_le (a b : ℕ) (α : ℝ) :
    ‖F a b α‖ ≤ ∑ p ∈ P1 a b, Real.log p := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg p)]

/-- Parseval for a finite sum at frequencies `k n`, `k ≥ 1`. -/
theorem parseval_gen (T : Finset ℕ) (c : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∫ α in (0 : ℝ)..1, (∑ n ∈ T, (c n : ℂ) * e ((k : ℝ) * n * α)) *
        star (∑ n ∈ T, (c n : ℂ) * e ((k : ℝ) * n * α)) =
      ∑ n ∈ T, ((c n : ℝ) : ℂ) ^ 2 := by
  have orth : ∀ n m : ℕ, ∫ α in (0 : ℝ)..1, e (((k * n : ℕ) : ℝ) * α - ((k * m : ℕ) : ℝ) * α) =
      if n = m then 1 else 0 := by
    intro n m
    have := integral_e_mul_intCast (((k * n : ℕ) : ℤ) - ((k * m : ℕ) : ℤ))
    have e1 : (fun α : ℝ => e (((k * n : ℕ) : ℝ) * α - ((k * m : ℕ) : ℝ) * α)) =
        fun α => e (((((k * n : ℕ) : ℤ) - ((k * m : ℕ) : ℤ) : ℤ) : ℝ) * α) := by
      funext α; congr 1; push_cast; ring
    rw [e1, this]
    have : ((((k * n : ℕ) : ℤ) - ((k * m : ℕ) : ℤ)) = 0) ↔ n = m := by
      constructor
      · intro h
        have h' : k * n = k * m := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) h'
      · intro h; subst h; ring
    simp only [this]
  have expand : ∀ α : ℝ, (∑ n ∈ T, (c n : ℂ) * e ((k : ℝ) * n * α)) *
      star (∑ n ∈ T, (c n : ℂ) * e ((k : ℝ) * n * α)) =
      ∑ n ∈ T, ∑ m ∈ T, ((c n : ℂ) * (c m : ℂ)) *
        e (((k * n : ℕ) : ℝ) * α - ((k * m : ℕ) : ℝ) * α) := by
    intro α
    rw [star_sum, sum_mul_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rw [star_mul, e_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    rw [show e (((k * n : ℕ) : ℝ) * α - ((k * m : ℕ) : ℝ) * α) =
      e ((k : ℝ) * n * α) * e (-((k : ℝ) * m * α)) by rw [← e_add]; congr 1; push_cast; ring]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun n _ =>
    intervalIntegrable_sum_fun T _ (fun m _ => by
      apply Continuous.intervalIntegrable; have := continuous_e; fun_prop))]
  refine sum_congr rfl fun n hn => ?_
  rw [intervalIntegral.integral_finsetSum (fun m _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  simp_rw [intervalIntegral.integral_const_mul, orth]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, hn, if_true]
  ring

end

end Young.Linear
