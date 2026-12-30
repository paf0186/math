/- Source: claude-young-review, Review/Lemma1/EulerProd.lean. -/
/- Source: claude-lean-analytic, ~/young-work/lean-analytic/lean/Young/Explicit3/RoughSum.lean
(lines 1-247, the Euler product bound), copied unchanged except imports and namespace. -/
import Mathlib

open Real Finset

namespace Review.Lemma1.EP

noncomputable section

/-- `n ↦ n^{-σ}`. -/
def pw (σ : ℝ) (n : ℕ) : ℝ := ((n : ℝ) ^ σ)⁻¹

theorem pw_one (σ : ℝ) : pw σ 1 = 1 := by simp [pw]

theorem pw_mul (σ : ℝ) (m n : ℕ) : pw σ (m * n) = pw σ m * pw σ n := by
  unfold pw; push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_inv]

theorem pw_pow (σ : ℝ) (p e : ℕ) : pw σ (p ^ e) = pw σ p ^ e := by
  unfold pw; push_cast
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
    Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]

theorem pw_nonneg (σ : ℝ) (n : ℕ) : 0 ≤ pw σ n := by unfold pw; positivity

theorem pw_prime_lt_one {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) : pw σ p < 1 := by
  unfold pw
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp.one_lt) hσ)

theorem pw_one_eq (n : ℕ) : pw 1 n = 1 / (n : ℝ) := by simp [pw]

theorem tsum_pw_prime {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : p.Prime) :
    ∑' e : ℕ, pw σ (p ^ e) = (1 - pw σ p)⁻¹ := by
  simp_rw [pw_pow]
  exact tsum_geometric_of_lt_one (pw_nonneg _ _) (pw_prime_lt_one hσ hp)

theorem hasSum_factored {σ : ℝ} (hσ : 0 < σ) (s : Finset ℕ) :
    HasSum (fun m : Nat.factoredNumbers s => pw σ m) (∏ p ∈ s with p.Prime, (1 - pw σ p)⁻¹) := by
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := pw σ) (pw_one σ) (fun {m n} _ => pw_mul σ m n)
    (fun {p} hp => by
      simp_rw [Real.norm_of_nonneg (pw_nonneg _ _), pw_pow]
      exact summable_geometric_of_lt_one (pw_nonneg _ _) (pw_prime_lt_one hσ hp)) s).2
  rwa [prod_congr rfl (fun p hp => tsum_pw_prime hσ (mem_filter.mp hp).2)] at H

/-- A finite sum of `n^{-σ}` over integers whose prime factors lie in `s` is at most the
Euler product over the primes of `s`. -/
theorem factored_sum_le {σ : ℝ} (hσ : 0 < σ) (s K : Finset ℕ)
    (hK : ∀ k ∈ K, k ∈ Nat.factoredNumbers s) :
    ∑ k ∈ K, pw σ k ≤ ∏ p ∈ s with p.Prime, (1 - pw σ p)⁻¹ := by
  classical
  have := sum_le_hasSum (K.subtype (· ∈ Nat.factoredNumbers s)) (fun i _ => pw_nonneg σ i)
    (hasSum_factored hσ s)
  refine le_trans (le_of_eq ?_) this
  rw [Finset.sum_subtype_eq_sum_filter, filter_true_of_mem hK]

/-- `ζ(σ) ≤ σ/(σ-1)` for real `σ > 1`, in finite form. -/
theorem sum_range_pw_le {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    ∑ i ∈ range N, pw σ i ≤ σ / (σ - 1) := by
  have h0 : pw σ 0 = 0 := by simp [pw, Real.zero_rpow (by linarith : σ ≠ 0)]
  have mono : ∑ i ∈ range N, pw σ i ≤ ∑ i ∈ range (N + 2), pw σ i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
      (fun i _ _ => pw_nonneg σ i)
  refine mono.trans ?_
  rw [sum_range_succ', sum_range_succ', h0, pw_one, add_zero]
  have anti : AntitoneOn (fun x : ℝ => (x ^ σ)⁻¹) (Set.Icc (1 : ℕ) (N + 1 : ℕ)) := by
    intro x hx y hy hxy
    simp only [Set.mem_Icc, Nat.cast_one] at hx hy
    exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow (by linarith) hxy (by linarith))
  have cmp := AntitoneOn.sum_le_integral_Ico (by omega : 1 ≤ N + 1) anti
  have reidx : ∑ i ∈ range N, pw σ (i + 1 + 1) =
      ∑ i ∈ Ico 1 (N + 1), (fun x : ℝ => (x ^ σ)⁻¹) ((i + 1 : ℕ) : ℝ) := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    refine sum_congr rfl fun i _ => ?_
    simp only [pw]; congr 2; push_cast; ring
  have integ : ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), (x ^ σ)⁻¹ ≤ 1 / (σ - 1) := by
    have e1 : ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), (x ^ σ)⁻¹ =
        ∫ x in ((1 : ℕ) : ℝ)..((N + 1 : ℕ) : ℝ), x ^ (-σ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have : 0 < x := by
        rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))] at hx
        simp only [Set.mem_Icc, Nat.cast_one] at hx; linarith [hx.1]
      show (x ^ σ)⁻¹ = x ^ (-σ)
      rw [Real.rpow_neg this.le]
    rw [e1, integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))]
      simp only [Set.mem_Icc, Nat.cast_one, not_and, not_le]; intro h; linarith⟩)]
    have hpos : 0 ≤ (((N + 1 : ℕ) : ℝ)) ^ (-σ + 1) := by positivity
    rw [Nat.cast_one, Real.one_rpow, div_le_iff_of_neg (by linarith : -σ + 1 < 0)]
    have ne : σ - 1 ≠ 0 := by linarith
    have : 1 / (σ - 1) * (-σ + 1) = -1 := by field_simp; ring
    rw [this]; linarith [hpos]
  have hσ1 : σ / (σ - 1) = 1 + 1 / (σ - 1) := by
    have ne : σ - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [hσ1, reidx]
  linarith [cmp, integ]

theorem tsum_pw_le {σ : ℝ} (hσ : 1 < σ) : ∑' n : ℕ, pw σ n ≤ σ / (σ - 1) :=
  Real.tsum_le_of_sum_range_le (pw_nonneg σ) (sum_range_pw_le hσ)

/-- The primes up to `T`. -/
def primesTo (T : ℕ) : Finset ℕ := (range (T + 1)).filter Nat.Prime

theorem euler_zeta_le {σ : ℝ} (hσ : 1 < σ) (T : ℕ) :
    ∏ p ∈ primesTo T, (1 - pw σ p)⁻¹ ≤ σ / (σ - 1) := by
  have H := hasSum_factored (by linarith : 0 < σ) (range (T + 1))
  have sm : Summable (pw σ) := by
    have := Real.summable_nat_rpow_inv.mpr hσ
    exact this
  unfold primesTo
  rw [← H.tsum_eq]
  exact (sm.tsum_subtype_le (pw σ) _ (pw_nonneg σ)).trans (tsum_pw_le hσ)

theorem telescope (T : ℕ) :
    ∑ n ∈ Ico 2 (T + 1), 1 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 1 := by
  have key : ∀ T : ℕ, 1 ≤ T → ∑ n ∈ Ico 2 (T + 1), 1 / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / T := by
    intro T hT
    induction T with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · rw [sum_Ico_succ_top (by omega), ih hk]
        have : (0 : ℝ) < k := by exact_mod_cast hk
        have : (k : ℝ) ≠ 0 := ne_of_gt this
        push_cast
        rw [show ((k : ℝ) + 1) - 1 = k by ring]
        field_simp
        ring
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [key T hT]; have : (0 : ℝ) ≤ 1 / T := by positivity
    linarith

/-- One prime: `(1 - 1/p)⁻¹ ≤ exp(1/(p(p-1))) (1 - p^{-σ})^{-3}` for `σ = 1 + 1/log T`, `p ≤ T`. -/
theorem prime_factor_le {T p : ℕ} (hT : 3 ≤ T) (hp : p.Prime) (hpT : p ≤ T) :
    (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 1))) * ((1 - pw (1 + 1 / Real.log T) p)⁻¹) ^ 3 := by
  set σ := 1 + 1 / Real.log T
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpT' : (p : ℝ) ≤ T := by exact_mod_cast hpT
  have logT : 0 < Real.log T := Real.log_pos (by norm_cast; omega)
  set y := pw σ p
  have y0 : 0 < y := by unfold y pw; positivity
  have y1 : y < 1 := pw_prime_lt_one (by positivity) hp
  -- 1/p ≤ 3 y
  have py : 1 / (p : ℝ) ≤ 3 * y := by
    have split : (p : ℝ) ^ σ = p * (p : ℝ) ^ (1 / Real.log T) := by
      rw [Real.rpow_add (by linarith), Real.rpow_one]
    have small : (p : ℝ) ^ (1 / Real.log T) ≤ 3 := by
      rw [Real.rpow_def_of_pos (by linarith)]
      have : Real.log p * (1 / Real.log T) ≤ 1 := by
        rw [mul_one_div, div_le_one logT]
        exact Real.log_le_log (by linarith) hpT'
      calc Real.exp (Real.log p * (1 / Real.log T)) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have ps : (p : ℝ) ^ σ ≤ 3 * p := by
      rw [split]
      have := mul_le_mul_of_nonneg_left small (by linarith : (0:ℝ) ≤ p)
      linarith
    have : y = ((p : ℝ) ^ σ)⁻¹ := rfl
    have pσ : 0 < (p : ℝ) ^ σ := by positivity
    rw [this, ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) pσ]
    linarith
  -- -log(1-1/p) ≤ 1/p + 1/(p(p-1))
  have l1 : Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    have pos : 0 < (1 - 1 / (p : ℝ))⁻¹ := by
      have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      positivity
    refine (Real.log_le_sub_one_of_pos pos).trans (le_of_eq ?_)
    have ne : (p : ℝ) - 1 ≠ 0 := by linarith
    have ne2 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  -- y ≤ -log(1-y)
  have l2 : y ≤ Real.log ((1 - y)⁻¹) := by
    rw [Real.log_inv]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - y)
    linarith
  have lhs_pos : 0 < (1 - 1 / (p : ℝ))⁻¹ := by
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    positivity
  have rpos : 0 < (1 - y)⁻¹ := by
    have : 0 < 1 - y := by linarith
    positivity
  rw [← Real.exp_log lhs_pos, ← Real.exp_log rpos, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  linarith

/-- `∏_{p ≤ T} (1 - 1/p)⁻¹ ≤ e (1 + log T)³` for `T ≥ 3`. -/
theorem euler_prod_le {T : ℕ} (hT : 3 ≤ T) :
    ∏ p ∈ primesTo T, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp 1 * (1 + Real.log T) ^ 3 := by
  set σ := 1 + 1 / Real.log T
  have logT : 0 < Real.log T := Real.log_pos (by norm_cast; omega)
  have hσ : 1 < σ := by
    have : 0 < 1 / Real.log T := by positivity
    linarith
  have step := prod_le_prod₀ (s := primesTo T) (fun p hp => by
      have : 1 / (p : ℝ) < 1 := by
        have := (mem_filter.mp hp).2.two_le
        rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < p)
      have : 0 < 1 - 1 / (p : ℝ) := by linarith
      positivity)
    (fun p hp => prime_factor_le hT (mem_filter.mp hp).2
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)))
  refine step.trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, prod_pow]
  have sum_le : ∑ p ∈ primesTo T, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_) (telescope T)
    · intro p hp
      have hm := mem_filter.mp hp
      have h2 := hm.2.two_le
      have h3 := mem_range.mp hm.1
      simp only [mem_Ico]; omega
    · intro n hn _
      have : 2 ≤ n := (mem_Ico.mp hn).1
      have : (2 : ℝ) ≤ n := by exact_mod_cast this
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
  have zeta := euler_zeta_le hσ T
  have hσ' : σ / (σ - 1) = 1 + Real.log T := by
    unfold σ; field_simp; ring
  rw [hσ'] at zeta
  have p0 : 0 ≤ ∏ p ∈ primesTo T, (1 - pw σ p)⁻¹ := by
    refine prod_nonneg fun p hp => ?_
    have := pw_prime_lt_one (by linarith : 0 < σ) (mem_filter.mp hp).2
    have : 0 < 1 - pw σ p := by linarith
    positivity
  have e1 : Real.exp (∑ p ∈ primesTo T, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr sum_le
  have e2 : (∏ p ∈ primesTo T, (1 - pw σ p)⁻¹) ^ 3 ≤ (1 + Real.log T) ^ 3 :=
    pow_le_pow_left₀ p0 zeta 3
  exact mul_le_mul e1 e2 (by positivity) (by positivity)


end

end Review.Lemma1.EP
