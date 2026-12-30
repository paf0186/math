/- Source: claude-young-review, Review/GBounds.lean. -/
import WithBV.Review.Elementary

/-!
# Size of the sieve factor `G(k) = prod_{p | k} (1 + 4/p)`

* `G_pow_le`: `G(k)^m <= C(m, eps) k^eps`.
* `sum_G_sq_le`: `sum_{k <= U} G(k)^2 <= c U` (divisor expansion).
* `sum_rpow_le`: `sum_g g^(-4/3)` is bounded.
-/

open Finset Real

namespace Review.GBounds

open Review.Elementary

/-- For `p >= P0(m, eps)`, `(1 + 4/p)^m <= p^eps`. -/
theorem local_le (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ P0 : ℕ, ∀ p : ℕ, P0 ≤ p →
    (1 + 4 / (p : ℝ)) ^ m ≤ (p : ℝ) ^ ε := by
  -- (1 + 4/p)^m <= exp(4m/p) <= 2 <= p^eps once p >= max(8m, 2^(1/eps))
  obtain ⟨P1, hP1⟩ := exists_nat_ge ((2 : ℝ) ^ (1 / ε))
  refine ⟨max (max (8 * m) P1) 2, fun p hp => ?_⟩
  have hp2 : 2 ≤ p := le_trans (le_max_right _ _) hp
  have hp8 : 8 * m ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hpP : P1 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have pR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have p0 : (0 : ℝ) < p := by linarith
  have a : (1 + 4 / (p : ℝ)) ^ m ≤ exp (4 * m / p) := by
    have := add_one_le_exp (4 / (p : ℝ))
    calc (1 + 4 / (p : ℝ)) ^ m ≤ exp (4 / p) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith) m
      _ = exp (4 * m / p) := by rw [← exp_nat_mul]; ring_nf
  have b : exp (4 * m / p) ≤ 2 := by
    have : 4 * (m : ℝ) / p ≤ 1 / 2 := by
      rw [div_le_iff₀ p0]; have : (8 * m : ℝ) ≤ p := by exact_mod_cast hp8
      linarith
    calc exp (4 * m / p) ≤ exp (1 / 2) := exp_le_exp.mpr this
      _ ≤ 2 := by
          have := exp_one_lt_d9
          have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
          nlinarith [exp_pos (1 / 2 : ℝ)]
  have c : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
    have h1 : (2 : ℝ) ^ (1 / ε) ≤ p := le_trans hP1 (by exact_mod_cast hpP)
    have := rpow_le_rpow (by positivity) h1 hε.le
    rwa [← rpow_mul (by norm_num), one_div_mul_cancel hε.ne', rpow_one] at this
  linarith

/-- `G(k)^m <= C k^eps`. -/
theorem G_pow_le (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
    G k ^ m ≤ C * (k : ℝ) ^ ε := by
  classical
  obtain ⟨P0, hP0⟩ := local_le m ε hε
  refine ⟨5 ^ (m * P0), by positivity, fun k hk => ?_⟩
  unfold G
  rw [← prod_pow]
  set S := k.primeFactors
  rw [← prod_filter_mul_prod_filter_not S (fun p => p < P0)]
  have small : ∏ p ∈ S.filter (fun p => p < P0), (1 + 4 / (p : ℝ)) ^ m ≤ 5 ^ (m * P0) := by
    calc ∏ p ∈ S.filter (fun p => p < P0), (1 + 4 / (p : ℝ)) ^ m
        ≤ ∏ _p ∈ S.filter (fun p => p < P0), (5 : ℝ) ^ m := by
          apply prod_le_prod₀ (fun p _ => by positivity)
          intro p hp
          have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          have : (1 : ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
          apply pow_le_pow_left₀ (by positivity)
          have : 4 / (p : ℝ) ≤ 4 := div_le_self (by norm_num) this
          linarith
      _ = (5 : ℝ) ^ (m * (S.filter (fun p => p < P0)).card) := by
          rw [prod_const, ← pow_mul, mul_comm]
      _ ≤ 5 ^ (m * P0) := by
          apply pow_le_pow_right₀ (by norm_num)
          apply Nat.mul_le_mul_left
          calc (S.filter (fun p => p < P0)).card ≤ (range P0).card :=
                card_le_card (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
            _ = P0 := card_range P0
  have large : ∏ p ∈ S.filter (fun p => ¬ p < P0), (1 + 4 / (p : ℝ)) ^ m ≤ (k : ℝ) ^ ε := by
    calc ∏ p ∈ S.filter (fun p => ¬ p < P0), (1 + 4 / (p : ℝ)) ^ m
        ≤ ∏ p ∈ S.filter (fun p => ¬ p < P0), (p : ℝ) ^ ε :=
          prod_le_prod₀ (fun p _ => by positivity) fun p hp => hP0 p (not_lt.mp (mem_filter.mp hp).2)
      _ = (∏ p ∈ S.filter (fun p => ¬ p < P0), (p : ℝ)) ^ ε :=
          (Real.finsetProd_rpow _ _ (fun p _ => by positivity) ε)
      _ ≤ (k : ℝ) ^ ε := by
          apply rpow_le_rpow (by positivity) _ hε.le
          have d1 : ∏ p ∈ S.filter (fun p => ¬ p < P0), p ∣ ∏ p ∈ S, p :=
            prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
          have d2 : ∏ p ∈ S, p ∣ k := Nat.prod_primeFactors_dvd k
          have := Nat.le_of_dvd (by omega) (d1.trans d2)
          have h : ((∏ p ∈ S.filter (fun p => ¬ p < P0), p : ℕ) : ℝ) ≤ k := by exact_mod_cast this
          push_cast at h; exact h
  have lpos : 0 ≤ ∏ p ∈ S.filter (fun p => ¬ p < P0), (1 + 4 / (p : ℝ)) ^ m :=
    prod_nonneg fun p _ => by positivity
  calc _ ≤ (5 : ℝ) ^ (m * P0) * ∏ p ∈ S.filter (fun p => ¬ p < P0), (1 + 4 / (p : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_right small lpos
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

/-- `sum_{0 < k <= U} G(k)^2 <= e^24 U`. -/
theorem sum_G_sq_le (U : ℕ) : ∑ k ∈ Ioc 0 U, G k ^ 2 ≤ exp 24 * U := by
  classical
  set P := (Icc 2 U).filter Nat.Prime
  set a : ℕ → ℝ := fun p => (1 + 4 / (p : ℝ)) ^ 2 - 1
  have a0 : ∀ p : ℕ, 0 ≤ a p := fun p => by
    simp only [a]; have : (0 : ℝ) ≤ 4 / p := by positivity
    nlinarith
  have pfP : ∀ k ∈ Ioc 0 U, k.primeFactors ⊆ P := by
    intro k hk p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pk := Nat.le_of_mem_primeFactors hp
    obtain ⟨_, hkU⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pp.two_le, pk.trans hkU⟩, pp⟩
  have expand : ∀ k ∈ Ioc 0 U, G k ^ 2 =
      ∑ t ∈ P.powerset, if t ⊆ k.primeFactors then ∏ p ∈ t, a p else 0 := by
    intro k hk
    unfold G
    rw [← prod_pow]
    have : ∏ p ∈ k.primeFactors, (1 + 4 / (p : ℝ)) ^ 2 = ∏ p ∈ k.primeFactors, (1 + a p) := by
      refine prod_congr rfl fun p _ => by simp only [a]; ring
    rw [this, prod_one_add, ← sum_filter]
    apply sum_congr
    · ext t; simp only [mem_powerset, mem_filter]
      constructor
      · intro h; exact ⟨h.trans (pfP k hk), h⟩
      · intro h; exact h.2
    · intro _ _; rfl
  rw [sum_congr rfl expand, sum_comm]
  have each : ∀ t ∈ P.powerset, (∑ k ∈ Ioc 0 U, if t ⊆ k.primeFactors then ∏ p ∈ t, a p else 0) ≤
      U * ∏ p ∈ t, (a p / p) := by
    intro t ht
    have tP := mem_powerset.mp ht
    set d := ∏ p ∈ t, p
    have dpos : 0 < d := prod_pos fun p hp => (Nat.prime_of_mem_primesBelow (by
      have := (mem_filter.mp (tP hp)).2
      exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_self p, this⟩)).pos
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have card : ((Ioc 0 U).filter (fun k => t ⊆ k.primeFactors)).card ≤ U / d := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      apply card_le_card
      intro k hk
      obtain ⟨hkI, hsub⟩ := mem_filter.mp hk
      refine mem_filter.mpr ⟨hkI, ?_⟩
      exact (prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd k)
    have cardR : (((Ioc 0 U).filter (fun k => t ⊆ k.primeFactors)).card : ℝ) ≤ U / d := by
      have : ((U / d : ℕ) : ℝ) ≤ (U : ℝ) / d := Nat.cast_div_le
      exact le_trans (by exact_mod_cast card) this
    have pa : 0 ≤ ∏ p ∈ t, a p := prod_nonneg fun p _ => a0 p
    calc _ ≤ ((U : ℝ) / d) * ∏ p ∈ t, a p := mul_le_mul_of_nonneg_right cardR pa
      _ = U * ∏ p ∈ t, (a p / p) := by
          rw [prod_div_distrib]; simp only [d]; push_cast; ring
  refine (sum_le_sum each).trans ?_
  rw [← mul_sum, ← prod_one_add]
  have loc : ∀ p ∈ P, 1 + a p / p ≤ exp (24 * (1 / (p : ℝ) ^ 2)) := by
    intro p hp
    have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
    have : a p / p ≤ 24 * (1 / (p : ℝ) ^ 2) := by
      simp only [a]
      rw [div_le_iff₀ (by linarith)]
      field_simp
      nlinarith
    linarith [add_one_le_exp (24 * (1 / (p : ℝ) ^ 2))]
  have prodle : ∏ p ∈ P, (1 + a p / p) ≤ exp (24 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) := by
    rw [mul_sum, exp_sum]
    exact prod_le_prod₀ (fun p _ => by have := a0 p; positivity) loc
  have sq : ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ 1 := by
    calc ∑ p ∈ P, 1 / (p : ℝ) ^ 2 ≤ ∑ i ∈ Ioo 1 (U + 1), ((i : ℝ) ^ 2)⁻¹ := by
          rw [← sum_filter_add_sum_filter_not (Ioo 1 (U + 1)) (fun i => i ∈ P)]
          have : (Ioo 1 (U + 1)).filter (fun i => i ∈ P) = P := by
            ext i; simp only [mem_filter, mem_Ioo, P, mem_Icc]; constructor
            · rintro ⟨_, h⟩; exact h
            · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by omega, by omega⟩, ⟨h1, h2⟩, h3⟩
          rw [this]
          have : 0 ≤ ∑ i ∈ (Ioo 1 (U + 1)).filter (fun i => i ∉ P), ((i : ℝ) ^ 2)⁻¹ :=
            sum_nonneg fun _ _ => by positivity
          simp only [one_div]; linarith
      _ ≤ 2 / ((1 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 1 (U + 1)
      _ = 1 := by norm_num
  have : exp (24 * ∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ exp 24 := exp_le_exp.mpr (by linarith)
  have U0 : (0 : ℝ) ≤ U := by positivity
  calc (U : ℝ) * ∏ p ∈ P, (1 + a p / p) ≤ U * exp 24 :=
        mul_le_mul_of_nonneg_left (prodle.trans this) U0
    _ = exp 24 * U := by ring

/-- `sum_{g <= N} g^(-4/3)` is bounded independently of `N`. -/
theorem sum_rpow_le : ∃ K : ℝ, ∀ s : Finset ℕ,
    ∑ g ∈ s, (g : ℝ) ^ (-(4 / 3 : ℝ)) ≤ K := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(4 / 3 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  exact ⟨_, fun s => hs.sum_le_tsum s (fun n _ => by positivity)⟩

end Review.GBounds
