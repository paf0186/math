import Young.CollisionSieve

open Finset Filter
namespace Young.Sieve

lemma root_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : n ≠ 0) :
    (x ^ (1 / (n : ℝ))) ^ n = x := by
  rw [one_div]; exact Real.rpow_inv_natCast_pow hx hn

lemma eventually_pow_le_two_pow (k : ℕ) :
    ∀ᶠ s : ℕ in atTop, (s : ℝ) ^ k ≤ (2 : ℝ) ^ s := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt k (r := (2 : ℝ)) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs
  have : (0 : ℝ) < 2 ^ s := by positivity
  rw [div_lt_one this] at hs
  exact hs.le

theorem largeWeight : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in Filter.atTop,
    ∀ z ∈ admissible (2^s) (Nat.log 2 s), 2^s ≤ (commonDivisor z)^10 →
      weight z * (s:ℝ)^7 ≤ C * (commonDivisor z:ℝ) * (commonDivisor z:ℝ) ^ (1/2:ℝ) := by
  obtain ⟨C, hC, hG⟩ := exists_G_le_rpow (ε := 1/160) (by norm_num)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_pow_le_two_pow 280, eventually_ge_atTop 6] with s hpow hs6 z hz hd
  set Y : ℕ := 2 ^ s with hY
  have hY64 : 64 ≤ Y := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs6
  obtain ⟨hmem, hne, -⟩ := mem_filter.mp hz
  obtain ⟨h1, h2⟩ := mem_product.mp hmem
  obtain ⟨h1, -⟩ := mem_filter.mp h1
  obtain ⟨h2, -⟩ := mem_filter.mp h2
  obtain ⟨hu1, hv1⟩ := mem_product.mp h1
  obtain ⟨hu2, hv2⟩ := mem_product.mp h2
  rw [mem_Icc] at hu1 hv1 hu2 hv2
  set n := slope z.1 * slope z.2 * (z.1.2 - z.2.2 + (z.2.2 - z.1.2)) with hn
  have hs1 : slope z.1 ≤ 8 * Y := by unfold slope; omega
  have hs2 : slope z.2 ≤ 8 * Y := by unfold slope; omega
  have hdiff : z.1.2 - z.2.2 + (z.2.2 - z.1.2) ≤ Y := by omega
  have hnpos : 0 < n := by
    have : 0 < slope z.1 := by unfold slope; omega
    have : 0 < slope z.2 := by unfold slope; omega
    have : 0 < z.1.2 - z.2.2 + (z.2.2 - z.1.2) := by omega
    positivity
  have hnle : n ≤ Y ^ 4 := by
    calc n ≤ 8 * Y * (8 * Y) * Y :=
          Nat.mul_le_mul (Nat.mul_le_mul hs1 hs2) hdiff
      _ = 64 * Y ^ 3 := by ring
      _ ≤ Y * Y ^ 3 := Nat.mul_le_mul_right _ hY64
      _ = Y ^ 4 := by ring
  set d := commonDivisor z
  set X : ℝ := (Y : ℝ) ^ (1 / ((40 : ℕ) : ℝ)) with hX
  have hX0 : 0 ≤ X := by positivity
  have hX40 : X ^ 40 = (Y : ℝ) := root_pow (by positivity) 40 (by norm_num)
  -- G n ≤ C * X
  have hGX : G n ≤ C * X := by
    refine (hG n hnpos).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    have hr : ((n : ℝ) ^ (1 / ((160 : ℕ) : ℝ))) ^ 160 = n :=
      root_pow (by positivity) 160 (by norm_num)
    have e : (1 / 160 : ℝ) = 1 / ((160 : ℕ) : ℝ) := by norm_num
    rw [e]
    refine (pow_le_pow_iff_left₀ (by positivity) hX0 (by norm_num : (160 : ℕ) ≠ 0)).mp ?_
    rw [hr, show X ^ 160 = (X ^ 40) ^ 4 by ring, hX40]
    exact_mod_cast hnle
  -- s^7 ≤ X
  have hsX : (s : ℝ) ^ 7 ≤ X := by
    refine (pow_le_pow_iff_left₀ (by positivity) hX0 (by norm_num : (40 : ℕ) ≠ 0)).mp ?_
    rw [hX40, ← pow_mul, hY]
    push_cast
    exact hpow
  -- X^2 ≤ d^(1/2)
  have hXd : X ^ 2 ≤ (d : ℝ) ^ (1 / 2 : ℝ) := by
    have hr : ((d : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) ^ 2 = d :=
      root_pow (by positivity) 2 (by norm_num)
    have e : (1 / 2 : ℝ) = 1 / ((2 : ℕ) : ℝ) := by norm_num
    rw [e]
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    rw [← pow_mul, show ((d : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) ^ 20 =
      (((d : ℝ) ^ (1 / ((2 : ℕ) : ℝ))) ^ 2) ^ 10 by ring, hr,
      show X ^ (2 * 20) = X ^ 40 by norm_num, hX40]
    exact_mod_cast hd
  have hd0 : (0 : ℝ) ≤ d := by positivity
  unfold weight
  calc (d : ℝ) * G n * (s : ℝ) ^ 7 ≤ d * (C * X) * X := by
        gcongr
    _ = C * d * X ^ 2 := by ring
    _ ≤ C * d * (d : ℝ) ^ (1 / 2 : ℝ) := by gcongr

end Young.Sieve
