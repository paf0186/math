/- Source: claude-short-khale, WithBV/ShortKhale/MeanMoment.lean. -/
import WithBV.ShortKhale.MeanMV
import WithBV.ShortKhale.MeanComb

/-!
# The `2k`-th moment of a short Dirichlet polynomial

For `0 ≤ c_L ≤ K/L` supported on `[m0, M1]`, `m0 ≥ 1`, and `N ≥ M1^k`,
`∫_{-U}^{U} |Σ c_L L^{-2πiξ}|^{2k} ≤ e^π (U + 2N) K^{2k} m0^{-k} (1 + log N)^{k^2}`.
-/

open Real Complex Finset MeasureTheory

noncomputable section

namespace ShortKhale

/-- `k`-tuples from `s`. -/
def tup' (s : Finset ℕ) (k : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset fun _ => s

/-- Expanding the `k`-th power and grouping by the product. -/
lemma dpoly_pow (s : Finset ℕ) (c : ℕ → ℝ) (hs : ∀ L ∈ s, 0 < L) (k : ℕ) (ξ : ℝ) :
    dpoly s (fun L => (c L : ℂ)) (fun n => Real.log n) ξ ^ k =
      dpoly ((tup' s k).image fun p : Fin k → ℕ => ∏ i, p i)
        (fun n : ℕ => ((∑ p ∈ (tup' s k).filter (fun p => ∏ i, p i = n), ∏ i, c (p i) : ℝ) : ℂ))
        (fun n : ℕ => Real.log n) ξ := by
  set E : ℕ → ℂ := fun n => Complex.exp (-(2 * π * ξ * Real.log n) * I)
  have h1 : dpoly s (fun L => (c L : ℂ)) (fun n => Real.log n) ξ ^ k =
      ∑ p ∈ tup' s k, ((∏ i, c (p i) : ℝ) : ℂ) * E (∏ i, p i) := by
    rw [dpoly, ← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [prod_mul_distrib]
    push_cast
    congr 1
    have hp' : ∀ i, (p i : ℝ) ≠ 0 := fun i => by
      have := hs (p i) (Fintype.mem_piFinset.mp hp i); positivity
    simp only [E]
    rw [← Complex.exp_sum]
    congr 1
    rw [Nat.cast_prod, Real.log_prod (fun i _ => hp' i)]
    push_cast
    rw [← sum_mul, sum_neg_distrib, ← mul_sum]
  rw [h1, dpoly]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [← sum_fiberwise_of_maps_to (s := tup' s k) (t := (tup' s k).image fun p => ∏ i, p i)
    (g := fun p => ∏ i, p i) (fun p hp => mem_image_of_mem _ hp)]
  refine sum_congr rfl fun n _ => sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

lemma dpoly_continuous {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) :
    Continuous (dpoly s c lam) := by
  unfold dpoly; fun_prop

lemma norm_dpoly_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) (ξ : ℝ) :
    ‖dpoly s c lam ξ‖ ≤ ∑ i ∈ s, ‖c i‖ := by
  unfold dpoly
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_exp]
  simp

/-- The moment bound. -/
theorem moment_bound (s : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) (m0 M1 K U : ℝ) (N : ℕ)
    (hm0 : 1 ≤ m0) (hs : ∀ L ∈ s, m0 ≤ (L : ℝ) ∧ (L : ℝ) ≤ M1) (hc0 : ∀ L ∈ s, 0 ≤ c L)
    (hcK : ∀ L ∈ s, c L ≤ K / L) (hK : 0 ≤ K) (hN : M1 ^ k ≤ N) (hU : 0 < U) :
    ∫ ξ in Set.Icc (-U) U, ‖dpoly s (fun L => (c L : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ (2 * k) ≤
      Real.exp π * (U + 2 * N) * (K ^ (2 * k) / m0 ^ k * (1 + Real.log N) ^ (k * k)) := by
  have hpos : ∀ L ∈ s, 0 < L := fun L hL => by
    have := (hs L hL).1; exact_mod_cast (show (0 : ℝ) < L by linarith)
  set S' := (tup' s k).image fun p : Fin k → ℕ => ∏ i, p i
  set C : ℕ → ℝ := fun n => ∑ p ∈ (tup' s k).filter (fun p => ∏ i, p i = n), ∏ i, c (p i)
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hRHS : 0 ≤ Real.exp π * (U + 2 * N) * (K ^ (2 * k) / m0 ^ k * (1 + Real.log N) ^ (k * k)) := by
    have : 0 < m0 ^ k := pow_pos (by linarith) k
    positivity
  rcases s.eq_empty_or_nonempty with he | ⟨L0, hL0⟩
  · subst he
    simp only [dpoly, sum_empty, norm_zero]
    rw [zero_pow (by omega), integral_zero]; exact hRHS
  have hM1 : 1 ≤ M1 := by linarith [(hs L0 hL0).1, (hs L0 hL0).2]
  have hpow : ∀ ξ, ‖dpoly s (fun L => (c L : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ (2 * k) =
      ‖dpoly S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ 2 := by
    intro ξ
    rw [← dpoly_pow s c hpos k ξ, norm_pow, ← pow_mul, mul_comm]
  -- elements of `S'` lie in `[m0^k, N]`
  have hS' : ∀ n ∈ S', m0 ^ k ≤ (n : ℝ) ∧ (n : ℝ) ≤ N := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have hpi : ∀ i, p i ∈ s := fun i => Fintype.mem_piFinset.mp hp i
    push_cast
    constructor
    · calc m0 ^ k = ∏ _i : Fin k, m0 := by simp
        _ ≤ ∏ i, (p i : ℝ) := prod_le_prod₀ (fun _ _ => by linarith) fun i _ => (hs _ (hpi i)).1
    · calc ∏ i, (p i : ℝ) ≤ ∏ _i : Fin k, M1 :=
            prod_le_prod₀ (fun i _ => by have := (hs _ (hpi i)).1; linarith) fun i _ => (hs _ (hpi i)).2
        _ = M1 ^ k := by simp
        _ ≤ N := hN
  have hS'1 : ∀ n ∈ S', 1 ≤ n ∧ n ≤ N := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS' n hn
    have : (1 : ℝ) ≤ m0 ^ k := one_le_pow₀ hm0
    exact ⟨by exact_mod_cast this.trans h1, by exact_mod_cast h2⟩
  have hmv := mv_gauss S' (fun n => (C n : ℂ)) N hS'1 U hU
  -- the integral over `[-U, U]`
  have hcont := dpoly_continuous S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n)
  set B0 := ∑ n ∈ S', ‖(C n : ℂ)‖
  have hgi : Integrable (fun ξ : ℝ => Real.exp (-π * (ξ / U) ^ 2) *
      ‖dpoly S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ 2) := by
    have hg : Integrable (fun ξ : ℝ => Real.exp (-(π / U ^ 2) * ξ ^ 2)) :=
      integrable_exp_neg_mul_sq (by positivity)
    refine (hg.mul_const (B0 ^ 2)).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : Real.exp (-π * (ξ / U) ^ 2) = Real.exp (-(π / U ^ 2) * ξ ^ 2) := by
      congr 1; field_simp
    rw [h1]
    gcongr
    exact norm_dpoly_le _ _ _ ξ
  have hset : ∫ ξ in Set.Icc (-U) U,
      ‖dpoly s (fun L => (c L : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ (2 * k) ≤
      Real.exp π * ∫ ξ, Real.exp (-π * (ξ / U) ^ 2) *
        ‖dpoly S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ 2 := by
    simp_rw [hpow]
    rw [← integral_indicator measurableSet_Icc, ← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => ?_)
      (hgi.const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
    · simp only [Set.indicator]; split_ifs <;> positivity
    · simp only [Set.indicator]
      split_ifs with hξ
      · have : (ξ / U) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hξ.2) (neg_le_iff_add_nonneg.mp hξ.1)]
        have h1 : 1 ≤ Real.exp π * Real.exp (-π * (ξ / U) ^ 2) := by
          rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith [Real.pi_pos]
        nlinarith [sq_nonneg ‖dpoly S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n) ξ‖]
      · positivity
  -- the coefficient sum
  have hC0 : ∀ n, 0 ≤ C n := fun n => sum_nonneg fun p hp =>
    prod_nonneg fun i _ => hc0 _ (Fintype.mem_piFinset.mp (mem_filter.mp hp).1 i)
  have hCle : ∀ n ∈ S', C n ≤ K ^ k / n * (tcount (Fin k) N n : ℝ) := by
    intro n hn
    have h1 : ∀ p ∈ (tup' s k).filter (fun p => ∏ i, p i = n), ∏ i, c (p i) ≤ K ^ k / n := by
      intro p hp
      obtain ⟨hp, hpn⟩ := mem_filter.mp hp
      have hpi : ∀ i, p i ∈ s := fun i => Fintype.mem_piFinset.mp hp i
      calc ∏ i, c (p i) ≤ ∏ i, (K / (p i : ℝ)) :=
            prod_le_prod₀ (fun i _ => hc0 _ (hpi i)) fun i _ => hcK _ (hpi i)
        _ = K ^ k / n := by
            rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← hpn]; push_cast; rfl
    have h2 : ((tup' s k).filter (fun p => ∏ i, p i = n)).card ≤ tcount (Fin k) N n := by
      apply card_le_card
      intro p hp
      obtain ⟨hp, hpn⟩ := mem_filter.mp hp
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hpn⟩
      have hpi := hs _ (Fintype.mem_piFinset.mp hp i)
      have hM1N : M1 ≤ N := (le_self_pow₀ hM1 (by omega)).trans hN
      refine mem_Icc.mpr ⟨?_, ?_⟩
      · exact_mod_cast (show (1 : ℝ) ≤ p i by linarith [hpi.1])
      · exact_mod_cast hpi.2.trans hM1N
    calc C n ≤ ∑ _p ∈ (tup' s k).filter (fun p => ∏ i, p i = n), K ^ k / n := sum_le_sum h1
      _ = K ^ k / n * ((tup' s k).filter (fun p => ∏ i, p i = n)).card := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ K ^ k / n * (tcount (Fin k) N n : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (by positivity)
  have hsum : ∑ n ∈ S', ‖(C n : ℂ)‖ ^ 2 ≤ K ^ (2 * k) / m0 ^ k * (1 + Real.log N) ^ (k * k) := by
    have hm0k : 0 < m0 ^ k := pow_pos (by linarith) k
    calc ∑ n ∈ S', ‖(C n : ℂ)‖ ^ 2
        ≤ ∑ n ∈ S', K ^ (2 * k) / m0 ^ k * ((tcount (Fin k) N n : ℝ) ^ 2 / n) := by
          refine sum_le_sum fun n hn => ?_
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
          have hn0 : (0 : ℝ) < n := by linarith [(hS' n hn).1, one_le_pow₀ hm0 (n := k)]
          have h1 := hCle n hn
          have h2 : C n ^ 2 ≤ (K ^ k / n * (tcount (Fin k) N n : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (hC0 n) h1 2
          refine h2.trans ?_
          set t := (tcount (Fin k) N n : ℝ)
          have e : (K ^ k / n * t) ^ 2 = K ^ (2 * k) * (t ^ 2 / n) * (1 / n) := by
            rw [pow_mul']; field_simp
          rw [e]
          have h3 : 1 / (n : ℝ) ≤ 1 / m0 ^ k := one_div_le_one_div_of_le hm0k (hS' n hn).1
          have h4 : 0 ≤ K ^ (2 * k) * (t ^ 2 / n) := by positivity
          calc K ^ (2 * k) * (t ^ 2 / n) * (1 / n) ≤ K ^ (2 * k) * (t ^ 2 / n) * (1 / m0 ^ k) :=
                mul_le_mul_of_nonneg_left h3 h4
            _ = _ := by ring
      _ = K ^ (2 * k) / m0 ^ k * ∑ n ∈ S', (tcount (Fin k) N n : ℝ) ^ 2 / n := by
          rw [mul_sum]
      _ ≤ K ^ (2 * k) / m0 ^ k * ∑ n ∈ Icc 1 N, (tcount (Fin k) N n : ℝ) ^ 2 / n := by
          gcongr
          exact fun n hn => mem_Icc.mpr (hS'1 n hn)
      _ ≤ K ^ (2 * k) / m0 ^ k * (1 + Real.log N) ^ (k * k) := by
          gcongr
          exact sum_tcount_sq_div_le k N
  calc _ ≤ Real.exp π * ∫ ξ, Real.exp (-π * (ξ / U) ^ 2) *
        ‖dpoly S' (fun n => (C n : ℂ)) (fun n : ℕ => Real.log n) ξ‖ ^ 2 := hset
    _ ≤ Real.exp π * ((U + 2 * N) * ∑ n ∈ S', ‖(C n : ℂ)‖ ^ 2) := by gcongr
    _ ≤ Real.exp π * ((U + 2 * N) * (K ^ (2 * k) / m0 ^ k * (1 + Real.log N) ^ (k * k))) := by
        gcongr
    _ = _ := by ring

end ShortKhale
