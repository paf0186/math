/- Source: claude-short-khale, WithBV/ShortKhale/MeanMV.lean. -/
import Mathlib

/-!
# A Gaussian-weighted mean value theorem for Dirichlet polynomials

For `s ⊆ [1, N]` and `U > 0`,
`∫ exp(-π (ξ/U)^2) |Σ_{n∈s} c_n e^{-2πiξ log n}|^2 dξ ≤ (U + 2N) Σ |c_n|^2`.
-/

open Real Complex Finset MeasureTheory

namespace ShortKhale

/-- The Dirichlet polynomial `Σ c_i e^{-2πiξλ_i}`. -/
noncomputable def dpoly {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) (ξ : ℝ) : ℂ :=
  ∑ i ∈ s, c i * cexp (-(2 * π * ξ * lam i) * I)

lemma gauss_kernel (U x : ℝ) (hU : 0 < U) :
    ∫ ξ : ℝ, ((rexp (-π * (ξ / U) ^ 2) : ℝ) : ℂ) * cexp (-(2 * π * ξ * x) * I) =
      ((U * rexp (-π * U ^ 2 * x ^ 2) : ℝ) : ℂ) := by
  have hb : (-(π / U ^ 2 : ℂ)).re < 0 := by
    have e : (-(π / U ^ 2 : ℂ)) = ((-(π / U ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [e, ofReal_re]
    have := Real.pi_pos; have := pow_pos hU 2
    simp only [neg_lt_zero]; positivity
  have h1 : ∀ ξ : ℝ, ((rexp (-π * (ξ / U) ^ 2) : ℝ) : ℂ) * cexp (-(2 * π * ξ * x) * I) =
      cexp (-(π / U ^ 2 : ℂ) * ξ ^ 2 + (-(2 * π * x) * I) * ξ + 0) := by
    intro ξ
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [h1]
  rw [integral_cexp_quadratic hb]
  have hU2 : (π / -(-(π / U ^ 2 : ℂ))) = ((U ^ 2 : ℝ) : ℂ) := by
    push_cast
    have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
    field_simp
  rw [hU2, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hU.le, ofReal_mul,
    ofReal_exp]
  congr 2
  push_cast
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have : (U : ℂ) ≠ 0 := ofReal_ne_zero.mpr hU.ne'
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma gauss_integrable (U x : ℝ) (hU : 0 < U) :
    Integrable (fun ξ : ℝ => ((rexp (-π * (ξ / U) ^ 2) : ℝ) : ℂ) *
      cexp (-(2 * π * ξ * x) * I)) := by
  have hb : 0 < ((π / U ^ 2 : ℝ) : ℂ).re := by
    rw [ofReal_re]; have := Real.pi_pos; positivity
  have := integrable_cexp_quadratic hb (-(2 * π * x) * I) 0
  refine this.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Exact evaluation of the weighted mean square. -/
lemma weighted_ms_eq {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) (U : ℝ) (hU : 0 < U) :
    ((∫ ξ : ℝ, rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c lam ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) *
        ((U * rexp (-π * U ^ 2 * (lam i - lam j) ^ 2) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal]
  have h1 : ∀ ξ : ℝ, (((rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c lam ξ‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, c i * (starRingEnd ℂ) (c j) *
        (((rexp (-π * (ξ / U) ^ 2) : ℝ) : ℂ) *
          cexp (-(2 * π * ξ * ((lam i - lam j : ℝ) : ℂ)) * I)) := by
    intro ξ
    rw [ofReal_mul, ofReal_pow, ← Complex.mul_conj', dpoly, map_sum, sum_mul_sum]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    have hr : ∀ (w a b c' d : ℂ), w * (a * b * (c' * d)) = a * c' * (w * (b * d)) := by
      intros; ring
    rw [hr, ← Complex.exp_add]
    congr 3
    push_cast
    ring
  simp_rw [h1]
  rw [integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ =>
    (gauss_integrable U (lam i - lam j) hU).const_mul _]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum s fun j _ => (gauss_integrable U (lam i - lam j) hU).const_mul _]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, gauss_kernel U _ hU]

/-- Schur bound from the exact formula. -/
lemma weighted_ms_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) (U : ℝ) (hU : 0 < U) :
    ∫ ξ : ℝ, rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c lam ξ‖ ^ 2 ≤
      U * ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, rexp (-π * U ^ 2 * (lam i - lam j) ^ 2) := by
  set K : ι → ι → ℝ := fun i j => rexp (-π * U ^ 2 * (lam i - lam j) ^ 2)
  have hK : ∀ i j, K i j = K j i := by
    intro i j
    show rexp (-π * U ^ 2 * (lam i - lam j) ^ 2) = rexp (-π * U ^ 2 * (lam j - lam i) ^ 2)
    ring_nf
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => (Real.exp_pos _).le
  have heq := weighted_ms_eq s c lam U hU
  have hnorm : ∫ ξ : ℝ, rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c lam ξ‖ ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * (U * K i j) := by
    have h := congrArg norm heq
    calc _ ≤ ‖((∫ ξ : ℝ, rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c lam ξ‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real]; exact le_abs_self _
      _ = _ := h
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖c i * (starRingEnd ℂ) (c j) * ((U * K i j : ℝ) : ℂ)‖ :=
            (norm_sum_le _ _).trans (sum_le_sum fun i _ => norm_sum_le _ _)
      _ = _ := by
            refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg (by have := hK0 i j; positivity)]
  refine hnorm.trans ?_
  have hamgm : ∀ i j, ‖c i‖ * ‖c j‖ * (U * K i j) ≤
      (‖c i‖ ^ 2 * K i j + ‖c j‖ ^ 2 * K j i) / 2 * U := by
    intro i j
    rw [← hK i j]
    have := hK0 i j
    nlinarith [sq_nonneg (‖c i‖ - ‖c j‖), mul_nonneg this hU.le,
      mul_nonneg (mul_nonneg this hU.le) (sq_nonneg (‖c i‖ - ‖c j‖))]
  calc ∑ i ∈ s, ∑ j ∈ s, ‖c i‖ * ‖c j‖ * (U * K i j)
      ≤ ∑ i ∈ s, ∑ j ∈ s, (‖c i‖ ^ 2 * K i j + ‖c j‖ ^ 2 * K j i) / 2 * U :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hamgm i j
    _ = U * ∑ i ∈ s, ‖c i‖ ^ 2 * ∑ j ∈ s, K i j := by
        simp_rw [← sum_mul, ← sum_div, sum_add_distrib]
        rw [sum_comm (f := fun i j => ‖c j‖ ^ 2 * K j i)]
        rw [show ∀ a : ℝ, (a + a) / 2 * U = a * U from fun a => by ring]
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- `Σ_{j ∈ range M} r^(j+1) ≤ r/(1-r)` for `0 ≤ r < 1`. -/
lemma geom_tail_le (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ j ∈ range M, r ^ (j + 1) ≤ r / (1 - r) := by
  have h := geom_sum_mul r M
  have hs : ∑ j ∈ range M, r ^ (j + 1) = r * ∑ j ∈ range M, r ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [hs, le_div_iff₀ (by linarith)]
  have : (∑ j ∈ range M, r ^ j) * (1 - r) ≤ 1 := by
    have := pow_nonneg hr0 M; nlinarith
  nlinarith

/-- The kernel row sum for frequencies `log n`, `n ∈ s ⊆ [1, N]`. -/
lemma row_sum_le (s : Finset ℕ) (N : ℕ) (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N) (U : ℝ) (hU : 0 < U)
    (m : ℕ) (hm : m ∈ s) :
    ∑ n ∈ s, rexp (-π * U ^ 2 * (Real.log m - Real.log n) ^ 2) ≤ 1 + 2 * N / U := by
  obtain ⟨hm1, hmN⟩ := hs m hm
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set a := π * U / N with ha
  have hpi := Real.pi_pos
  have ha0 : 0 < a := by positivity
  set r := rexp (-a) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr]; calc rexp (-a) < rexp 0 := Real.exp_lt_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  -- off-diagonal terms
  have hgap : ∀ n ∈ s, ∀ k : ℕ, (k : ℝ) / N ≤ |Real.log m - Real.log n| →
      rexp (-π * U ^ 2 * (Real.log m - Real.log n) ^ 2) ≤ rexp (π / 4) * r ^ k := by
    intro n hn k hlog
    set x := |Real.log m - Real.log n|
    have hx2 : (Real.log m - Real.log n) ^ 2 = x ^ 2 := (sq_abs _).symm
    rw [hx2, hr, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hkx : (k : ℝ) * a ≤ π * U * x := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ π * U)
      calc (k : ℝ) * (π * U / N) = π * U * (k / N) := by ring
        _ ≤ _ := this
    nlinarith [sq_nonneg (U * x - 1 / 2), mul_pos hpi hU]
  have hup : ∀ n ∈ s, m < n → ((n - m : ℕ) : ℝ) / N ≤ |Real.log m - Real.log n| := by
    intro n hn hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (hs n hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (hs n hn).2
    rw [Nat.cast_sub hlt.le, abs_sub_comm, ← Real.log_div hn0.ne' hm0.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hm0)
    have h2 : ((n : ℝ) - m) / N ≤ 1 - ((n : ℝ) / m)⁻¹ := by
      have e : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
      have hmn : (m : ℝ) < n := by exact_mod_cast hlt
      rw [inv_div, e]; exact div_le_div_of_nonneg_left (by linarith) hn0 hnN
    exact h2.trans (h1.trans (le_abs_self _))
  have hdown : ∀ n ∈ s, n < m → ((m - n : ℕ) : ℝ) / N ≤ |Real.log m - Real.log n| := by
    intro n hn hlt
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (hs n hn).1
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    rw [Nat.cast_sub hlt.le, ← Real.log_div hm0.ne' hn0.ne']
    have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm0 hn0)
    have h2 : ((m : ℝ) - n) / N ≤ 1 - ((m : ℝ) / n)⁻¹ := by
      have e : 1 - (n : ℝ) / m = ((m : ℝ) - n) / m := by field_simp
      have hmn : (n : ℝ) < m := by exact_mod_cast hlt
      rw [inv_div, e]; exact div_le_div_of_nonneg_left (by linarith) hm0 hmN'
    exact h2.trans (h1.trans (le_abs_self _))
  set e := rexp (π / 4)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hterm : ∀ n ∈ s, rexp (-π * U ^ 2 * (Real.log m - Real.log n) ^ 2) ≤
      (if n = m then 1 else 0) + e * ((if m < n then r ^ (n - m) else 0) +
        (if n < m then r ^ (m - n) else 0)) := by
    intro n hn
    rcases lt_trichotomy m n with h | h | h
    · have := hgap n hn _ (hup n hn h)
      simpa [h, h.ne', not_lt.mpr h.le] using this
    · subst h; simp
    · have := hgap n hn _ (hdown n hn h)
      simpa [h, h.ne, not_lt.mpr h.le] using this
  have hA : ∑ n ∈ s, (if m < n then r ^ (n - m) else 0) ≤ r / (1 - r) := by
    rw [← sum_filter]
    calc ∑ n ∈ s.filter (fun n => m < n), r ^ (n - m)
        ≤ ∑ n ∈ Ico (m + 1) (m + 1 + N), r ^ (n - m) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            have := mem_filter.mp hn
            have := (hs n this.1).2
            simp only [mem_Ico]; omega
          · intros; positivity
      _ = ∑ k ∈ range N, r ^ (k + 1) := by
          rw [sum_Ico_eq_sum_range]
          simp only [show m + 1 + N - (m + 1) = N by omega]
          exact sum_congr rfl fun k _ => by congr 1; omega
      _ ≤ _ := geom_tail_le r hr0 hr1 N
  have hB : ∑ n ∈ s, (if n < m then r ^ (m - n) else 0) ≤ r / (1 - r) := by
    rw [← sum_filter]
    calc ∑ n ∈ s.filter (fun n => n < m), r ^ (m - n)
        ≤ ∑ n ∈ range m, r ^ (m - n) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn
            simp only [mem_range]; exact (mem_filter.mp hn).2
          · intros; positivity
      _ = ∑ k ∈ range m, r ^ (k + 1) := by
          rw [← sum_range_reflect]
          exact sum_congr rfl fun k hk => by
            have := mem_range.mp hk; congr 1; omega
      _ ≤ _ := geom_tail_le r hr0 hr1 m
  have hgeo : r / (1 - r) ≤ N / (π * U) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have h1 : 1 + a ≤ rexp a := by linarith [Real.add_one_le_exp a]
    have h2 : r * rexp a = 1 := by rw [hr, ← Real.exp_add]; simp
    have : r * (1 + a) ≤ 1 := by nlinarith
    have : r * (π * U) = r * a * N := by rw [ha]; field_simp
    nlinarith
  have he : e ≤ π := by
    have h1 : π / 4 ≤ 1 := by linarith [Real.pi_le_four]
    calc e ≤ rexp 1 := Real.exp_le_exp.mpr h1
      _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
      _ ≤ π := Real.pi_gt_three.le
  calc ∑ n ∈ s, rexp (-π * U ^ 2 * (Real.log m - Real.log n) ^ 2)
      ≤ ∑ n ∈ s, ((if n = m then 1 else 0) + e * ((if m < n then r ^ (n - m) else 0) +
          (if n < m then r ^ (m - n) else 0))) := sum_le_sum hterm
    _ = 1 + e * (∑ n ∈ s, (if m < n then r ^ (n - m) else 0) +
          ∑ n ∈ s, (if n < m then r ^ (m - n) else 0)) := by
        rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_ite_eq' s m, if_pos hm]
    _ ≤ 1 + e * (N / (π * U) + N / (π * U)) := by gcongr <;> linarith
    _ ≤ 1 + 2 * N / U := by
        have : e * (N / (π * U) + N / (π * U)) = 2 * N / U * (e / π) := by
          field_simp; ring
        rw [this]
        have : e / π ≤ 1 := (div_le_one hpi).mpr he
        have : 0 ≤ 2 * N / U := by positivity
        nlinarith

/-- The Gaussian-weighted mean value theorem. -/
theorem mv_gauss (s : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hs : ∀ n ∈ s, 1 ≤ n ∧ n ≤ N)
    (U : ℝ) (hU : 0 < U) :
    ∫ ξ : ℝ, rexp (-π * (ξ / U) ^ 2) * ‖dpoly s c (fun n => Real.log n) ξ‖ ^ 2 ≤
      (U + 2 * N) * ∑ n ∈ s, ‖c n‖ ^ 2 := by
  refine (weighted_ms_le s c _ U hU).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun m hm => ?_
  have := row_sum_le s N hs U hU m hm
  have h0 : 0 ≤ ‖c m‖ ^ 2 := by positivity
  calc U * (‖c m‖ ^ 2 * ∑ j ∈ s, rexp (-π * U ^ 2 * (Real.log m - Real.log j) ^ 2))
      ≤ U * (‖c m‖ ^ 2 * (1 + 2 * N / U)) := by gcongr
    _ = (U + 2 * N) * ‖c m‖ ^ 2 := by field_simp

end ShortKhale
