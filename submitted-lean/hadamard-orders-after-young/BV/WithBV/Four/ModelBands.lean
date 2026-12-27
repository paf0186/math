/- Source: claude-review-four, Young/Review/ModelBands.lean. -/
import WithBV.Four.Sieve
import WithBV.Four.Recip

/-!
# Band estimates for the lower sieve

* `recip_band`: the primes in `(y, y^2]` have reciprocal sum at most 12,
  from Chebyshev's `θ(x) <= x log 4` (a weak form of Mertens).
* `esum_le`: the elementary symmetric sum of order `m` is at most
  `(sum x)^m / m!`.
-/

open Finset Real
namespace Young.Review.Bands
open Young.Review.Sieve

theorem harmonic_upper {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (M : ℕ) :
    ∑ i ∈ range (M+1), 1/(a + i*b) ≤ 1/a + (log (a + M*b) - log a) / b := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have u0 : 0 < a + M*b := by positivity
    have step : b/(a + (M+1)*b) ≤ log (a + (M+1)*b) - log (a + M*b) := by
      rw [← log_div (by positivity) u0.ne']
      have := one_sub_inv_le_log_of_pos (x := (a + (M+1)*b)/(a + M*b)) (by positivity)
      have e : 1 - ((a + (M+1)*b)/(a + M*b))⁻¹ = b/(a + (M+1)*b) := by field_simp; ring
      linarith
    have e2 : 1/(a + ((M+1:ℕ):ℝ)*b) = (b/(a + (M+1)*b))/b := by push_cast; field_simp
    rw [e2]
    have := div_le_div_of_nonneg_right step hb.le
    have e3 : (log (a + ((M+1:ℕ):ℝ)*b) - log a)/b =
        (log (a + M*b) - log a)/b + (log (a + (M+1)*b) - log (a + M*b))/b := by
      push_cast; ring
    rw [e3]
    linarith

/-- On `(t, 2t]`: `sum 1/p <= 2 log 4 / log t`. -/
theorem dyadic (t : ℕ) (ht : 2 ≤ t) :
    ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, 1/(p:ℝ) ≤ 2 * log 4 / log t := by
  have t2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have lt : 0 < log (t:ℝ) := log_pos (by linarith)
  have each : ∀ p ∈ (Ioc t (2*t)).filter Nat.Prime, 1/(p:ℝ) ≤ log p / (t * log t) := by
    intro p hp
    have hpt : (t:ℝ) < p := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).1
    have lp : log (t:ℝ) ≤ log p := log_le_log (by linarith) hpt.le
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have th : ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) ≤ log 4 * (2*t) := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (x := 2*t) (by positivity))
    rw [Chebyshev.theta]
    have : ⌊(2*t:ℝ)⌋₊ = 2*t := by exact_mod_cast Nat.floor_natCast (2*t)
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _
      (Ioc_subset_Ioc_left (Nat.zero_le t))) fun p hp _ =>
        log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_lt.le)
  calc _ ≤ ∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ) / (t * log t) := sum_le_sum each
    _ = (∑ p ∈ (Ioc t (2*t)).filter Nat.Prime, log (p:ℝ)) / (t * log t) := (sum_div ..).symm
    _ ≤ log 4 * (2*t) / (t * log t) := div_le_div_of_nonneg_right th (by positivity)
    _ = 2 * log 4 / log t := by field_simp

theorem tele2 (f : ℕ → ℝ) (t0 M : ℕ) :
    ∑ p ∈ Ioc t0 (2^M*t0), f p = ∑ i ∈ range M, ∑ p ∈ Ioc (2^i*t0) (2*(2^i*t0)), f p := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← ih, show 2^(M+1)*t0 = 2*(2^M*t0) by ring]
    exact (sum_Ioc_consecutive _ (Nat.le_mul_of_pos_left _ (by positivity)) (by omega)).symm

/-- Primes in `(y, y^2]` have reciprocal sum at most 12. -/
theorem recip_band (y : ℝ) (hy : 1 ≤ y) :
    ∑ p ∈ (Ioc ⌊y⌋₊ ⌊y^2⌋₊).filter Nat.Prime, 1/(p:ℝ) ≤ 12 := by
  rcases lt_or_ge y 4 with hy4 | hy4
  · -- all such primes are at most 16
    have sub : (Ioc ⌊y⌋₊ ⌊y^2⌋₊).filter Nat.Prime ⊆ Icc 2 16 := by
      intro p hp
      obtain ⟨hI, pr⟩ := mem_filter.mp hp
      have : ⌊y^2⌋₊ ≤ 16 := Nat.floor_le_of_le (by push_cast; nlinarith)
      exact mem_Icc.mpr ⟨pr.two_le, (mem_Ioc.mp hI).2.trans this⟩
    calc _ ≤ ∑ p ∈ (Ioc ⌊y⌋₊ ⌊y^2⌋₊).filter Nat.Prime, (1:ℝ)/2 :=
          sum_le_sum fun p hp => by
            have : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      _ ≤ ∑ p ∈ Icc 2 16, (1:ℝ)/2 := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by norm_num
      _ ≤ 12 := by simp; norm_num
  · set t0 := ⌊y⌋₊ with ht0
    have t0y : (t0:ℝ) ≤ y := Nat.floor_le (by linarith)
    have yt0 : y < t0 + 1 := Nat.lt_floor_add_one y
    have t04 : 4 ≤ t0 := Nat.le_floor (by exact_mod_cast hy4)
    have t0R : (4:ℝ) ≤ t0 := by exact_mod_cast t04
    set n := ⌊y^2⌋₊ with hn
    set M := Nat.log 2 (n / t0) with hM
    have lo : n < 2^(M+1) * t0 :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by norm_num) _)
    have sub : (Ioc t0 n).filter Nat.Prime ⊆ (Ioc t0 (2^(M+1)*t0)).filter Nat.Prime :=
      filter_subset_filter _ (Ioc_subset_Ioc_right lo.le)
    have g : ∀ p, (if Nat.Prime p then 1/(p:ℝ) else 0) ≥ 0 := fun p => by split <;> positivity
    calc ∑ p ∈ (Ioc t0 n).filter Nat.Prime, 1/(p:ℝ)
        ≤ ∑ p ∈ (Ioc t0 (2^(M+1)*t0)).filter Nat.Prime, 1/(p:ℝ) :=
          sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
      _ = ∑ i ∈ range (M+1), ∑ p ∈ (Ioc (2^i*t0) (2*(2^i*t0))).filter Nat.Prime, 1/(p:ℝ) := by
          simp only [sum_filter]; exact tele2 _ t0 (M+1)
      _ ≤ ∑ i ∈ range (M+1), 2 * log 4 * (1/(log t0 + i * log 2)) := by
          refine sum_le_sum fun i _ => ?_
          have h := dyadic (2^i*t0) (by have : 1 ≤ 2^i := Nat.one_le_two_pow; nlinarith)
          have e : log (((2^i*t0 : ℕ)):ℝ) = log t0 + i * log 2 := by
            push_cast; rw [log_mul (by positivity) (by positivity), log_pow]; ring
          rw [e] at h; rw [mul_one_div]; exact h
      _ = 2 * log 4 * ∑ i ∈ range (M+1), 1/(log t0 + i * log 2) := (mul_sum ..).symm
      _ ≤ 12 := by
          have a0 : log (4:ℝ) ≤ log t0 := log_le_log (by norm_num) t0R
          have l2 := log_two_gt_d9
          have l2' := log_two_lt_d9
          have l4 : log (4:ℝ) = 2 * log 2 := by
            rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; ring
          have hu := harmonic_upper (a := log t0) (b := log 2) (by linarith) (by linarith) M
          -- 2^M <= n/t0 <= y^2/t0 <= 2y, so M log 2 <= log y + log 2
          have pM : ((2:ℝ)^M) * t0 ≤ y^2 := by
            have h1 : 2^M ≤ n / t0 := Nat.pow_log_le_self 2 (by
              have : t0 ≤ n := Nat.le_floor (by nlinarith)
              exact (Nat.div_pos this (by omega)).ne')
            have h2 : 2^M * t0 ≤ n := (Nat.mul_le_mul_right _ h1).trans (Nat.div_mul_le_self n t0)
            have : ((2^M * t0 : ℕ):ℝ) ≤ n := by exact_mod_cast h2
            push_cast at this
            exact this.trans (Nat.floor_le (by positivity))
          have ly : log (t0:ℝ) + M * log 2 ≤ log (y^2) := by
            have := log_le_log (by positivity) pM
            rw [log_mul (by positivity) (by positivity), log_pow] at this
            linarith
          have yy : y^2 ≤ (t0:ℝ)^4 := by
            have h1 : y^2 ≤ ((t0:ℝ)+1)^2 := pow_le_pow_left₀ (by linarith) yt0.le 2
            have h2 : ((t0:ℝ)+1)^2 ≤ (t0:ℝ)^4 := by
              have := pow_le_pow_left₀ (by positivity) (by nlinarith : (t0:ℝ)+1 ≤ (t0:ℝ)^2) 2
              rw [← pow_mul] at this; exact this
            linarith
          have l2y : log (y^2) ≤ 4 * log t0 := by
            have := log_le_log (by positivity) yy
            rw [show log ((t0:ℝ)^4) = 4 * log t0 by rw [log_pow]; push_cast; ring] at this
            exact this
          have lt0 : 0 < log (t0:ℝ) := by linarith
          have Ml : 0 ≤ (M:ℝ) * log 2 := by positivity
          have rat : log (log t0 + M * log 2) - log (log t0) ≤ log 4 := by
            rw [← log_div (by linarith) lt0.ne']
            apply log_le_log (div_pos (by linarith) lt0)
            rw [div_le_iff₀ lt0]; linarith
          have hb : (log (log t0 + M * log 2) - log (log t0))/log 2 ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have ha : 1/log (t0:ℝ) ≤ 1 := by
            rw [div_le_one (by linarith)]; linarith
          have := hu.trans (by linarith : 1/log (t0:ℝ) + (log (log t0 + M * log 2) - log (log t0))/log 2 ≤ 3)
          nlinarith

/-- Elementary symmetric sums. -/
noncomputable def esum (x : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ T ∈ P.powerset.filter (fun T => T.card = m), ∏ l ∈ T, x l

theorem tr_eq (x : ℕ → ℝ) (P : Finset ℕ) (m : ℕ) : tr x P (· = m) = (-1)^m * esum x P m := by
  unfold tr esum
  rw [mul_sum]
  exact sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2]

theorem esum_insert (x : ℕ → ℝ) {P : Finset ℕ} {a : ℕ} (ha : a ∉ P) (m : ℕ) :
    esum x (insert a P) (m+1) = esum x P (m+1) + x a * esum x P m := by
  unfold esum
  rw [sum_filter, sum_powerset_insert ha, sum_filter, sum_filter, mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have aT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
  rw [card_insert_of_notMem aT, prod_insert aT]
  by_cases h : T.card = m
  · simp [h]
  · simp [h]

theorem esum_nonneg (x : ℕ → ℝ) (hx : ∀ l, 0 ≤ x l) (P : Finset ℕ) (m : ℕ) : 0 ≤ esum x P m :=
  sum_nonneg fun T _ => prod_nonneg fun l _ => hx l

theorem bern_aux {S y : ℝ} (S0 : 0 ≤ S) (y0 : 0 ≤ y) :
    ∀ m : ℕ, S^(m+1) + (m+1) * y * S^m ≤ (y + S)^(m+1) := by
  intro m
  induction m with
  | zero => simp; linarith
  | succ m ih =>
    have p0 : 0 ≤ S^m := pow_nonneg S0 m
    calc S^(m+1+1) + ((m+1:ℕ)+1:ℝ) * y * S^(m+1)
        ≤ (y + S) * (S^(m+1) + (m+1) * y * S^m) := by
          push_cast; rw [pow_succ S (m+1), pow_succ S m]
          nlinarith [mul_nonneg (mul_nonneg y0 y0) p0]
      _ ≤ (y + S) * (y + S)^(m+1) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (y + S)^(m+1+1) := by ring

theorem esum_le (x : ℕ → ℝ) (hx : ∀ l, 0 ≤ x l) (P : Finset ℕ) :
    ∀ m : ℕ, esum x P m ≤ (∑ l ∈ P, x l)^m / m.factorial := by
  induction P using Finset.induction_on with
  | empty =>
    intro m
    unfold esum
    rcases m with _ | m
    · rw [powerset_empty, sum_filter, sum_singleton]; simp
    · rw [powerset_empty, sum_filter, sum_singleton]; simp
  | insert a P ha ih =>
    intro m
    rcases m with _ | m
    · unfold esum
      rw [sum_eq_single ∅]
      · simp
      · intro T hT hne; exact absurd (card_eq_zero.mp (mem_filter.mp hT).2) hne
      · intro h; exact absurd (mem_filter.mpr ⟨empty_mem_powerset _, by simp⟩) h
    · rw [esum_insert x ha, sum_insert ha]
      set S := ∑ l ∈ P, x l
      have S0 : 0 ≤ S := sum_nonneg fun l _ => hx l
      have a0 := hx a
      have i1 := ih (m+1)
      have i0 := ih m
      have f0 : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
      -- (x + S)^(m+1) >= S^(m+1) + (m+1) x S^m
      have bern : S^(m+1) + (m+1) * x a * S^m ≤ (x a + S)^(m+1) := bern_aux S0 a0 m
      have fs : ((m+1).factorial : ℝ) = (m+1) * m.factorial := by push_cast [Nat.factorial_succ]; ring
      rw [fs]
      calc esum x P (m+1) + x a * esum x P m
          ≤ S^(m+1)/((m+1) * m.factorial) + x a * (S^m / m.factorial) := by
            rw [← fs]; exact add_le_add i1 (mul_le_mul_of_nonneg_left i0 a0)
        _ = (S^(m+1) + (m+1) * x a * S^m) / ((m+1) * m.factorial) := by field_simp
        _ ≤ (x a + S)^(m+1) / ((m+1) * m.factorial) :=
            div_le_div_of_nonneg_right bern (by positivity)

end Young.Review.Bands
