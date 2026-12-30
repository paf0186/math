/- Source: claude-lean-analytic, Young/Explicit3/BMOR.lean. -/
/-
BMOR Theorem 1.2 as claude-review-cutoff states it (`ReviewMoments.BMOR12`,
~/young-work/review-cutoff/lean/ReviewMoments.lean), with the target `PairCountHyp`; the
definitions below are verbatim copies in the namespace `Young.Explicit3.RM`. From `BMOR12`:
a uniform bound for the progression errors `|θ(n; q, r) - n/φ(q)|` for every modulus `q ≥ 1`.
-/
import WithBV.Explicit3.SApprox

open Real Finset

namespace Young.Explicit3.RM

/-- `θ(x; q, a) = Σ_{p ≤ x, p ≡ a (mod q)} log p`. -/
noncomputable def thetaAP (x : ℝ) (q a : ℕ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % q = a % q), Real.log p

/-- BMOR (1.11). -/
noncomputable def x0 (q : ℕ) : ℝ :=
  if q ≤ 100000 then 8 * 10 ^ 9 else Real.exp (0.03 * Real.sqrt q * Real.log q ^ 3)

/-- BMOR Theorem 1.2 (with c_θ(q) <= c0(q) <= 1/160 and x_θ(q) <= x0(q)). -/
def BMOR12 : Prop :=
  ∀ (q a : ℕ), 3 ≤ q → a.Coprime q → ∀ x : ℝ, x0 q ≤ x →
    |thetaAP x q a - x / (Nat.totient q : ℝ)| < (1 / 160) * x / Real.log x

/-- Appendix A pairs: odd `u ∈ [Y,2Y]`, `v ∈ [2Y,3Y]` with `2u-1`, `2v-1`,
`2(u+2v)-1` prime. -/
noncomputable def pairSet (Y : ℝ) : Finset (ℕ × ℕ) :=
  ((Icc ⌈Y⌉₊ ⌊2 * Y⌋₊) ×ˢ (Icc ⌈2 * Y⌉₊ ⌊3 * Y⌋₊)).filter
    (fun z => Odd z.1 ∧ Odd z.2 ∧ (2 * z.1 - 1).Prime ∧ (2 * z.2 - 1).Prime ∧
      (2 * (z.1 + 2 * z.2) - 1).Prime)

/-- Appendix A, claim: at least `2.20 Y^2/(log Y)^3` pairs once `log log Y ≥ 10^12`. -/
def PairCountHyp : Prop :=
  ∀ Y : ℝ, (10 : ℝ) ^ 12 ≤ Real.log (Real.log Y) →
    2.20 * Y ^ 2 / Real.log Y ^ 3 ≤ (pairSet Y).card

end Young.Explicit3.RM

namespace Young.Explicit3

open RHDirect.Vinogradov RHDirect.Vinogradov.Explicit RM

noncomputable section

/-- The progression sum of the Circle library at an integer is `RM.thetaAP`. -/
theorem cTAP_eq (q r n : ℕ) :
    RHDirect.Stage2DirichletAP.chebyshevThetaAP q r n = thetaAP n q r := by
  unfold RHDirect.Stage2DirichletAP.chebyshevThetaAP thetaAP
  rw [sum_filter]
  rfl

theorem x0_pos (q : ℕ) : 0 < x0 q := by
  unfold x0; split_ifs <;> positivity

/-- The error budget `N/(80 log N) + (√N + X₀)(log N + 1)`. -/
def EB (N : ℕ) (X0 : ℝ) : ℝ :=
  N / (80 * Real.log N) + (Real.sqrt N + X0) * (Real.log N + 1)

theorem EB_nonneg {N : ℕ} {X0 : ℝ} (hX : 0 ≤ X0) : 0 ≤ EB N X0 := by
  unfold EB
  have : 0 ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast h)
  positivity

/-- `|θ(n; q, r) - n/φ(q)| ≤ n (log N + 1)` for `n ≤ N`. -/
theorem theta_err_trivial {q r n N : ℕ} (hq : 1 ≤ q) (hn : n ≤ N) (hN : 1 ≤ N) :
    |RHDirect.Stage2DirichletAP.chebyshevThetaAP q r n - n / q.totient| ≤ n * (Real.log N + 1) := by
  have t0 := chebyshevThetaAP_nonneg q r n
  have t1 := chebyshevThetaAP_le_mul_log (q := q) (r := r) hn hN
  have tq : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have nd : (n : ℝ) / q.totient ≤ n := div_le_self (by positivity) tq
  have nd0 : 0 ≤ (n : ℝ) / q.totient := by positivity
  have lN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [abs_le]; constructor <;> nlinarith

/-- From `BMOR12`, for `q ≥ 3`: `|θ(n; q, r) - n/φ(q)| ≤ EB N X₀` for `n ≤ N`. -/
theorem theta_err_bmor (hB : BMOR12) {q N : ℕ} {X0 : ℝ} (hq3 : 3 ≤ q) (hX : x0 q ≤ X0)
    (hN : 2 ≤ N) (r : ℕ) (hr : Nat.Coprime r q) (n : ℕ) (hn : n ≤ N) :
    |RHDirect.Stage2DirichletAP.chebyshevThetaAP q r n - n / q.totient| ≤ EB N X0 := by
  have X0p : 0 < X0 := lt_of_lt_of_le (x0_pos q) hX
  have Npos : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have lN : 0 < Real.log N := Real.log_pos Npos
  by_cases big : X0 ≤ n ∧ Real.sqrt N ≤ n
  · obtain ⟨b1, b2⟩ := big
    have h := hB q r hq3 hr n (hX.trans b1)
    rw [← cTAP_eq] at h
    have sqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have npos : (0 : ℝ) < n := lt_of_lt_of_le sqrtpos b2
    have ln : Real.log N / 2 ≤ Real.log n := by
      have := Real.log_le_log sqrtpos b2
      rw [Real.log_sqrt (by linarith)] at this; linarith
    have lnpos : 0 < Real.log n := by linarith
    have nN : (n : ℝ) ≤ N := by exact_mod_cast hn
    have step : (1 / 160) * (n : ℝ) / Real.log n ≤ N / (80 * Real.log N) := by
      rw [div_le_div_iff₀ lnpos (by positivity)]
      nlinarith
    have : 0 ≤ (Real.sqrt N + X0) * (Real.log N + 1) := by positivity
    unfold EB
    linarith [h.le]
  · have small : (n : ℝ) ≤ Real.sqrt N + X0 := by
      rcases not_and_or.mp big with h | h
      · push_neg at h; have := Real.sqrt_nonneg (N : ℝ); linarith
      · push_neg at h; linarith
    have tr := theta_err_trivial (q := q) (r := r) (by omega) hn (by omega)
    have l1 : 0 ≤ Real.log (N : ℝ) + 1 := by linarith
    have : (n : ℝ) * (Real.log N + 1) ≤ (Real.sqrt N + X0) * (Real.log N + 1) :=
      mul_le_mul_of_nonneg_right small l1
    unfold EB
    have : 0 ≤ (N : ℝ) / (80 * Real.log N) := by positivity
    linarith

theorem x0_four : x0 4 = 8 * 10 ^ 9 := by unfold x0; norm_num

/-- `θ(n) = θ(n; 4, 1) + θ(n; 4, 3) + log 2` (for `n ≥ 2`), pointwise in the summands. -/
theorem split_four (k : ℕ) (P : ℕ → Prop) [DecidablePred P] (hP : ∀ k, k.Prime → k ≠ 2 → P k) :
    (if k.Prime ∧ P k then Real.log k else 0) =
      (if k.Prime ∧ k ≡ 1 [MOD 4] then Real.log k else 0) +
        (if k.Prime ∧ k ≡ 3 [MOD 4] then Real.log k else 0) +
        (if k = 2 ∧ P 2 then Real.log 2 else 0) := by
  by_cases hk : k.Prime
  · rcases hk.eq_two_or_odd' with rfl | hodd
    · simp [Nat.ModEq, Nat.prime_two]
    · have k2 : k ≠ 2 := by rintro rfl; exact absurd hodd (by decide)
      have hPk := hP k hk k2
      have : k % 4 = 1 ∨ k % 4 = 3 := by
        obtain ⟨m, rfl⟩ := hodd; omega
      rcases this with h | h
      · simp [hk, hPk, Nat.ModEq, h, k2]
      · simp [hk, hPk, Nat.ModEq, h, k2]
  · have k2 : k ≠ 2 := by rintro rfl; exact hk Nat.prime_two
    simp [hk, k2]

/-- From `BMOR12`, for every `q ≥ 1`: `|θ(n; q, r) - n/φ(q)| ≤ 2 EB N X₀ + 1` for `n ≤ N`,
when `X₀ ≥ x0 q` and `X₀ ≥ x0 4`. -/
theorem theta_err_all (hB : BMOR12) {q N : ℕ} {X0 : ℝ} (hq : 1 ≤ q) (hX : x0 q ≤ X0)
    (hX4 : x0 4 ≤ X0) (hN : 2 ≤ N) (r : ℕ) (hr : Nat.Coprime r q) (n : ℕ) (hn : n ≤ N) :
    |RHDirect.Stage2DirichletAP.chebyshevThetaAP q r n - n / q.totient| ≤ 2 * EB N X0 + 1 := by
  have E0 : 0 ≤ EB N X0 := EB_nonneg (le_trans (x0_pos 4).le hX4)
  by_cases hq3 : 3 ≤ q
  · have := theta_err_bmor hB hq3 hX hN r hr n hn
    linarith
  · -- q = 1 or q = 2: split by classes modulo 4
    have e1 := theta_err_bmor hB (q := 4) (by norm_num) hX4 hN 1 (by norm_num) n hn
    have e3 := theta_err_bmor hB (q := 4) (by norm_num) hX4 hN 3 (by norm_num) n hn
    have t4 : (Nat.totient 4 : ℝ) = 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.totient_prime_pow Nat.prime_two (by norm_num)]
      norm_num
    rw [t4] at e1 e3
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have l2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have tq : (q.totient : ℝ) = 1 := by
      interval_cases q <;> simp
    -- the decomposition
    have dec : RHDirect.Stage2DirichletAP.chebyshevThetaAP q r n =
        RHDirect.Stage2DirichletAP.chebyshevThetaAP 4 1 n + RHDirect.Stage2DirichletAP.chebyshevThetaAP 4 3 n +
          (if 2 ≤ n ∧ 2 ≡ r [MOD q] then Real.log 2 else 0) := by
      unfold RHDirect.Stage2DirichletAP.chebyshevThetaAP
      rw [← sum_add_distrib]
      rw [sum_congr rfl (fun k _ => split_four k (fun k => k ≡ r [MOD q]) (fun k hk k2 => by
        interval_cases q
        · exact Nat.modEq_one
        · have : k % 2 = 1 := by
            rcases hk.eq_two_or_odd with h | h
            · exact absurd h k2
            · exact h
          have hr2 : r % 2 = 1 := by
            exact Nat.odd_iff.mp (Nat.coprime_two_right.mp hr)
          unfold Nat.ModEq; omega)), sum_add_distrib]
      congr 1
      rw [Nat.floor_natCast]
      by_cases h2 : 2 ≤ n
      · rw [sum_eq_single 2 (fun b _ hb => by simp [hb]) (fun h => by
          simp at h; omega)]
        simp [h2]
      · rw [sum_eq_zero (fun b hb => by
          simp only [mem_range] at hb
          have : b ≠ 2 := by omega
          simp [this])]
        simp [h2]
    rw [dec, tq, div_one]
    have hif : 0 ≤ (if 2 ≤ n ∧ 2 ≡ r [MOD q] then Real.log 2 else 0) ∧
        (if 2 ≤ n ∧ 2 ≡ r [MOD q] then Real.log 2 else 0) ≤ 1 := by
      split_ifs <;> constructor <;> linarith
    rw [abs_le] at e1 e3 ⊢
    constructor <;> linarith [e1.1, e1.2, e3.1, e3.2, hif.1, hif.2]

end

end Young.Explicit3
