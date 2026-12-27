/- Source: claude-review-cutoff, ReviewMoments.lean. -/
import Young.Smaller
import Young.Reciprocals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# MomentEstimates on the explicit range (claude-review-cutoff)

The explicit cutoff of smaller-full.tex rests on effective prime counts.
The Lean proofs of Siegel-Walfisz and PNT in progressions available here
are ineffective (existential constants), so they cannot reach the
explicit range. We state the effective inputs the paper cites as named
hypotheses, faithfully, and deduce the paper's lemmas from them.

* `BMOR12`: Bennett-Martin-O'Bryant-Rechnitzer, Theorem 1.2 with the
  bounds c0(q) <= 1/160 and x0(q) of (1.10)-(1.11).
-/

open Real Finset

namespace ReviewMoments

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

/-- Primes in `(V, 2V]` in the class `a mod k`. -/
noncomputable def progPrimes (V : ℝ) (k a : ℕ) : Finset ℕ :=
  (Ioc ⌊V⌋₊ ⌊2 * V⌋₊).filter (fun p => p.Prime ∧ p % k = a % k)

lemma theta_split (V : ℝ) (hV : 0 ≤ V) (k a : ℕ) :
    thetaAP (2 * V) k a - thetaAP V k a = ∑ p ∈ progPrimes V k a, Real.log p := by
  unfold thetaAP progPrimes
  have hle : ⌊V⌋₊ ≤ ⌊2 * V⌋₊ := Nat.floor_le_floor (by linarith)
  have hsplit : (range (⌊2 * V⌋₊ + 1)) = range (⌊V⌋₊ + 1) ∪ Ioc ⌊V⌋₊ ⌊2 * V⌋₊ := by
    ext n; simp only [mem_range, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (range (⌊V⌋₊ + 1)) (Ioc ⌊V⌋₊ ⌊2 * V⌋₊) := by
    rw [Finset.disjoint_left]; intro n h1 h2; simp only [mem_range, mem_Ioc] at h1 h2; omega
  rw [hsplit, filter_union, sum_union (disjoint_filter_filter hdisj)]
  ring

/-- log k ≤ 12 k^(1/12) for k ≥ 1 (from log x ≤ x^ε/ε). -/
lemma log_le_twelfth (x : ℝ) (hx : 0 < x) : Real.log x ≤ 12 * x ^ ((1 : ℝ) / 12) := by
  have := Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 12)
  rw [div_eq_mul_inv, show ((1 : ℝ) / 12)⁻¹ = 12 by norm_num] at this
  linarith

/-- The threshold x0(k) is met for k ≤ 5 sqrt(log V), log V ≥ 10^12. -/
lemma x0_le (V : ℝ) (L : ℝ) (hL : L = Real.log V) (hL12 : (10 : ℝ) ^ 12 ≤ L) (hV : 0 < V)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : (k : ℝ) ≤ 5 * Real.sqrt L) : x0 k ≤ V := by
  unfold x0
  split_ifs with h
  · have : (8 * 10 ^ 9 : ℝ) ≤ Real.exp L := by
      calc (8 * 10 ^ 9 : ℝ) ≤ 1 + L := by linarith
        _ ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    rw [hL, Real.exp_log hV] at this; exact this
  · rw [← Real.exp_log hV, Real.exp_le_exp, ← hL]
    have kpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have L0 : 0 < L := by linarith
    -- t = k^(1/4), u = L^(1/8) as nested square roots
    set t := Real.sqrt (Real.sqrt k) with ht
    set u := Real.sqrt (Real.sqrt (Real.sqrt L)) with hu
    have t0 : 0 < t := by positivity
    have u0 : 0 < u := by positivity
    have t2 : t ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg _)
    have t4 : t ^ 4 = k := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, t2, Real.sq_sqrt kpos.le]
    have u2 : u ^ 2 = Real.sqrt (Real.sqrt L) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have u4 : u ^ 4 = Real.sqrt L := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, u2, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have u8 : u ^ 8 = L := by
      rw [show u ^ 8 = (u ^ 4) ^ 2 by ring, u4, Real.sq_sqrt L0.le]
    -- log k = 4 log t < 4 t
    have hlogk : Real.log k ≤ 4 * t := by
      rw [← t4, Real.log_pow]; push_cast
      have := Real.log_le_sub_one_of_pos t0; linarith
    have hlog0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
    -- t ≤ 1.5 u from t^4 = k ≤ 5 sqrt L = 5 u^4
    have htu : t ≤ 1.5 * u := by
      have h1 : t ^ 4 ≤ (1.5 * u) ^ 4 := by
        rw [t4]; nlinarith [u4, pow_pos u0 4]
      exact (pow_le_pow_iff_left₀ t0.le (by positivity) (by norm_num)).mp h1
    -- u^3 ≥ 15 since u^8 = L ≥ 10^12
    have hu3 : 15 ≤ u ^ 3 := by
      by_contra hc; push_neg at hc
      have : u ^ 8 < 15 ^ 3 := by
        have hu1 : u ^ 8 ≤ (u ^ 3) ^ 3 := by
          rw [← pow_mul]
          rcases le_or_gt 1 u with h | h
          · exact pow_le_pow_right₀ h (by norm_num)
          · have : u ^ 8 ≤ 1 := pow_le_one₀ u0.le h.le; nlinarith [pow_pos u0 9]
        have : (u ^ 3) ^ 3 < 15 ^ 3 := pow_lt_pow_left₀ hc (by positivity) (by norm_num)
        linarith
      nlinarith
    have hsk : Real.sqrt k = t ^ 2 := t2.symm
    have hcube : Real.log k ^ 3 ≤ (4 * t) ^ 3 := pow_le_pow_left₀ hlog0 hlogk 3
    calc 0.03 * Real.sqrt k * Real.log k ^ 3 ≤ 0.03 * t ^ 2 * (4 * t) ^ 3 := by
          rw [hsk]; exact mul_le_mul_of_nonneg_left hcube (by positivity)
      _ = 1.92 * t ^ 5 := by ring
      _ ≤ 1.92 * (1.5 * u) ^ 5 := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le htu 5) (by norm_num)
      _ ≤ L := by rw [← u8]; nlinarith [pow_pos u0 5]

/-- smaller-full.tex Appendix C, "Prime progressions": from BMOR Thm 1.2,
for `V ≥ exp(10^12)`, `4 ≤ k ≤ 5 sqrt(log V)` and a reduced class, at
least `.99 V/(φ(k) log V)` primes in `(V, 2V]`. -/
theorem progression_lower (bmor : BMOR12) (V : ℝ) (hV : Real.exp (10 ^ 12) ≤ V)
    (k a : ℕ) (hk4 : 4 ≤ k) (hk : (k : ℝ) ≤ 5 * Real.sqrt (Real.log V))
    (ha : a.Coprime k) :
    0.99 * V / ((Nat.totient k : ℝ) * Real.log V) ≤ (progPrimes V k a).card := by
  set L := Real.log V with hLdef
  have Vpos : 0 < V := lt_of_lt_of_le (Real.exp_pos _) hV
  have hL12 : (10 : ℝ) ^ 12 ≤ L := by
    rw [hLdef, ← Real.exp_le_exp, Real.exp_log Vpos]; exact hV
  have L0 : 0 < L := by linarith
  have hx1 : x0 k ≤ V := x0_le V L hLdef hL12 Vpos k (by omega) hk
  have hx2 : x0 k ≤ 2 * V := by linarith
  have b1 := bmor k a (by omega) ha V hx1
  have b2 := bmor k a (by omega) ha (2 * V) hx2
  have hlog2 : Real.log (2 * V) = Real.log 2 + L := by
    rw [Real.log_mul (by norm_num) Vpos.ne']
  have l2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have l2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have L2pos : 0 < Real.log (2 * V) := by rw [hlog2]; linarith
  set φ : ℝ := ((Nat.totient k : ℕ) : ℝ) with hφ
  have φpos : (1 : ℝ) ≤ φ := by
    rw [hφ]; exact_mod_cast Nat.totient_pos.mpr (by omega)
  have φle : φ ≤ k := by rw [hφ]; exact_mod_cast Nat.totient_le k
  -- θ difference
  have hθ : V / φ - 3 * V / (160 * L) ≤ ∑ p ∈ progPrimes V k a, Real.log p := by
    rw [← theta_split V Vpos.le k a]
    have e1 := (abs_lt.mp b1)
    have e2 := (abs_lt.mp b2)
    have : (1 / 160) * (2 * V) / Real.log (2 * V) ≤ 2 * V / (160 * L) := by
      rw [div_le_div_iff₀ L2pos (by positivity), hlog2]; nlinarith
    have : (1 / 160) * V / L = V / (160 * L) := by field_simp
    have : 2 * V / φ = 2 * (V / φ) := by ring
    have : 3 * V / (160 * L) = 2 * V / (160 * L) + V / (160 * L) := by ring
    linarith
  -- each log p ≤ log(2V)
  have hsum : ∑ p ∈ progPrimes V k a, Real.log p ≤ (progPrimes V k a).card * Real.log (2 * V) := by
    rw [← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro p hp
    simp only [progPrimes, mem_filter, mem_Ioc] at hp
    have p0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
    apply Real.log_le_log p0
    have : (p : ℝ) ≤ ⌊2 * V⌋₊ := by exact_mod_cast hp.1.2
    exact this.trans (Nat.floor_le (by linarith))
  -- 3φ/(160 L) ≤ 1/1000
  have hsq : Real.sqrt L ≤ L / 10 ^ 6 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (10 : ℝ) ^ 12 * L ≤ L * L := by nlinarith
    nlinarith
  have hsmall : 3 * φ ≤ L / 1000 * 160 := by nlinarith
  have hcard : 0.99 * V / (φ * L) * Real.log (2 * V) ≤ V / φ - 3 * V / (160 * L) := by
    rw [hlog2]
    have key : 0.99 * (Real.log 2 + L) * (160 * L) ≤ (160 * L - 3 * φ) * L := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rw [show (V / φ - 3 * V / (160 * L)) * (φ * L) = V * ((160 * L - 3 * φ) * L) / (160 * L) by
      field_simp]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key Vpos.le]
  have := hcard.trans (hθ.trans hsum)
  exact le_of_mul_le_mul_right (by linarith) L2pos

end ReviewMoments
