/- Source: claude-lean-analytic, Young/Explicit3/SupC.lean. -/
/-
smaller-full.tex, Appendix A, "Outside the central arcs": the bound for the smoothed prime
sum off the arcs of level `T`, from the two weak forms of Helfgott's Main Theorem that the
paper uses. Those two forms are stated here as the hypothesis `HelfgottWeak`, in the shape of
claude-lean-scout's `Scout.helfgott_draft_small_q` / `helfgott_draft_large_q`
(~/young-work/lean-scout/lean/Scout/HelfgottDraft.lean), which derive them from Helfgott's
Theorem 3.1.1 under `PlattGRH`.
-/
import WithBV.Explicit3.Helfgott
import WithBV.Explicit3.Translate
import WithBV.Circle.VinogradovMinorArcBound

open Real Finset

namespace Young.Explicit3

noncomputable section

/-- lean-scout's `Approx2`: `2α = a/q + δ/x` modulo one, with `|δ/x| ≤ 1/(q Q₀)`, `q ≤ Q₀`. -/
def Approx2 (α x δ : ℝ) (a : ℤ) (q : ℕ) (Q₀ : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (∃ k : ℤ, 2 * α = a / q + δ / x + k) ∧
    |δ / x| ≤ 1 / (q * Q₀) ∧ (q : ℝ) ≤ Q₀

/-- The two weak consequences of Helfgott's Main Theorem used in Appendix A: with
`t = q max(2, |δ|/4)`, `|S_η(α,x)|/x ≤ 10³ log²(4t) t^{-1/4} + 4 x^{-1/6}` for
`q ≤ x^{1/3}/6`, and `≤ x^{-1/8}` for larger `q`. A hypothesis. -/
def HelfgottWeak : Prop :=
  ∀ x : ℝ, 2.16e20 ≤ x → 4000 ≤ Real.log x → ∀ (α δ : ℝ) (a : ℤ) (q : ℕ),
    Approx2 α x δ a q (3 / 4 * x ^ (2 / 3 : ℝ)) →
    ((q : ℝ) ≤ x ^ (1 / 3 : ℝ) / 6 →
      ‖Seta α x‖ / x ≤
        1000 * Real.log (4 * (max 2 (|δ| / 4) * q)) ^ 2 * (max 2 (|δ| / 4) * q) ^ (-(1 / 4) : ℝ) +
          4 * x ^ (-(1 / 6) : ℝ)) ∧
    (x ^ (1 / 3 : ℝ) / 6 < q → ‖Seta α x‖ / x ≤ x ^ (-(1 / 8) : ℝ))

/-- `log²(4t) t^{-1/4} ≤ t^{-1/5}` once `log t ≥ 4000`. -/
theorem log_sq_decay {t : ℝ} (t0 : 0 < t) (ht : 4000 ≤ Real.log t) :
    Real.log (4 * t) ^ 2 * t ^ (-(1 / 4) : ℝ) ≤ t ^ (-(1 / 5) : ℝ) := by
  set L := Real.log t
  have l4 : Real.log (4 * t) = Real.log 4 + L := Real.log_mul (by norm_num) t0.ne'
  have log4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have log4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have up : Real.log (4 * t) ^ 2 ≤ 4 * L ^ 2 := by
    rw [l4]; nlinarith
  have split : t ^ (-(1 / 5) : ℝ) = t ^ (-(1 / 4) : ℝ) * t ^ ((1 / 20) : ℝ) := by
    rw [← Real.rpow_add t0]; norm_num
  have ex : 4 * L ^ 2 ≤ t ^ ((1 / 20) : ℝ) := by
    rw [Real.rpow_def_of_pos t0]
    have h := Real.pow_div_factorial_le_exp (L * (1 / 20)) (by linarith) 4
    have f : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [f] at h
    have : 4 * L ^ 2 ≤ (L * (1 / 20)) ^ 4 / 24 := by
      rw [le_div_iff₀ (by norm_num)]
      have e4 : (L * (1 / 20)) ^ 4 = L ^ 2 * L ^ 2 / 160000 := by ring
      have hL2 : 16000000 ≤ L ^ 2 := by nlinarith
      rw [e4]
      nlinarith [sq_nonneg L]
    linarith
  have tp : 0 < t ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos t0 _
  rw [split]
  calc Real.log (4 * t) ^ 2 * t ^ (-(1 / 4) : ℝ) ≤ 4 * L ^ 2 * t ^ (-(1 / 4) : ℝ) :=
        mul_le_mul_of_nonneg_right up tp.le
    _ ≤ t ^ ((1 / 20) : ℝ) * t ^ (-(1 / 4) : ℝ) := mul_le_mul_of_nonneg_right ex tp.le
    _ = _ := mul_comm _ _

/-- `z^{-c} ≤ T^{-1/5}` for `c ≥ 1/10` when `2 log T ≤ log z`. -/
theorem rpow_neg_le {T z c : ℝ} (T0 : 0 < T) (z0 : 0 < z) (lT : 0 ≤ Real.log T)
    (hTz : 2 * Real.log T ≤ Real.log z) (hc : 1 / 10 ≤ c) :
    z ^ (-c) ≤ T ^ (-(1 / 5) : ℝ) := by
  rw [Real.rpow_def_of_pos z0, Real.rpow_def_of_pos T0, Real.exp_le_exp]
  nlinarith

/-- The off-arc bound at one scale: for `α` off the arcs of level `T` (radius `T/Y`) and
`Y ≤ z`, `|S_η(-α, z)| ≤ 2004 z T^{-1/5}`. -/
theorem seta_off_arc (H : HelfgottWeak) {T : ℕ} {Y z α : ℝ} (hY : 0 < Y) (hzY : Y ≤ z)
    (hz : 2.16e20 ≤ z) (hlz : 4000 ≤ Real.log z) (hT : 4001 ≤ Real.log T)
    (hTz : 2 * Real.log T ≤ Real.log z) (hα : α ∉ Arc T Y) :
    ‖Seta (-α) z‖ ≤ 2004 * z * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
  have z0 : 0 < z := by linarith
  have T0 : (0 : ℝ) < T := by
    by_contra h; push_neg at h
    have : (T : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg _)
    rw [this, Real.log_zero] at hT; linarith
  have lT : 0 ≤ Real.log T := by linarith
  set Q := 3 / 4 * z ^ (2 / 3 : ℝ) with hQ
  have Q1 : 1 ≤ Q := by
    have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) ≤ z ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    have e8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
      rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hQ]; linarith
  obtain ⟨q, hq1, hqQ, a, hcop, happ⟩ := RHDirect.Vinogradov.dirichlet_approximation (-2 * α) Q Q1
  set δ := z * (-2 * α - a / q) with hδ
  have q0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have dz : δ / z = -2 * α - a / q := by rw [hδ]; field_simp
  have approx : Approx2 (-α) z δ a q Q := by
    refine ⟨hq1, ?_, ⟨0, ?_⟩, ?_, hqQ⟩
    · rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using hcop
    · rw [dz]; push_cast; ring
    · rw [dz]; exact happ
  obtain ⟨hs, hl⟩ := H z hz hlz (-α) δ a q approx
  have Tz6 := rpow_neg_le T0 z0 lT hTz (show (1 / 10 : ℝ) ≤ 1 / 6 by norm_num)
  have Tz8 := rpow_neg_le T0 z0 lT hTz (show (1 / 10 : ℝ) ≤ 1 / 8 by norm_num)
  have Tp : 0 < (T : ℝ) ^ (-(1 / 5) : ℝ) := Real.rpow_pos_of_pos T0 _
  suffices h : ‖Seta (-α) z‖ / z ≤ 2004 * (T : ℝ) ^ (-(1 / 5) : ℝ) by
    rw [div_le_iff₀ z0] at h; linarith
  by_cases hq : (q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6
  · have b := hs hq
    set t := max 2 (|δ| / 4) * q with ht
    have m2 : 2 ≤ max 2 (|δ| / 4) := le_max_left _ _
    have md : |δ| / 4 ≤ max 2 (|δ| / 4) := le_max_right _ _
    have tbig : (T : ℝ) / 2 ≤ t := by
      by_contra hlt; push_neg at hlt
      apply hα
      have h2q : 2 * (q : ℝ) ≤ T / 2 := by nlinarith
      have hdq : |δ| * q ≤ 2 * T := by nlinarith
      refine ⟨2 * q, by omega, ?_, -a, ?_⟩
      · have : ((2 * q : ℕ) : ℝ) ≤ T := by push_cast; linarith
        exact_mod_cast this
      · have eq : α - ((-a : ℤ) : ℝ) / ((2 * q : ℕ) : ℝ) = -(δ / z) / 2 := by
          rw [dz]; push_cast; field_simp; ring
        rw [eq, abs_div, abs_neg, abs_div, abs_of_pos z0, abs_two]
        have hd : |δ| ≤ 2 * T := by
          have : |δ| * 1 ≤ |δ| * q :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hq1) (abs_nonneg δ)
          linarith
        rw [div_div, div_le_div_iff₀ (by positivity) hY]
        nlinarith
    have T2 : 0 < (T : ℝ) / 2 := by positivity
    have t0 : 0 < t := lt_of_lt_of_le T2 tbig
    have lt : 4000 ≤ Real.log t := by
      have : Real.log ((T : ℝ) / 2) ≤ Real.log t := Real.log_le_log T2 tbig
      rw [Real.log_div T0.ne' (by norm_num)] at this
      have : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have dec := log_sq_decay t0 lt
    have mono : t ^ (-(1 / 5) : ℝ) ≤ ((T : ℝ) / 2) ^ (-(1 / 5) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos T2 tbig (by norm_num)
    have half : ((T : ℝ) / 2) ^ (-(1 / 5) : ℝ) ≤ 2 * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
      rw [Real.div_rpow T0.le (by norm_num)]
      have : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 5) : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (show (-1 : ℝ) ≤ -(1 / 5) by norm_num)
        rw [Real.rpow_neg_one] at this; linarith
      have p2 : 0 < (2 : ℝ) ^ (-(1 / 5) : ℝ) := by positivity
      rw [div_le_iff₀ p2]
      nlinarith
    calc ‖Seta (-α) z‖ / z
        ≤ 1000 * Real.log (4 * t) ^ 2 * t ^ (-(1 / 4) : ℝ) + 4 * z ^ (-(1 / 6) : ℝ) := b
      _ ≤ 1000 * (2 * (T : ℝ) ^ (-(1 / 5) : ℝ)) + 4 * (T : ℝ) ^ (-(1 / 5) : ℝ) := by
          have : Real.log (4 * t) ^ 2 * t ^ (-(1 / 4) : ℝ) ≤ 2 * (T : ℝ) ^ (-(1 / 5) : ℝ) :=
            dec.trans (mono.trans half)
          rw [mul_assoc]
          linarith
      _ = 2004 * (T : ℝ) ^ (-(1 / 5) : ℝ) := by ring
  · push_neg at hq
    have := hl hq
    linarith

end

end Young.Explicit3
