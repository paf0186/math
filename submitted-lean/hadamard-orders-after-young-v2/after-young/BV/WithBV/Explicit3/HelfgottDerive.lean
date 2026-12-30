/- Source: claude-lean-analytic, Young/Explicit3/HelfgottDerive.lean. -/
/-
`HelfgottWeak` from `HelfgottMain`: the two weak forms of Helfgott's Main Theorem used in
smaller-full.tex, Appendix A, derived from the theorem as stated in `Helfgott.lean`
(arXiv:1205.5252v4, (1.1)-(1.4)). The steps are those of the paper: `φ(q) ≥ √(q/2)`,
`R ≤ log 4t`, the first option of the minimum in `L`, and `log x ≥ 4000` for large `q`.
-/
import WithBV.Explicit3.SupC
import WithBV.Explicit3.TotientSq
import WithBV.Explicit3.Final

open Real

namespace Young.Explicit3

noncomputable section

/-- The large-`q` bound: `0.2727 x^{5/6} L^{3/2} + 1218 x^{2/3} L ≤ x^{7/8}` for `L = log x ≥ 4000`. -/
theorem large_q_bound {x : ℝ} (hx : 0 < x) (hL : 4000 ≤ Real.log x) :
    (0.2727 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) +
        1218 * x ^ ((2 : ℝ) / 3) * Real.log x) / x ≤ x ^ (-(1 / 8) : ℝ) := by
  set L := Real.log x
  have L1 : 1 ≤ L := by linarith
  have h32 : L ^ ((3 : ℝ) / 2) ≤ L ^ 2 := by
    have := Real.rpow_le_rpow_of_exponent_le L1 (show (3 : ℝ) / 2 ≤ 2 by norm_num)
    rwa [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have hp : ∀ s : ℝ, x ^ s = Real.exp (L * s) := fun s => Real.rpow_def_of_pos hx s
  have ex : x = Real.exp L := (Real.exp_log hx).symm
  rw [hp, hp, hp, div_le_iff₀ hx]
  -- `1219 L² ≤ e^{L/24}`
  have big : 1219 * L ^ 2 ≤ Real.exp (L / 24) := by
    have e6 := exp_ge_pow (L / 24) (by positivity) 6
    norm_num [Nat.factorial] at e6
    have L4 : (4000 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL 4
    have : (L / 24) ^ 6 / 720 = (L ^ 4 / (24 ^ 6 * 720)) * L ^ 2 := by ring
    have L2 : 0 ≤ L ^ 2 := by positivity
    nlinarith
  have e1 : Real.exp (L * (5 / 6)) = Real.exp (L * (-(1 / 8))) * Real.exp (L / 24) *
      Real.exp (L * (-(1 / 12))) * Real.exp L := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have e2 : Real.exp (L * (2 / 3)) ≤ Real.exp (L * (5 / 6)) := Real.exp_le_exp.mpr (by nlinarith)
  have p1 : 0 ≤ L ^ ((3 : ℝ) / 2) := by positivity
  have hsum : 0.2727 * Real.exp (L * (5 / 6)) * L ^ ((3 : ℝ) / 2) +
      1218 * Real.exp (L * (2 / 3)) * L ≤ 1219 * L ^ 2 * Real.exp (L * (5 / 6)) := by
    have a1 : 0.2727 * Real.exp (L * (5 / 6)) * L ^ ((3 : ℝ) / 2) ≤
        0.2727 * Real.exp (L * (5 / 6)) * L ^ 2 := by
      have := Real.exp_pos (L * (5 / 6)); gcongr
    have a2 : 1218 * Real.exp (L * (2 / 3)) * L ≤ 1218 * Real.exp (L * (5 / 6)) * L ^ 2 := by
      have := Real.exp_pos (L * (2 / 3))
      have : L ≤ L ^ 2 := by nlinarith
      gcongr
    nlinarith [Real.exp_pos (L * (5 / 6))]
  refine hsum.trans ?_
  rw [e1, ← ex]
  have k : Real.exp (L / 24) * Real.exp (L / 24) * Real.exp (L * (-(1 / 12))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have nn : 0 ≤ Real.exp (L * (-(1 / 8))) * Real.exp (L / 24) * Real.exp (L * (-(1 / 12))) * x := by
    positivity
  have s1 := mul_le_mul_of_nonneg_right big nn
  calc 1219 * L ^ 2 * (Real.exp (L * (-(1 / 8))) * Real.exp (L / 24) *
        Real.exp (L * (-(1 / 12))) * x)
      ≤ Real.exp (L / 24) * (Real.exp (L * (-(1 / 8))) * Real.exp (L / 24) *
        Real.exp (L * (-(1 / 12))) * x) := s1
    _ = Real.exp (L * (-(1 / 8))) * x *
        (Real.exp (L / 24) * Real.exp (L / 24) * Real.exp (L * (-(1 / 12)))) := by ring
    _ = Real.exp (L * (-(1 / 8))) * x := by rw [k, mul_one]

theorem log_four_mul_ge {t : ℝ} (ht : 2 ≤ t) : 2 ≤ Real.log (4 * t) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have e1 := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have := Real.exp_pos 1
  nlinarith

set_option maxHeartbeats 2000000 in
/-- The small-`q` bound: Helfgott's (1.2) divided by `x` is at most
`10³ log²(4t) t^{-1/4} + 4 x^{-1/6}`. -/
theorem small_q_bound {x δ : ℝ} {q : ℕ} (hx : 2.16e20 ≤ x) (q1 : 1 ≤ q)
    (hδ : |δ / x| ≤ 1 / (q * (3 / 4 * x ^ ((2 : ℝ) / 3))))
    (hq : (q : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6) :
    ((Rx x (max 2 (|δ| / 4) * q) * Real.log (max 2 (|δ| / 4) * q) + 0.5) /
          Real.sqrt (max 2 (|δ| / 4) * q.totient) * x
        + 2.5 * x / Real.sqrt (max 2 (|δ| / 4) * q)
        + 2 * x / (max 2 (|δ| / 4) * q) * Lx x (max 2 (|δ| / 4)) q
        + 3.2 * x ^ ((5 : ℝ) / 6)) / x ≤
      1000 * Real.log (4 * (max 2 (|δ| / 4) * q)) ^ 2 * (max 2 (|δ| / 4) * q) ^ (-(1 / 4) : ℝ) +
        4 * x ^ (-(1 / 6) : ℝ) := by
  have hx0 : 0 < x := by linarith
  set d0 := max 2 (|δ| / 4) with hd0
  set t := d0 * q with ht
  have d2 : (2 : ℝ) ≤ d0 := le_max_left _ _
  have dδ : |δ| / 4 ≤ d0 := le_max_right _ _
  have qp : (1 : ℝ) ≤ q := by exact_mod_cast q1
  have t2 : 2 ≤ t := by nlinarith
  have t0 : 0 < t := by linarith
  -- `T = x^{1/3}`
  set T := x ^ ((1 : ℝ) / 3) with hT
  have T0 : 0 < T := by positivity
  have T3 : T ^ 3 = x := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have x23 : x ^ ((2 : ℝ) / 3) = T ^ 2 := by
    rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have tT : t ≤ T / 3 := by
    rw [x23, abs_div, abs_of_pos hx0] at hδ
    have q0 : (0 : ℝ) < q := by linarith
    have hδ' : |δ| * (q * (3 / 4 * T ^ 2)) ≤ x := by
      rw [div_le_div_iff₀ hx0 (by positivity)] at hδ; linarith
    rw [← T3] at hδ'
    have : |δ| * q ≤ 4 * T / 3 := by
      have : |δ| * q * (3 / 4 * T ^ 2) ≤ (4 * T / 3) * (3 / 4 * T ^ 2) := by nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    rcases le_total 2 (|δ| / 4) with hm | hm
    · rw [ht, hd0, max_eq_right hm]; nlinarith
    · rw [ht, hd0, max_eq_left hm]; linarith
  -- logarithms
  set ℓ := Real.log (4 * t) with hℓ
  have ℓ2 : 2 ≤ ℓ := log_four_mul_ge t2
  have lt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have ltℓ : Real.log t ≤ ℓ := Real.log_le_log t0 (by linarith)
  -- `R ≤ ℓ`
  have hD : 1 ≤ Real.log (9 * T / (2.004 * t)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have e1 := Real.exp_one_lt_d9
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have y0 : 0 ≤ Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) :=
    div_nonneg (by linarith) (by linarith)
  have hR0 : 0 ≤ Rx x t := by
    unfold Rx
    rw [← hT]
    have : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t)))) :=
      Real.log_nonneg (by linarith)
    linarith
  have hR : Rx x t ≤ ℓ := by
    unfold Rx
    rw [← hT]
    have y1 : Real.log (4 * t) / (2 * Real.log (9 * T / (2.004 * t))) ≤ ℓ / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + Real.log (4 * t) /
      (2 * Real.log (9 * T / (2.004 * t))))
    linarith
  -- `u = t^{1/4}`
  set u := t ^ ((1 : ℝ) / 4) with hu
  have u0 : 0 < u := by positivity
  have u4 : u ^ 4 = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num
  have u1 : 1 ≤ u := by
    by_contra h; push_neg at h
    have : u ^ 4 < 1 := pow_lt_one₀ u0.le h (by norm_num)
    linarith
  have sqt : Real.sqrt t = u ^ 2 := by
    rw [← u4, show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have tneg : t ^ (-(1 / 4) : ℝ) = u⁻¹ := by
    rw [Real.rpow_neg t0.le]
  -- totient facts
  have hφ := (ScoutTotient.le_two_mul_totient_sq q).1
  have hφR : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by exact_mod_cast hφ
  have φ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have sφ : u ≤ Real.sqrt (d0 * q.totient) := by
    have : u ^ 2 ≤ d0 * q.totient := by
      have h1 : t ≤ (d0 * q.totient) ^ 2 := by
        have q0 : (0 : ℝ) ≤ q := by linarith
        have k1 := mul_le_mul_of_nonneg_left hφR (by positivity : (0 : ℝ) ≤ d0 ^ 2)
        have k2 : 0 ≤ (d0 - 2) * d0 * q := mul_nonneg (mul_nonneg (by linarith) (by linarith)) q0
        rw [ht]; nlinarith
      have h2 : (u ^ 2) ^ 2 ≤ (d0 * q.totient) ^ 2 := by rw [show (u ^ 2) ^ 2 = u ^ 4 by ring, u4]
                                                         exact h1
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h2
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq u0.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt this
  have qφ : (q : ℝ) / q.totient ≤ u ^ 2 := by
    rw [div_le_iff₀ φ0]
    have h2q : 2 * (q : ℝ) ≤ t := by rw [ht]; nlinarith
    have : (q : ℝ) ^ 2 ≤ (u ^ 2 * q.totient) ^ 2 := by
      have e : (u ^ 2 * q.totient) ^ 2 = t * (q.totient : ℝ) ^ 2 := by
        rw [mul_pow, show (u ^ 2) ^ 2 = u ^ 4 by ring, u4]
      rw [e]
      have q0 : (0 : ℝ) ≤ q := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hφR q0,
        mul_le_mul_of_nonneg_right h2q (by positivity : (0 : ℝ) ≤ (q.totient : ℝ) ^ 2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp this
  -- `L ≤ u² (13/4 log t + 80/9) + 80/9 log t + 111/5`
  have ld : 0 ≤ Real.log d0 := Real.log_nonneg (by linarith)
  have lq : 0 ≤ Real.log q := Real.log_nonneg qp
  have ltq : Real.log t = Real.log d0 + Real.log q := Real.log_mul (by positivity) (by positivity)
  have hL : Lx x d0 q ≤ u ^ 2 * (13 / 4 * Real.log t + 80 / 9) + 80 / 9 * Real.log t + 111 / 5 := by
    unfold Lx
    have l1 : Real.log (d0 ^ ((7 : ℝ) / 4) * (q : ℝ) ^ ((13 : ℝ) / 4)) =
        7 / 4 * Real.log d0 + 13 / 4 * Real.log q := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_rpow (by positivity)]
    have l2 : Real.log ((q : ℝ) ^ ((80 : ℝ) / 9) * d0 ^ ((16 : ℝ) / 9)) =
        80 / 9 * Real.log q + 16 / 9 * Real.log d0 := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_rpow (by positivity)]
    rw [l1, l2]
    have m : min ((7 / 4 * Real.log d0 + 13 / 4 * Real.log q + 80 / 9) / ((q.totient : ℝ) / q))
        (5 / 6 * Real.log x + 50 / 9) ≤
        (7 / 4 * Real.log d0 + 13 / 4 * Real.log q + 80 / 9) / ((q.totient : ℝ) / q) :=
      min_le_left _ _
    have a1 : (7 / 4 * Real.log d0 + 13 / 4 * Real.log q + 80 / 9) / ((q.totient : ℝ) / q) ≤
        u ^ 2 * (13 / 4 * Real.log t + 80 / 9) := by
      rw [div_div_eq_mul_div, mul_div_assoc]
      have : 7 / 4 * Real.log d0 + 13 / 4 * Real.log q + 80 / 9 ≤ 13 / 4 * Real.log t + 80 / 9 := by
        rw [ltq]; linarith
      calc (7 / 4 * Real.log d0 + 13 / 4 * Real.log q + 80 / 9) * ((q : ℝ) / q.totient)
          ≤ (13 / 4 * Real.log t + 80 / 9) * u ^ 2 :=
            mul_le_mul this qφ (by positivity) (by positivity)
        _ = _ := by ring
    have a2 : 80 / 9 * Real.log q + 16 / 9 * Real.log d0 ≤ 80 / 9 * Real.log t := by
      rw [ltq]; linarith
    linarith
  -- assemble
  have x56 : x ^ ((5 : ℝ) / 6) / x = x ^ (-(1 / 6) : ℝ) := by
    rw [div_eq_iff hx0.ne', ← Real.rpow_add_one hx0.ne']; norm_num
  have sqd : Real.sqrt (d0 * q) = u ^ 2 := by rw [← ht, sqt]
  rw [sqd, tneg, add_div, add_div, add_div]
  have p1 : (Rx x t * Real.log t + 0.5) / Real.sqrt (d0 * q.totient) * x / x ≤ (ℓ ^ 2 + 0.5) / u := by
    rw [mul_div_assoc, div_self hx0.ne', mul_one]
    have num : Rx x t * Real.log t + 0.5 ≤ ℓ ^ 2 + 0.5 := by nlinarith
    have n0 : 0 ≤ Rx x t * Real.log t + 0.5 := by positivity
    calc (Rx x t * Real.log t + 0.5) / Real.sqrt (d0 * q.totient)
        ≤ (Rx x t * Real.log t + 0.5) / u := div_le_div_of_nonneg_left n0 u0 sφ
      _ ≤ (ℓ ^ 2 + 0.5) / u := div_le_div_of_nonneg_right num u0.le
  have p2 : 2.5 * x / u ^ 2 / x ≤ 2.5 / u := by
    rw [div_div, mul_comm (u ^ 2) x, ← div_div, mul_div_assoc, div_self hx0.ne', mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) u0 (by nlinarith)
  have p3 : 2 * x / t * Lx x d0 q / x ≤ 56 * ℓ / u := by
    have e : 2 * x / t * Lx x d0 q / x = 2 * Lx x d0 q / u ^ 4 := by
      rw [u4]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) u0]
    have u3 : u ≤ u ^ 3 := by nlinarith
    have u2 : u ^ 2 * u ≤ u ^ 4 := by nlinarith
    have h1 : 2 * Lx x d0 q * u ≤ 2 * (u ^ 2 * (13 / 4 * Real.log t + 80 / 9) + 80 / 9 * Real.log t
        + 111 / 5) * u := by nlinarith
    have h2 : 2 * (u ^ 2 * (13 / 4 * Real.log t + 80 / 9) + 80 / 9 * Real.log t + 111 / 5) * u ≤
        56 * ℓ * u ^ 4 := by
      have c1 : 13 / 4 * Real.log t + 80 / 9 ≤ 7.7 * ℓ := by linarith
      have c2 : 80 / 9 * Real.log t + 111 / 5 ≤ 20.1 * ℓ := by linarith
      have : u ^ 2 * (13 / 4 * Real.log t + 80 / 9) * u ≤ 7.7 * ℓ * u ^ 4 := by
        have := mul_le_mul_of_nonneg_left c1 (by positivity : (0 : ℝ) ≤ u ^ 2 * u)
        nlinarith
      have : (80 / 9 * Real.log t + 111 / 5) * u ≤ 20.1 * ℓ * u ^ 4 := by
        have := mul_le_mul_of_nonneg_right c2 u0.le
        have : ℓ * u ≤ ℓ * u ^ 4 := by
          have : u ≤ u ^ 4 := by nlinarith
          exact mul_le_mul_of_nonneg_left this (by linarith)
        nlinarith
      nlinarith
    linarith
  have p4 : 3.2 * x ^ ((5 : ℝ) / 6) / x = 3.2 * x ^ (-(1 / 6) : ℝ) := by
    rw [mul_div_assoc, x56]
  rw [p4]
  have xp : 0 ≤ x ^ (-(1 / 6) : ℝ) := by positivity
  have fin : (ℓ ^ 2 + 0.5) / u + 2.5 / u + 56 * ℓ / u ≤ 1000 * ℓ ^ 2 * u⁻¹ := by
    have e : (ℓ ^ 2 + 0.5) / u + 2.5 / u + 56 * ℓ / u = (ℓ ^ 2 + 0.5 + 2.5 + 56 * ℓ) * u⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    rw [e]
    have : ℓ ^ 2 + 0.5 + 2.5 + 56 * ℓ ≤ 1000 * ℓ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr u0.le)
    linarith
  linarith

/-- The two weak forms used in Appendix A follow from Helfgott's Main Theorem as stated. -/
theorem helfgottWeak_of_main (H : HelfgottMain) : HelfgottWeak := by
  intro x hx hlx α δ a q ⟨q1, cop, ⟨k, hk⟩, hδ, hqQ⟩
  have hx0 : 0 < x := by linarith
  have q0 : (q : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ q := by exact_mod_cast q1
                              linarith
  have h2 : 2 * α = ((a + k * q : ℤ) : ℝ) / q + δ / x := by
    rw [hk]; push_cast; field_simp; ring
  have hg : Int.gcd (a + k * q) q = 1 := by
    rw [Int.gcd_add_mul_right_left]; exact Int.isCoprime_iff_gcd_eq_one.mp cop
  obtain ⟨hs, hl⟩ := H x (by norm_num at hx ⊢; linarith) α δ (a + k * q) q q1 hqQ hg h2 hδ
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · have b := hs hq
    refine le_trans ?_ (small_q_bound hx q1 hδ hq)
    exact div_le_div_of_nonneg_right b hx0.le
  · have b := hl hq
    refine le_trans ?_ (large_q_bound hx0 hlx)
    exact div_le_div_of_nonneg_right b hx0.le

/-- Appendix A from BMOR Theorem 1.2 and Helfgott's Main Theorem, both as stated. -/
theorem pairCountPos_of_main (hB : RM.BMOR12) (H : HelfgottMain) : PairCountPos :=
  pairCountPos hB (helfgottWeak_of_main H)

end

end Young.Explicit3
