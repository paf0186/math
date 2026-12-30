/-
The li-integral form of young-lean's `Reciprocals.SiegelWalfisz`, from
`MediumPNT` of the PrimeNumberTheoremAnd fork pinned by
kimihiro64/bombieri-vinogradov (Apache-2.0, Kontorovich-Tao project) and
`dyadicRelative`.
-/
import WithBV.Dyadic
import Young.Reciprocals
import PrimeNumberTheoremAnd.MediumPNT

open Filter Finset Real Asymptotics
open scoped Chebyshev Classical

namespace Young.Analytic

theorem exp_le_inv_log_pow {c : ℝ} (hc : 0 < c) (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, Real.exp (-c * Real.log x ^ ((1:ℝ)/10)) ≤ 1 / Real.log x ^ A := by
  have hu : Tendsto (fun x : ℝ => c * Real.log x ^ ((1:ℝ)/10)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop).const_mul_atTop hc
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero (10*A)).comp hu
  have cp : 0 < c ^ (10*A) := by positivity
  filter_upwards [h.eventually (ge_mem_nhds cp), tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx L1
  simp only [Function.comp] at hx
  have L0 : 0 ≤ Real.log x := by linarith
  have pw : (c * Real.log x ^ ((1:ℝ)/10)) ^ (10*A) = c ^ (10*A) * Real.log x ^ A := by
    rw [mul_pow, ← Real.rpow_natCast (Real.log x ^ ((1:ℝ)/10)), ← Real.rpow_mul L0]
    congr 1
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [pw, neg_mul_eq_neg_mul] at hx
  have LA : 0 < Real.log x ^ A := by positivity
  rw [le_div_iff₀ LA]
  have : c ^ (10*A) * (Real.log x ^ A * Real.exp (-c * Real.log x ^ ((1:ℝ)/10))) ≤
      c ^ (10*A) * 1 := by linarith
  nlinarith [le_of_mul_le_mul_left this cp]

theorem sqrt_log_small (A : ℕ) :
    ∀ᶠ x : ℝ in atTop, 2 * √x * Real.log x ≤ x / Real.log x ^ A := by
  have ε : (0:ℝ) < 1 / 2^(A+2) := by positivity
  have o := (isLittleO_pow_log_id_atTop (n := A+1)).bound ε
  filter_upwards [tendsto_sqrt_atTop.eventually o, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with x hx L1 x1
  have L0 : 0 < Real.log x := by linarith
  have s0 : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have ls : Real.log √x = Real.log x / 2 := by
    rw [Real.log_sqrt (by linarith)]
  simp only [ls, id, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity), abs_of_nonneg s0.le, div_pow] at hx
  have key : 2 * Real.log x ^ (A+1) ≤ √x := by
    have : Real.log x ^ (A+1) ≤ 2^(A+1) * (1 / 2^(A+2) * √x) := by
      rw [div_le_iff₀ (by positivity)] at hx; linarith
    rw [pow_succ 2 (A+1)] at this
    field_simp at this ⊢
    linarith
  rw [le_div_iff₀ (by positivity)]
  have sq : √x * √x = x := Real.mul_self_sqrt (by linarith)
  calc 2 * √x * Real.log x * Real.log x ^ A = √x * (2 * Real.log x ^ (A+1)) := by ring
    _ ≤ √x * √x := by gcongr
    _ = x := sq

/-- `|θ(t) - t| ≤ E t / (log t)^A` for large `t`. -/
theorem thetaPNT (A : ℕ) : ∃ E T : ℝ, 0 ≤ E ∧ 2 ≤ T ∧
    ∀ t ≥ T, |θ t - t| ≤ E * t / Real.log t ^ A := by
  obtain ⟨c, hc, hO⟩ := MediumPNT
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hC.and ((exp_le_inv_log_pow hc A).and
    ((sqrt_log_small A).and (tendsto_log_atTop.eventually_ge_atTop 1))))
  refine ⟨|C| + 1, max T 2, by positivity, le_max_right _ _, fun t ht => ?_⟩
  obtain ⟨b, e, s, L1⟩ := hT t (le_of_max_le_left ht)
  have t0 : 0 < t := by linarith [le_max_right T 2]
  have LA : 0 < Real.log t ^ A := by positivity
  simp only [Pi.sub_apply, id, Real.norm_eq_abs] at b
  rw [abs_of_pos (by positivity : 0 < t * Real.exp (-c * Real.log t ^ ((1:ℝ)/10)))] at b
  have psiB : |ψ t - t| ≤ |C| * t / Real.log t ^ A := by
    calc |ψ t - t| ≤ |C| * (t * Real.exp (-c * Real.log t ^ ((1:ℝ)/10))) :=
          b.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      _ ≤ |C| * (t * (1 / Real.log t ^ A)) := by gcongr
      _ = _ := by ring
  have pt := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith [le_max_right T 2] : (1:ℝ) ≤ t)
  have : |θ t - t| ≤ |ψ t - t| + |ψ t - θ t| := by
    rw [abs_sub_comm (ψ t) (θ t)]
    exact (abs_sub_le _ _ _).trans_eq (add_comm _ _) |>.trans_eq' (by ring_nf)
  calc |θ t - t| ≤ |C| * t / Real.log t ^ A + t / Real.log t ^ A := by
        linarith [psiB, pt, s, this]
    _ = (|C| + 1) * t / Real.log t ^ A := by ring

theorem hasDerivAt_div_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => t / Real.log t) (1 / Real.log t - 1 / Real.log t ^ 2) t := by
  have L : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have t0 : t ≠ 0 := ne_of_gt (by linarith)
  have := (hasDerivAt_id t).div (Real.hasDerivAt_log t0) L
  have e : (1 * Real.log t - id t * t⁻¹) / Real.log t ^ 2 =
      1 / Real.log t - 1 / Real.log t ^ 2 := by
    simp only [id]
    field_simp
  rw [e] at this
  exact this

/-- `∫_a^b dt/log t = b/log b - a/log a + ∫_a^b dt/log² t` for `1 < a ≤ b`. -/
theorem integral_inv_log {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, 1 / Real.log t =
      b / Real.log b - a / Real.log a + ∫ t in a..b, 1 / Real.log t ^ 2 := by
  have sub : ∀ x ∈ Set.uIcc a b, 1 < x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]
  have c1 : ContinuousOn (fun t => 1 / Real.log t) (Set.uIcc a b) :=
    continuousOn_const.div (Real.continuousOn_log.mono fun x hx => by
      have := sub x hx; simp; linarith) fun x hx => (Real.log_pos (sub x hx)).ne'
  have c2 : ContinuousOn (fun t => 1 / Real.log t ^ 2) (Set.uIcc a b) :=
    continuousOn_const.div ((Real.continuousOn_log.mono fun x hx => by
      have := sub x hx; simp; linarith).pow 2)
      fun x hx => pow_ne_zero 2 (Real.log_pos (sub x hx)).ne'
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_div_log (sub x hx)) ((c1.sub c2).intervalIntegrable)
  rw [intervalIntegral.integral_sub c1.intervalIntegrable c2.intervalIntegrable] at ftc
  linarith

/-- On `[a,b]` with `2 ≤ a`: `π(b) - π(a) - ∫_a^b 1/log` in terms of `θ - id`. -/
theorem pi_sub_li {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (Nat.primeCounting ⌊b⌋₊ : ℝ) - Nat.primeCounting ⌊a⌋₊ - ∫ t in a..b, 1 / Real.log t =
      (θ b - b) / Real.log b - (θ a - a) / Real.log a +
        ∫ t in a..b, (θ t - t) / (t * Real.log t ^ 2) := by
  have ib := Chebyshev.integrableOn_theta_div_id_mul_log_sq b
  have i2a : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume 2 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr (ib.mono_set (Set.Icc_subset_Icc
      le_rfl hab))
  have iab : IntervalIntegrable (fun t => θ t / (t * Real.log t ^ 2)) MeasureTheory.volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (ib.mono_set (Set.Icc_subset_Icc
      ha le_rfl))
  have pb := Chebyshev.primeCounting_eq_theta_div_log_add_integral (ha.trans hab)
  have pa := Chebyshev.primeCounting_eq_theta_div_log_add_integral ha
  rw [← intervalIntegral.integral_add_adjacent_intervals i2a iab] at pb
  have li := integral_inv_log (by linarith : 1 < a) hab
  have sub : ∀ x ∈ Set.uIcc a b, 1 < x := fun x hx => by
    rw [Set.uIcc_of_le hab] at hx; linarith [hx.1]
  have c2 : ContinuousOn (fun t => 1 / Real.log t ^ 2) (Set.uIcc a b) :=
    continuousOn_const.div ((Real.continuousOn_log.mono fun x hx => by
      have := sub x hx; simp; linarith).pow 2)
      fun x hx => pow_ne_zero 2 (Real.log_pos (sub x hx)).ne'
  have split : ∫ t in a..b, (θ t - t) / (t * Real.log t ^ 2) =
      (∫ t in a..b, θ t / (t * Real.log t ^ 2)) - ∫ t in a..b, 1 / Real.log t ^ 2 := by
    rw [← intervalIntegral.integral_sub iab c2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht => ?_
    have := sub t ht
    have : t ≠ 0 := ne_of_gt (by linarith)
    field_simp
  have la : Real.log a ≠ 0 := (Real.log_pos (by linarith)).ne'
  have lb : Real.log b ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [split, li, pb, pa]
  field_simp
  ring

/-- Primes in `[2^j, 2^(j+1))` against the li integral. -/
theorem dyadicPNT (A : ℕ) : ∃ K : ℝ, ∃ j1 : ℕ, 0 ≤ K ∧ 2 ≤ j1 ∧ ∀ j, j1 ≤ j →
    |(((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ) -
        ∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A := by
  obtain ⟨E, T, E0, T2, hE⟩ := thetaPNT A
  obtain ⟨j1, hj1⟩ := eventually_atTop.mp ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop T)
  refine ⟨4 * E, max j1 2, by positivity, le_max_right _ _, fun j hj => ?_⟩
  have j2 : 2 ≤ j := le_of_max_le_right hj
  have aT : T ≤ (2:ℝ)^j := hj1 j (le_of_max_le_left hj)
  set a : ℝ := 2^j
  set b : ℝ := 2^(j+1)
  have ab : b = 2 * a := by simp only [a, b]; ring
  have a4 : 4 ≤ a := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ 2^j := pow_le_pow_right₀ (by norm_num) j2
  have l2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have La : 1 ≤ Real.log a := by
    simp only [a]; rw [Real.log_pow]
    have : (2:ℝ) ≤ j := by exact_mod_cast j2
    nlinarith
  have Lb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) (by rw [ab]; linarith)
  have LA : 0 < Real.log a ^ A := by positivity
  -- the count is `π(b) - π(a)`
  have cnt : (((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ) =
      Nat.primeCounting ⌊b⌋₊ - Nat.primeCounting ⌊a⌋₊ := by
    have fa : ⌊a⌋₊ = 2^j := by simp only [a]; exact_mod_cast Nat.floor_natCast (2^j)
    have fb : ⌊b⌋₊ = 2^(j+1) := by simp only [b]; exact_mod_cast Nat.floor_natCast (2^(j+1))
    rw [fa, fb, card_filter_Ico (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))]
    have np : ∀ k, 2 ≤ k → ¬ (2^k).Prime := fun k hk h => by
      have four : 4 ≤ 2^k := by
        calc 4 = 2^2 := rfl
          _ ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hk
      rcases h.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by omega)) with e | e <;> omega
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range,
      range_add_one, filter_insert, if_neg (np j j2), if_neg (np (j+1) (by omega))]
  rw [cnt, pi_sub_li (by linarith) (by rw [ab]; linarith)]
  -- the three error terms
  have tb : |(θ b - b) / Real.log b| ≤ 2 * E * a / Real.log a ^ A := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log b)]
    have h := hE b (by rw [ab]; linarith)
    rw [div_le_iff₀ (by linarith)]
    calc |θ b - b| ≤ E * b / Real.log b ^ A := h
      _ ≤ E * b / Real.log a ^ A := by gcongr
      _ = 2 * E * a / Real.log a ^ A * 1 := by rw [ab]; ring
      _ ≤ 2 * E * a / Real.log a ^ A * Real.log b := by gcongr; linarith
  have ta : |(θ a - a) / Real.log a| ≤ E * a / Real.log a ^ A := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.log a), div_le_iff₀ (by linarith)]
    calc |θ a - a| ≤ E * a / Real.log a ^ A := hE a aT
      _ ≤ _ := le_mul_of_one_le_right (by positivity) La
  have ti : |∫ t in a..b, (θ t - t) / (t * Real.log t ^ 2)| ≤ E * a / Real.log a ^ A := by
    have bd : ∀ t ∈ Set.uIoc a b, ‖(θ t - t) / (t * Real.log t ^ 2)‖ ≤ E / Real.log a ^ A := by
      intro t ht
      rw [Set.uIoc_of_le (by rw [ab]; linarith)] at ht
      have t0 : 0 < t := by linarith [ht.1]
      have Lt : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1.le
      have tl : 0 < t * Real.log t ^ 2 := mul_pos t0 (pow_pos (by linarith) 2)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos tl, div_le_iff₀ tl]
      calc |θ t - t| ≤ E * t / Real.log t ^ A := hE t (by linarith [ht.1])
        _ ≤ E * t / Real.log a ^ A := by gcongr
        _ = E / Real.log a ^ A * t * 1 := by ring
        _ ≤ E / Real.log a ^ A * t * Real.log t ^ 2 := by
            gcongr; nlinarith
        _ = _ := by ring
    have := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [ab]; linarith : 0 ≤ b - a)] at this
    calc _ ≤ E / Real.log a ^ A * (b - a) := this
      _ = E * a / Real.log a ^ A := by rw [ab]; ring
  have := abs_add_three ((θ b - b) / Real.log b) (-((θ a - a) / Real.log a))
    (∫ t in a..b, (θ t - t) / (t * Real.log t ^ 2))
  rw [abs_neg] at this
  calc _ = |(θ b - b) / Real.log b + -((θ a - a) / Real.log a) +
          ∫ t in a..b, (θ t - t) / (t * Real.log t ^ 2)| := by ring_nf
    _ ≤ _ := this
    _ ≤ 2 * E * a / Real.log a ^ A + E * a / Real.log a ^ A + E * a / Real.log a ^ A := by
        linarith
    _ = 4 * E * a / Real.log a ^ A := by ring

/-- young-lean's `Reciprocals.SiegelWalfisz`, with the li-integral main term. -/
theorem siegelWalfisz_li : Young.SiegelWalfisz := by
  intro A
  obtain ⟨K1, rel⟩ := dyadicRelative A
  obtain ⟨K2, j1, K20, j12, pnt⟩ := dyadicPNT A
  set I0 := |∫ t in (2:ℝ)^0..(2:ℝ)^(0+1), 1 / Real.log t|
  set l2 := Real.log 2
  have l2p : 0 < l2 := Real.log_pos (by norm_num)
  have l2h : (1 / 2 : ℝ) < l2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  refine ⟨|K1| + K2 + 4 * ((j1 : ℝ) * l2) ^ A + I0, fun j m a cop hm => ?_⟩
  set I := ∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t
  set count := (((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ)
  set total := (((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ)
  have tq : (1 : ℝ) ≤ (Nat.totient (2^m) : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by positivity)
  have tq0 : (0 : ℝ) < Nat.totient (2^m) := by linarith
  have I00 : 0 ≤ I0 := abs_nonneg _
  have Kn : 0 ≤ |K1| + K2 + 4 * ((j1 : ℝ) * l2) ^ A + I0 := by positivity
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have c0 : count = 0 := by
      simp only [count, pow_zero, zero_add, pow_one]
      norm_num [Finset.filter_eq_empty_iff, Nat.not_prime_one]
    simp only [c0, zero_sub, abs_neg, abs_div, abs_of_pos tq0, pow_zero, Real.log_one]
    rcases Nat.eq_zero_or_pos A with rfl | Ap
    · simp only [pow_zero, div_one, mul_one]
      calc |I| / _ ≤ |I| := div_le_self (abs_nonneg _) tq
        _ ≤ _ := by simp only [I, I0]; linarith [abs_nonneg K1, pow_nonneg (by positivity :
            (0:ℝ) ≤ (j1 : ℝ) * l2) 0]
    · rw [pow_zero, Real.log_one, zero_pow Ap.ne'] at hm
      exact absurd hm (not_le.mpr (by positivity))
  have jl : 0 < (j : ℝ) * l2 := by positivity
  have Lj : Real.log ((2:ℝ)^j) = (j : ℝ) * l2 := Real.log_pow _ _
  have LA : 0 < Real.log ((2:ℝ)^j) ^ A := by rw [Lj]; positivity
  have R := rel j m a cop hm
  have tri : |count - I / Nat.totient (2^m)| ≤
      |count - total / Nat.totient (2^m)| + |total - I| := by
    have e : count - I / Nat.totient (2^m) =
        (count - total / Nat.totient (2^m)) + (total - I) / Nat.totient (2^m) := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos tq0]
    exact div_le_self (abs_nonneg _) tq
  have P : 0 ≤ (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A := by positivity
  by_cases big : j1 ≤ j
  · have Q := pnt j big
    calc _ ≤ _ := tri
      _ ≤ K1 * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A + K2 * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A :=
          add_le_add R Q
      _ = (K1 + K2) * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := by ring
      _ ≤ (|K1| + K2 + 4 * ((j1 : ℝ) * l2) ^ A + I0) * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := by
          apply mul_le_mul_of_nonneg_right _ P
          have := le_abs_self K1; linarith [I00, pow_nonneg (by positivity :
            (0:ℝ) ≤ (j1 : ℝ) * l2) A]
      _ = _ := by ring
  · push Not at big
    -- small `j`: everything is at most a fixed multiple of `2^j`
    have size : (Ico (2^j) (2^(j+1))).card = 2^j := by rw [Nat.card_Ico, pow_succ]; omega
    have cb : count ≤ 2^j := by
      simp only [count]; exact_mod_cast (card_le_card (filter_subset _ _)).trans size.le
    have c0 : 0 ≤ count := by positivity
    have a1 : (1 : ℝ) < 2^j := one_lt_pow₀ (by norm_num) jpos.ne'
    have Ib : |I| ≤ 2 * 2^j := by
      have Lj1 : 1 / 2 ≤ Real.log ((2:ℝ)^j) := by
        rw [Lj]; have : (1:ℝ) ≤ j := by exact_mod_cast jpos
        nlinarith
      have bd : ∀ t ∈ Set.uIoc ((2:ℝ)^j) ((2:ℝ)^(j+1)), ‖1 / Real.log t‖ ≤ 2 := by
        intro t ht
        rw [Set.uIoc_of_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))] at ht
        have Lt := Real.log_le_log (by linarith) ht.1.le
        rw [Real.norm_eq_abs, abs_of_pos (by rw [one_div]; exact inv_pos.mpr (by linarith)),
          div_le_iff₀ (by linarith)]
        linarith
      have := intervalIntegral.norm_integral_le_of_norm_le_const bd
      have e : (2:ℝ)^(j+1) - 2^j = 2^j := by ring
      rw [Real.norm_eq_abs, e, abs_of_nonneg (by linarith : (0:ℝ) ≤ 2^j)] at this
      linarith
    have lhs : |count - I / Nat.totient (2^m)| ≤ 3 * 2^j := by
      have : |I / Nat.totient (2^m)| ≤ 2 * 2^j := by
        rw [abs_div, abs_of_pos tq0]; exact (div_le_self (abs_nonneg _) tq).trans Ib
      calc _ ≤ |count| + |I / Nat.totient (2^m)| := abs_sub _ _
        _ ≤ _ := by rw [abs_of_nonneg c0]; linarith
    have jj : Real.log ((2:ℝ)^j) ^ A ≤ ((j1 : ℝ) * l2) ^ A := by
      rw [Lj]; exact pow_le_pow_left₀ jl.le (by gcongr) A
    have mid : 3 * 2^j ≤ 4 * ((j1 : ℝ) * l2) ^ A * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := by
      rw [mul_div_assoc', le_div_iff₀ LA]
      have : (0:ℝ) ≤ 2^j := by positivity
      nlinarith
    have rest : 0 ≤ (|K1| + K2 + I0) * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := by positivity
    calc _ ≤ _ := lhs
      _ ≤ 4 * ((j1 : ℝ) * l2) ^ A * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := mid
      _ ≤ (|K1| + K2 + 4 * ((j1 : ℝ) * l2) ^ A + I0) * ((2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A) := by
          nlinarith
      _ = _ := by ring

end Young.Analytic
