/- Source: claude-lean-analytic, PNTAP.lean. -/
/-
The prime number theorem in progressions with the li main term, uniformly
for moduli `q ≤ x^(1/4)`, from `bvSingle` and `thetaPNT`.
-/
import WithBV.DyadicPNT

open Filter Finset Real
open scoped Chebyshev Classical

namespace Young.Analytic

/-- `|θ(t) - t| ≤ E t/(log t)^A` for every `t ≥ 2`. -/
theorem thetaPNT_all (A : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ t ≥ (2:ℝ), |θ t - t| ≤ E * t / Real.log t ^ A := by
  obtain ⟨E, T, E0, T2, hE⟩ := thetaPNT A
  have l4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have LT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have M0 : 0 ≤ (Real.log 4 + 1) * Real.log T ^ A := mul_nonneg (by linarith) (pow_nonneg LT0 _)
  refine ⟨E + (Real.log 4 + 1) * Real.log T ^ A, by linarith, fun t ht => ?_⟩
  have Lt : 0 < Real.log t := Real.log_pos (by linarith)
  have LA : 0 < Real.log t ^ A := by positivity
  by_cases big : T ≤ t
  · have := hE t big
    have : 0 ≤ (Real.log 4 + 1) * Real.log T ^ A * t / Real.log t ^ A :=
      div_nonneg (mul_nonneg M0 (by linarith)) LA.le
    calc _ ≤ E * t / Real.log t ^ A := hE t big
      _ ≤ _ := by rw [add_mul, add_div]; linarith
  · push Not at big
    have th0 := Chebyshev.theta_nonneg t
    have th := Chebyshev.theta_le_log4_mul_x (by linarith : (0:ℝ) ≤ t)
    have ab : |θ t - t| ≤ (Real.log 4 + 1) * t := by
      rw [abs_le]; constructor <;> nlinarith
    have LT : Real.log t ^ A ≤ Real.log T ^ A :=
      pow_le_pow_left₀ Lt.le (Real.log_le_log (by linarith) big.le) A
    rw [le_div_iff₀ LA]
    calc |θ t - t| * Real.log t ^ A ≤ (Real.log 4 + 1) * t * Real.log T ^ A := by
          apply mul_le_mul ab LT LA.le (by positivity)
      _ ≤ (E + (Real.log 4 + 1) * Real.log T ^ A) * t := by nlinarith [mul_nonneg E0 (by linarith : (0:ℝ) ≤ t)]

/-- `π(n) = li(n) + O(n/(log n)^A)` with `li(n) = ∫_2^n dt/log t`. -/
theorem liPNT (A : ℕ) : ∃ K : ℝ, ∃ N0 : ℕ, 0 ≤ K ∧ ∀ n : ℕ, N0 ≤ n →
    |(Nat.primeCounting n : ℝ) - ∫ t in (2:ℝ)..n, 1 / Real.log t| ≤ K * n / Real.log n ^ A := by
  obtain ⟨E, E0, hE⟩ := thetaPNT_all A
  have ev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((sqrt_log_small A).and ((tendsto_log_atTop.eventually_ge_atTop 1).and
      ((sqrt_log_small 0).and (eventually_ge_atTop 4))))
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ev
  set l2 := Real.log 2
  have l2p : 0 < l2 := Real.log_pos (by norm_num)
  have l2le : l2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  set K := 1 + E + E / l2 ^ (A+2) + E * 2^(A+2) + 2 / l2
  refine ⟨K, N0, by positivity, fun n hn => ?_⟩
  obtain ⟨sq, L1, sq0, n4⟩ := hN0 n hn
  set x : ℝ := (n : ℝ) with hx
  have x4 : (4:ℝ) ≤ x := n4
  have L0 : 0 < Real.log x := by linarith
  have LA : 0 < Real.log x ^ A := by positivity
  have s2 : (2:ℝ) ≤ √x := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt x4
  have sx : √x ≤ x := by
    have := Real.sqrt_le_sqrt (show x ≤ x^2 by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have Ls : Real.log x / 2 ≤ Real.log √x := by rw [Real.log_sqrt (by linarith)]
  -- `√x ≤ x/log^A x`
  have sqA : √x ≤ x / Real.log x ^ A := by
    have : √x ≤ 2 * √x * Real.log x := by nlinarith [Real.sqrt_nonneg x]
    linarith
  have one : (1:ℝ) ≤ x / Real.log x ^ A := by linarith
  have pl := pi_sub_li (le_refl (2:ℝ)) (by linarith : (2:ℝ) ≤ x)
  have p2 : Nat.primeCounting 2 = 1 := by decide
  rw [Nat.floor_natCast, show ⌊(2:ℝ)⌋₊ = 2 by norm_num, p2] at pl
  -- integrand bounds
  have g_le : ∀ t ≥ (2:ℝ), |(θ t - t) / (t * Real.log t ^ 2)| ≤ E / Real.log t ^ (A+2) := by
    intro t ht
    have Lt : 0 < Real.log t := Real.log_pos (by linarith)
    have tl : 0 < t * Real.log t ^ 2 := by positivity
    rw [abs_div, abs_of_pos tl, div_le_iff₀ tl]
    calc |θ t - t| ≤ E * t / Real.log t ^ A := hE t ht
      _ = E / Real.log t ^ (A+2) * (t * Real.log t ^ 2) := by
          have : Real.log t ≠ 0 := Lt.ne'
          have : t ≠ 0 := ne_of_gt (by linarith)
          field_simp
          ring
  have ig : IntervalIntegrable (fun t => (θ t - t) / (t * Real.log t ^ 2)) MeasureTheory.volume 2 x := by
    have ib := Chebyshev.integrableOn_theta_div_id_mul_log_sq x
    have c2 : ContinuousOn (fun t : ℝ => 1 / Real.log t ^ 2) (Set.uIcc 2 x) :=
      continuousOn_const.div ((Real.continuousOn_log.mono fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy; simp; linarith [hy.1]).pow 2)
        fun y hy => by
          rw [Set.uIcc_of_le (by linarith)] at hy
          exact pow_ne_zero 2 (Real.log_pos (by linarith [hy.1] : 1 < y)).ne'
    have e := ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr ib).sub
      c2.intervalIntegrable
    refine e.congr ?_
    intro t ht
    rw [Set.uIoc_of_le (by linarith)] at ht
    have : t ≠ 0 := ne_of_gt (by linarith [ht.1])
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [Pi.sub_apply]
    field_simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ig.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨s2, sx⟩)))
    (ig.mono_set (Set.uIcc_subset_uIcc (by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨s2, sx⟩) Set.right_mem_uIcc))] at pl
  have I1 : |∫ t in (2:ℝ)..√x, (θ t - t) / (t * Real.log t ^ 2)| ≤ E / l2 ^ (A+2) * √x := by
    have bd : ∀ t ∈ Set.uIoc (2:ℝ) √x, ‖(θ t - t) / (t * Real.log t ^ 2)‖ ≤ E / l2 ^ (A+2) := by
      intro t ht
      rw [Set.uIoc_of_le s2] at ht
      rw [Real.norm_eq_abs]
      refine (g_le t ht.1.le).trans ?_
      apply div_le_div_of_nonneg_left E0 (by positivity)
      exact pow_le_pow_left₀ l2p.le (Real.log_le_log (by norm_num) ht.1.le) _
    have := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ √x - 2)] at this
    have : 0 ≤ E / l2 ^ (A+2) := by positivity
    nlinarith
  have I2 : |∫ t in √x..x, (θ t - t) / (t * Real.log t ^ 2)| ≤
      E * 2^(A+2) * (x / Real.log x ^ A) := by
    have bd : ∀ t ∈ Set.uIoc √x x, ‖(θ t - t) / (t * Real.log t ^ 2)‖ ≤
        E * 2^(A+2) / Real.log x ^ A := by
      intro t ht
      rw [Set.uIoc_of_le sx] at ht
      rw [Real.norm_eq_abs]
      refine (g_le t (by linarith [ht.1])).trans ?_
      have Lt : Real.log x / 2 ≤ Real.log t := Ls.trans (Real.log_le_log (by linarith) ht.1.le)
      have h1 : (Real.log x / 2) ^ (A+2) ≤ Real.log t ^ (A+2) :=
        pow_le_pow_left₀ (by positivity) Lt _
      have h2 : Real.log x ^ A ≤ Real.log x ^ (A+2) :=
        pow_le_pow_right₀ L1 (by omega)
      rw [div_le_div_iff₀ (pow_pos (by linarith) _) LA]
      calc E * Real.log x ^ A ≤ E * Real.log x ^ (A+2) := by gcongr
        _ = E * 2^(A+2) * (Real.log x / 2) ^ (A+2) := by rw [div_pow]; field_simp
        _ ≤ E * 2^(A+2) * Real.log t ^ (A+2) := by gcongr
    have := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ x - √x)] at this
    calc _ ≤ E * 2^(A+2) / Real.log x ^ A * (x - √x) := this
      _ ≤ E * 2^(A+2) / Real.log x ^ A * x := by
          gcongr
          linarith [Real.sqrt_nonneg x]
      _ = _ := by ring
  have T1 : |(θ x - x) / Real.log x| ≤ E * (x / Real.log x ^ A) := by
    rw [abs_div, abs_of_pos L0, div_le_iff₀ L0]
    calc |θ x - x| ≤ E * x / Real.log x ^ A := hE x (by linarith)
      _ ≤ E * (x / Real.log x ^ A) * Real.log x := by
          rw [mul_div_assoc]; exact le_mul_of_one_le_right (by positivity) L1
  have T2 : |(θ 2 - 2) / l2| ≤ 2 / l2 * (x / Real.log x ^ A) := by
    have t0 := Chebyshev.theta_nonneg 2
    have t4 := Chebyshev.theta_le_log4_mul_x (by norm_num : (0:ℝ) ≤ 2)
    have l4 : Real.log 4 = 2 * l2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
    have : |θ 2 - 2| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    rw [abs_div, abs_of_pos l2p]
    calc |θ 2 - 2| / l2 ≤ 2 / l2 := div_le_div_of_nonneg_right this l2p.le
      _ = 2 / l2 * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left one (by positivity)
  have P : 0 ≤ x / Real.log x ^ A := by positivity
  have e : (Nat.primeCounting n : ℝ) - ∫ t in (2:ℝ)..x, 1 / Real.log t =
      1 + ((θ x - x) / Real.log x - (θ 2 - 2) / l2 +
        ((∫ t in (2:ℝ)..√x, (θ t - t) / (t * Real.log t ^ 2)) +
          ∫ t in √x..x, (θ t - t) / (t * Real.log t ^ 2))) := by
    push_cast at pl; linarith
  rw [e, mul_div_assoc]
  calc _ ≤ 1 + (|(θ x - x) / Real.log x| + |(θ 2 - 2) / l2| +
          (|∫ t in (2:ℝ)..√x, (θ t - t) / (t * Real.log t ^ 2)| +
            |∫ t in √x..x, (θ t - t) / (t * Real.log t ^ 2)|)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_one]
        gcongr
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _)) (abs_add_le _ _))
    _ ≤ 1 * (x / Real.log x ^ A) + (E * (x / Real.log x ^ A) + 2 / l2 * (x / Real.log x ^ A) +
          (E / l2 ^ (A+2) * (x / Real.log x ^ A) + E * 2^(A+2) * (x / Real.log x ^ A))) := by
        have : E / l2 ^ (A+2) * √x ≤ E / l2 ^ (A+2) * (x / Real.log x ^ A) :=
          mul_le_mul_of_nonneg_left sqA (by positivity)
        gcongr <;> linarith
    _ = K * (x / Real.log x ^ A) := by simp only [K]; ring

/-- PNT in progressions: for large `n`, every `q ≥ 1` with `q^4 ≤ n` and every unit `a`,
`|π(n; q, a) - li(n)/φ(q)| ≤ K n/(log n)^A`. -/
theorem pntAP (A : ℕ) : ∃ K : ℝ, ∃ N0 : ℕ, ∀ n : ℕ, N0 ≤ n → ∀ q : ℕ, 1 ≤ q → q^4 ≤ n →
    ∀ a : (ZMod q)ˣ,
      |(classCount q n a : ℝ) - (∫ t in (2:ℝ)..n, 1 / Real.log t) / q.totient| ≤
        K * n / Real.log n ^ A := by
  obtain ⟨c, cp, bvs⟩ := bvSingle A
  obtain ⟨K, N0, K0, hK⟩ := liPNT A
  refine ⟨c + K, max N0 3, fun n hn q hq hqn a => ?_⟩
  have b := bvs n (le_of_max_le_right hn) q hq hqn a
  have l := hK n (le_of_max_le_left hn)
  have tq : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have e : (classCount q n a : ℝ) - (∫ t in (2:ℝ)..n, 1 / Real.log t) / q.totient =
      ((classCount q n a : ℝ) - Nat.primeCounting n / q.totient) +
        ((Nat.primeCounting n : ℝ) - ∫ t in (2:ℝ)..n, 1 / Real.log t) / q.totient := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < q.totient)]
  have := div_le_self (abs_nonneg ((Nat.primeCounting n : ℝ) - ∫ t in (2:ℝ)..n, 1 / Real.log t)) tq
  calc _ ≤ c * n / Real.log n ^ A + K * n / Real.log n ^ A := by linarith
    _ = _ := by ring

end Young.Analytic
