/- Source: claude-lean-analytic, Young/Explicit3/Weights.lean. -/
/-
smaller-full.tex, Appendix A: the weight `w` (zero below `4Y` and above `32Y`, one on
`[8Y, 16Y]`, at most one), `C` as an Abel sum of the sharp sums `S m`, and the singular
integral of the weighted model, which counts the box exactly.
-/
import WithBV.Explicit3.CSum
import WithBV.Circle.LinCircle

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

theorem eta2_small {s : ℝ} (s0 : 0 < s) (hs : s ≤ 1 / 4) : eta2 s = 0 := by
  unfold eta2
  have h : Real.log (2 * s) ≤ -Real.log 2 := by
    rw [← Real.log_inv]; exact Real.log_le_log (by positivity) (by linarith)
  have : Real.log 2 ≤ |Real.log (2 * s)| := by
    rw [abs_of_nonpos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])]; linarith
  rw [max_eq_right (by linarith)]; simp

/-- `|η(s) - η(s')| ≤ 4 |log s - log s'|` for `s, s' > 0`. -/
theorem eta2_lip {s s' : ℝ} (s0 : 0 < s) (s0' : 0 < s') :
    |eta2 s - eta2 s'| ≤ 4 * |Real.log s - Real.log s'| := by
  unfold eta2
  have e1 : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) s0.ne'
  have e2 : Real.log (2 * s') = Real.log 2 + Real.log s' := Real.log_mul (by norm_num) s0'.ne'
  have key : |max (Real.log 2 - |Real.log (2 * s)|) 0 - max (Real.log 2 - |Real.log (2 * s')|) 0| ≤
      |Real.log (2 * s) - Real.log (2 * s')| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero]
    refine max_le ?_ (abs_nonneg _)
    rw [show Real.log 2 - |Real.log (2 * s)| - (Real.log 2 - |Real.log (2 * s')|) =
      |Real.log (2 * s')| - |Real.log (2 * s)| by ring, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub _ _
  rw [e1, e2, show Real.log 2 + Real.log s - (Real.log 2 + Real.log s') =
    Real.log s - Real.log s' by ring] at key
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), e1, e2]
  linarith

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- `w = 0` on `(0, 4Y]`. -/
theorem wt_low {Y t : ℝ} (hY : 0 < Y) (t0 : 0 < t) (ht : t ≤ 4 * Y) : wt Y t = 0 := by
  unfold wt
  rw [eta2_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith),
    eta2_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)]
  simp

/-- `w = 0` on `[32Y, ∞)`. -/
theorem wt_high {Y t : ℝ} (hY : 0 < Y) (ht : 32 * Y ≤ t) : wt Y t = 0 := by
  unfold wt
  rw [eta2_eq_zero (by rw [le_div_iff₀ (by positivity)]; linarith),
    eta2_eq_zero (by rw [le_div_iff₀ (by positivity)]; linarith)]
  simp

/-- `w = 1` on `[8Y, 16Y]`. -/
theorem wt_one {Y t : ℝ} (hY : 0 < Y) (h1 : 8 * Y ≤ t) (h2 : t ≤ 16 * Y) : wt Y t = 1 := by
  unfold wt eta2
  have t0 : 0 < t := by linarith
  set s := t / (16 * Y)
  have s0 : 0 < s := by positivity
  have hs1 : 1 / 2 ≤ s := by rw [le_div_iff₀ (by positivity)]; linarith
  have hs2 : s ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hh : t / (32 * Y) = s / 2 := by unfold s; field_simp; ring
  rw [hh, show 2 * (s / 2) = s by ring]
  have la : 0 ≤ Real.log (2 * s) := Real.log_nonneg (by linarith)
  have lb : Real.log (2 * s) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
  have lc : Real.log s ≤ 0 := Real.log_nonpos s0.le hs2
  have ls : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) s0.ne'
  rw [abs_of_nonneg la, abs_of_nonpos lc, max_eq_left (by linarith), max_eq_left (by linarith)]
  have := log2_pos
  field_simp
  rw [ls]; ring

/-- `0 ≤ w ≤ 1` at positive arguments. -/
theorem wt_le_one {Y t : ℝ} (hY : 0 < Y) (t0 : 0 < t) : wt Y t ≤ 1 := by
  unfold wt eta2
  set s := t / (16 * Y)
  have s0 : 0 < s := by positivity
  have hh : t / (32 * Y) = s / 2 := by unfold s; field_simp; ring
  rw [hh, show 2 * (s / 2) = s by ring]
  have l2 := log2_pos
  have ls : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) s0.ne'
  rw [div_le_one (by positivity), ls]
  set u := Real.log s
  -- `max(log2 - |log2 + u|, 0) + max(log2 - |u|, 0) ≤ log 2`
  have key : max (Real.log 2 - |Real.log 2 + u|) 0 + max (Real.log 2 - |u|) 0 ≤ Real.log 2 := by
    rcases le_total 0 (Real.log 2 - |Real.log 2 + u|) with h1 | h1 <;>
      rcases le_total 0 (Real.log 2 - |u|) with h2 | h2
    · rw [max_eq_left h1, max_eq_left h2]
      rcases abs_cases (Real.log 2 + u) with ⟨a1, _⟩ | ⟨a1, _⟩ <;>
        rcases abs_cases u with ⟨a2, _⟩ | ⟨a2, _⟩ <;> linarith
    · rw [max_eq_left h1, max_eq_right h2]; linarith [abs_nonneg (Real.log 2 + u)]
    · rw [max_eq_right h1, max_eq_left h2]; linarith [abs_nonneg u]
    · rw [max_eq_right h1, max_eq_right h2]; linarith
  linarith

/-- `c_m = w(m) - w(m+1)` for `m ≥ 1`, and `c_0 = 0` (`S 0 = 0`). -/
def cw (Y : ℝ) (m : ℕ) : ℝ := if m = 0 then 0 else wt Y m - wt Y (m + 1 : ℕ)

theorem cw_zero_of {Y : ℝ} (hY : 0 < Y) {m : ℕ} (h : ¬ (4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y)) :
    cw Y m = 0 := by
  unfold cw
  split_ifs with m0
  · rfl
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m0
  rcases not_and_or.mp h with h | h
  · push_neg at h
    rw [wt_low hY (by linarith) (by linarith), wt_low hY (by push_cast; linarith)
      (by push_cast; linarith)]
    simp
  · push_neg at h
    rw [wt_high hY h, wt_high hY (by push_cast; linarith)]
    simp

/-- `|c_m| ≤ 3/m` for `m ≥ 1`. -/
theorem abs_cw_le {Y : ℝ} (hY : 0 < Y) {m : ℕ} (m1 : 1 ≤ m) : |cw Y m| ≤ 3 / m := by
  unfold cw
  rw [if_neg (by omega)]
  have mp : (0 : ℝ) < m := by exact_mod_cast m1
  have lg : |Real.log ((m : ℝ) / (16 * Y)) - Real.log (((m + 1 : ℕ) : ℝ) / (16 * Y))| ≤ 1 / m ∧
      |Real.log ((m : ℝ) / (32 * Y)) - Real.log (((m + 1 : ℕ) : ℝ) / (32 * Y))| ≤ 1 / m := by
    have gen : ∀ c : ℝ, 0 < c →
        |Real.log ((m : ℝ) / c) - Real.log (((m + 1 : ℕ) : ℝ) / c)| ≤ 1 / m := by
      intro c c0
      rw [Real.log_div mp.ne' c0.ne', Real.log_div (by positivity) c0.ne',
        show Real.log m - Real.log c - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log c) =
          -(Real.log ((m + 1 : ℕ) : ℝ) - Real.log m) by ring, abs_neg,
        ← Real.log_div (by positivity) mp.ne']
      have q1 : 1 ≤ ((m + 1 : ℕ) : ℝ) / m := by
        rw [le_div_iff₀ mp]; push_cast; linarith
      rw [abs_of_nonneg (Real.log_nonneg q1)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
      push_cast; field_simp; ring
    exact ⟨gen _ (by positivity), gen _ (by positivity)⟩
  have l1 := eta2_lip (s := (m : ℝ) / (16 * Y)) (s' := ((m + 1 : ℕ) : ℝ) / (16 * Y))
    (by positivity) (by positivity)
  have l2 := eta2_lip (s := (m : ℝ) / (32 * Y)) (s' := ((m + 1 : ℕ) : ℝ) / (32 * Y))
    (by positivity) (by positivity)
  have l2pos := log2_pos
  have ld : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  unfold wt
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.log 2),
    div_le_iff₀ (by positivity)]
  have tri : |eta2 ((m : ℝ) / (16 * Y)) + eta2 ((m : ℝ) / (32 * Y)) -
      (eta2 (((m + 1 : ℕ) : ℝ) / (16 * Y)) + eta2 (((m + 1 : ℕ) : ℝ) / (32 * Y)))| ≤
      |eta2 ((m : ℝ) / (16 * Y)) - eta2 (((m + 1 : ℕ) : ℝ) / (16 * Y))| +
        |eta2 ((m : ℝ) / (32 * Y)) - eta2 (((m + 1 : ℕ) : ℝ) / (32 * Y))| := by
    rw [show eta2 ((m : ℝ) / (16 * Y)) + eta2 ((m : ℝ) / (32 * Y)) -
      (eta2 (((m + 1 : ℕ) : ℝ) / (16 * Y)) + eta2 (((m + 1 : ℕ) : ℝ) / (32 * Y))) =
      (eta2 ((m : ℝ) / (16 * Y)) - eta2 (((m + 1 : ℕ) : ℝ) / (16 * Y))) +
        (eta2 ((m : ℝ) / (32 * Y)) - eta2 (((m + 1 : ℕ) : ℝ) / (32 * Y))) by ring]
    exact abs_add_le _ _
  have im : 0 < 1 / (m : ℝ) := by positivity
  have : 8 * (1 / (m : ℝ)) ≤ 3 / m * (4 * Real.log 2) := by
    rw [show 3 / (m : ℝ) * (4 * Real.log 2) = (1 / m) * (12 * Real.log 2) by ring]
    nlinarith
  linarith [lg.1, lg.2]

theorem sum_abs_cw_le {Y : ℝ} (hY : 7 ≤ Y) (K : ℕ) : ∑ m ∈ range (K + 1), |cw Y m| ≤ 22 := by
  classical
  have Y0 : 0 < Y := by linarith
  set Sp := (range (K + 1)).filter (fun m : ℕ => 4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y)
  rw [← sum_filter_add_sum_filter_not (range (K + 1)) (fun m : ℕ => 4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y),
    sum_eq_zero (s := (range (K + 1)).filter fun m : ℕ => ¬ (4 * Y - 1 < m ∧ (m : ℝ) < 32 * Y))
      (fun m hm => by rw [cw_zero_of Y0 (mem_filter.mp hm).2, abs_zero]), add_zero]
  have each : ∀ m ∈ Sp, |cw Y m| ≤ 3 / (4 * Y - 1) := by
    intro m hm
    have h := (mem_filter.mp hm).2
    have m1 : 1 ≤ m := by
      have : (1 : ℝ) < m := by linarith [h.1]
      exact_mod_cast this.le
    refine (abs_cw_le Y0 m1).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) h.1.le
  have card : (Sp.card : ℝ) ≤ 28 * Y + 2 := by
    have sub : Sp ⊆ Ioo ⌊4 * Y - 1⌋₊ ⌈32 * Y⌉₊ := by
      intro m hm
      have h := (mem_filter.mp hm).2
      rw [mem_Ioo]
      constructor
      · exact Nat.floor_lt (by linarith) |>.mpr h.1
      · exact Nat.lt_ceil.mpr h.2
    have c1 := card_le_card sub
    rw [Nat.card_Ioo] at c1
    have f1 : ((⌊4 * Y - 1⌋₊ : ℕ) : ℝ) > 4 * Y - 2 := by
      have := Nat.lt_floor_add_one (4 * Y - 1); linarith
    have f2 : ((⌈32 * Y⌉₊ : ℕ) : ℝ) < 32 * Y + 1 := Nat.ceil_lt_add_one (by linarith)
    have : Sp.card + ⌊4 * Y - 1⌋₊ + 1 ≤ ⌈32 * Y⌉₊ ∨ Sp.card = 0 := by omega
    rcases this with h | h
    · have : ((Sp.card + ⌊4 * Y - 1⌋₊ + 1 : ℕ) : ℝ) ≤ ⌈32 * Y⌉₊ := by exact_mod_cast h
      push_cast at this; linarith
    · rw [h]; push_cast; linarith
  calc ∑ m ∈ Sp, |cw Y m| ≤ ∑ _m ∈ Sp, 3 / (4 * Y - 1) := sum_le_sum each
    _ = Sp.card * (3 / (4 * Y - 1)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (28 * Y + 2) * (3 / (4 * Y - 1)) :=
        mul_le_mul_of_nonneg_right card (by have : 0 < 4 * Y - 1 := by linarith
                                            positivity)
    _ ≤ 22 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith

/-- The summand of `S`. -/
def aS (β : ℝ) (n : ℕ) : ℂ := (((if n.Prime then Real.log n else 0 : ℝ)) : ℂ) * ee (β * n)

theorem S_eq_sum (m : ℕ) (β : ℝ) : S m β = ∑ n ∈ range (m + 1), aS β n := by
  unfold S aS
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> simp [mul_comm]

theorem Csum_eq_sum (Y β : ℝ) :
    Csum Y β = ∑ n ∈ range (⌊32 * Y⌋₊ + 1), (wt Y n : ℂ) * aS β n := by
  unfold Csum aS
  refine sum_congr rfl fun n _ => ?_
  push_cast; ring

theorem abel_cw (Y β : ℝ) (K : ℕ) :
    ∑ m ∈ range (K + 1), (cw Y m : ℂ) * S m β =
      ∑ n ∈ range (K + 1), (wt Y n : ℂ) * aS β n - (wt Y (K + 1 : ℕ) : ℂ) * S K β := by
  induction K with
  | zero =>
    have a0 : aS β 0 = 0 := by simp [aS, Nat.not_prime_zero]
    have s0 : S 0 β = 0 := by rw [S_eq_sum]; simp [a0]
    simp [cw, a0, s0]
  | succ K ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun n => (wt Y n : ℂ) * aS β n) (K + 1)]
    have hS : S (K + 1) β = S K β + aS β (K + 1) := by
      rw [S_eq_sum, S_eq_sum, sum_range_succ]
    rw [hS]
    unfold cw
    rw [if_neg (by omega)]
    push_cast
    ring

/-- `C = ∑_m c_m S_m` by Abel summation. -/
theorem Csum_abel {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    Csum Y β = ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) * S m β := by
  rw [abel_cw, Csum_eq_sum]
  have : wt Y ((⌊32 * Y⌋₊ + 1 : ℕ) : ℝ) = 0 := by
    refine wt_high hY ?_
    have := Nat.lt_floor_add_one (32 * Y)
    push_cast; linarith
  rw [this]; simp

/-- The weighted integrand `A(α) B(2α) conj(C(α)) e(2α)`. -/
def Gw (lo1 hi1 lo2 hi2 : ℕ) (Y α : ℝ) : ℂ :=
  Young.Linear.F lo1 hi1 α * Young.Linear.F lo2 hi2 (2 * α) * star (Csum Y α) * ee (2 * α)

theorem Gw_eq {Y : ℝ} (hY : 0 < Y) (lo1 hi1 lo2 hi2 : ℕ) (α : ℝ) :
    Gw lo1 hi1 lo2 hi2 Y α =
      ∑ m ∈ range (⌊32 * Y⌋₊ + 1), (cw Y m : ℂ) * Young.Linear.G lo1 hi1 lo2 hi2 m α := by
  unfold Gw Young.Linear.G
  rw [Csum_abel hY, star_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- Over a full period the model integral counts the box points with `n₁ + 2n₂ + 2 ≤ M`. -/
theorem J_full_gen (lo1 hi1 lo2 hi2 M : ℕ) :
    ∫ β in (-(1/2 : ℝ))..(1/2), Young.Linear.J lo1 hi1 lo2 hi2 M β =
      ∑ n1 ∈ Ioc lo1 hi1, ∑ n2 ∈ Ioc lo2 hi2, if n1 + 2 * n2 + 2 ≤ M then (1 : ℂ) else 0 := by
  have expand : ∀ β : ℝ, Young.Linear.J lo1 hi1 lo2 hi2 M β =
      ∑ n1 ∈ Ioc lo1 hi1, ∑ n2 ∈ Ioc lo2 hi2, ∑ m ∈ range (M + 1),
        ee ((((n1 + 2 * n2 + 2 : ℕ) : ℤ) - (m : ℤ) : ℤ) * β) := by
    intro β
    unfold Young.Linear.J Young.Linear.V v
    rw [star_sum, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun n1 _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun n2 _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [e_star, ← e_add, ← e_add, ← e_add]
    congr 1; push_cast; ring
  simp_rw [expand]
  have ii : ∀ k : ℤ, IntervalIntegrable (fun β : ℝ => ee ((k : ℝ) * β)) volume (-(1/2 : ℝ)) (1/2) :=
    fun k => by apply Continuous.intervalIntegrable; have := continuous_e; fun_prop
  rw [integral_finsetSum (fun n1 _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  refine sum_congr rfl fun n1 _ => ?_
  rw [integral_finsetSum (fun n2 _ => by
    apply Continuous.intervalIntegrable; have := continuous_e; fun_prop)]
  refine sum_congr rfl fun n2 _ => ?_
  rw [integral_finsetSum (fun m _ => ii _)]
  simp_rw [Young.Linear.integral_e_half]
  have : ∀ m ∈ range (M + 1), (if ((n1 + 2 * n2 + 2 : ℕ) : ℤ) - (m : ℤ) = 0 then (1 : ℂ) else 0) =
      if n1 + 2 * n2 + 2 = m then 1 else 0 := by
    intro m _; congr 1; apply propext; omega
  rw [sum_congr rfl this, sum_ite_eq]
  simp only [mem_range]
  congr 1; apply propext; omega

/-- Telescoping: `∑_{m ≤ K} c_m [k ≤ m] = w(k)` for `1 ≤ k ≤ K` when `w(K+1) = 0`. -/
theorem sum_cw_ge {Y : ℝ} {K k : ℕ} (k1 : 1 ≤ k) (hk : k ≤ K) (hK : wt Y (K + 1 : ℕ) = 0) :
    ∑ m ∈ range (K + 1), (if k ≤ m then cw Y m else 0) = wt Y k := by
  have gen : ∀ L : ℕ, k ≤ L →
      ∑ m ∈ range (L + 1), (if k ≤ m then cw Y m else 0) = wt Y k - wt Y (L + 1 : ℕ) := by
    intro L hL
    induction L with
    | zero => omega
    | succ L ih =>
      rw [sum_range_succ]
      rcases Nat.lt_or_ge L k with h | h
      · have hk' : k = L + 1 := by omega
        subst hk'
        rw [sum_eq_zero (fun m hm => by simp only [mem_range] at hm; rw [if_neg (by omega)])]
        unfold cw; rw [if_pos le_rfl, if_neg (by omega)]
        push_cast; ring
      · rw [ih h, if_pos (by omega)]
        unfold cw; rw [if_neg (by omega)]
        push_cast; ring
  rw [gen K hk, hK, sub_zero]

end

end Young.Explicit3
