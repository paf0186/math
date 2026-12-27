/- Source: claude-six-products, Young/Six/SmallDen.lean. -/
import Young.Filler.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# smaller-full.tex (4): small denominators

On an arc about `a/d` with `d(1+|u|) ≤ 2^330`, `U(a/d+u/N)` is close to `Imod(u)/d`.
Instead of the coupling in the paper, fix the prime tuples and compare sums over
blocks of `d` consecutive fillers with integrals.
-/

open Real Finset MeasureTheory

namespace Young.Filler

theorem sd_e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, ← Complex.exp_add]; congr 1; push_cast; ring

theorem sd_norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, show (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem e_intCast (n : ℤ) : e n = 1 := by
  rw [e, show (2 * π * Complex.I * ((n : ℝ) : ℂ)) = n * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem sd_continuous_e : Continuous e := by
  unfold e; fun_prop

theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ ≤ 2 * π * |x| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * x)
  rw [e, show (2 * π * Complex.I * x : ℂ) = Complex.I * ((2 * π * x : ℝ) : ℂ) by push_cast; ring]
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]

theorem norm_e_sub (x y : ℝ) : ‖e x - e y‖ ≤ 2 * π * |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, ← sd_e_add, mul_one]; ring_nf
  rw [h, norm_mul, sd_norm_e, one_mul]
  exact norm_e_sub_one _

theorem e_natMul (n : ℕ) (x : ℝ) : e (n * x) = e x ^ n := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- A full block of a nontrivial `d`-th root of unity sums to zero. -/
theorem sum_e_block (d : ℕ) (hd : 1 ≤ d) (j : ℤ) (hj : ¬ (d : ℤ) ∣ j) (s : ℕ) :
    ∑ i ∈ range d, e (j * ((s + i : ℕ) : ℝ) / d) = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hz : e (j / d) ≠ 1 := by
    intro h1
    rw [e, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    apply hj
    refine ⟨n, ?_⟩
    have h2 : ((j : ℝ) / d : ℂ) = (n : ℂ) := by
      have := hn
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      apply mul_left_cancel₀ hpi
      rw [show (2 * π * Complex.I * ((j : ℝ) / d : ℝ) : ℂ) = 2 * π * Complex.I * (((j:ℝ) / d : ℝ) : ℂ)
        from rfl] at this
      push_cast at this ⊢
      linear_combination this
    have h3 : (j : ℝ) / d = n := by exact_mod_cast h2
    have : (j : ℝ) = d * n := by field_simp at h3; linarith
    exact_mod_cast this
  have hterm : ∀ i ∈ range d, e (j * ((s + i : ℕ) : ℝ) / d) = e (j * s / d) * e (j / d) ^ i := by
    intro i _
    rw [← e_natMul, ← sd_e_add]; congr 1; push_cast; field_simp
  rw [sum_congr rfl hterm, ← mul_sum, geom_sum_eq hz, ← e_natMul,
    show ((d : ℝ) * (j / d)) = (j : ℤ) by field_simp, e_intCast]
  simp

/-- Sums over residues twisted by a nontrivial character of a slowly varying function. -/
theorem block_sum (d : ℕ) (hd : 1 ≤ d) (j : ℤ) (hj : ¬ (d : ℤ) ∣ j) (g : ℕ → ℂ) (κ : ℝ)
    (hκ : 0 ≤ κ) (hg1 : ∀ i, ‖g i‖ ≤ 1) (hgl : ∀ i i', ‖g i - g i'‖ ≤ κ * |(i : ℝ) - i'|) :
    ∀ len s : ℕ, ‖∑ i ∈ range len, e (j * ((s + i : ℕ) : ℝ) / d) * g (s + i)‖ ≤
      κ * d * len + d := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
  intro s
  by_cases hl : len < d
  · calc _ ≤ ∑ i ∈ range len, ‖e (j * ((s + i : ℕ) : ℝ) / d) * g (s + i)‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ range len, (1 : ℝ) := by
          gcongr with i; rw [norm_mul, sd_norm_e, one_mul]; exact hg1 _
      _ = len := by simp
      _ ≤ κ * d * len + d := by
          have : (len : ℝ) ≤ d := by exact_mod_cast hl.le
          nlinarith [mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg d)) (Nat.cast_nonneg len)]
  rw [not_lt] at hl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [sum_range_add]
  have hblock : ‖∑ i ∈ range d, e (j * ((s + i : ℕ) : ℝ) / d) * g (s + i)‖ ≤ κ * d * d := by
    have : ∑ i ∈ range d, e (j * ((s + i : ℕ) : ℝ) / d) * g (s + i) =
        ∑ i ∈ range d, e (j * ((s + i : ℕ) : ℝ) / d) * (g (s + i) - g s) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_e_block d hd j hj s, zero_mul, sub_zero]
    rw [this]
    calc _ ≤ ∑ i ∈ range d, ‖e (j * ((s + i : ℕ) : ℝ) / d) * (g (s + i) - g s)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i ∈ range d, κ * d := by
          gcongr with i hi
          rw [norm_mul, sd_norm_e, one_mul]
          refine (hgl _ _).trans ?_
          gcongr
          have : (i : ℝ) < d := by exact_mod_cast mem_range.mp hi
          push_cast
          rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])]
          linarith
      _ = κ * d * d := by simp; ring
  have hrest := ih m (by omega) (s + d)
  have heq : ∑ x ∈ range m, e (j * ((s + (d + x) : ℕ) : ℝ) / d) * g (s + (d + x)) =
      ∑ i ∈ range m, e (j * ((s + d + i : ℕ) : ℝ) / d) * g (s + d + i) := by
    refine sum_congr rfl fun i _ => ?_
    rw [show s + (d + i) = s + d + i by ring]
  rw [heq] at *
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ κ * d * d + (κ * d * m + d) := add_le_add hblock hrest
    _ = κ * d * ((d + m : ℕ) : ℝ) + d := by push_cast; ring

/-- Riemann sums of a Lipschitz function with step `h`. -/
theorem riemann (G : ℝ → ℂ) (κ : ℝ) (hG : ∀ x y, ‖G x - G y‖ ≤ κ * |x - y|)
    (hc : Continuous G) (h : ℝ) (hh : 0 < h) (x0 : ℝ) :
    ∀ len : ℕ, ‖(h : ℂ) * ∑ i ∈ range len, G (x0 + i * h) - ∫ x in x0..x0 + len * h, G x‖ ≤
      κ * h ^ 2 * len := by
  intro len
  induction len with
  | zero => simp
  | succ len ih =>
    have hcell : ‖(h : ℂ) * G (x0 + len * h) -
        ∫ x in x0 + len * h..x0 + len * h + h, G x‖ ≤ κ * h ^ 2 := by
      have : (h : ℂ) * G (x0 + len * h) = ∫ _ in x0 + len * h..x0 + len * h + h, G (x0 + len * h) := by
        rw [intervalIntegral.integral_const]; simp [Complex.real_smul]
      rw [this, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hc.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := κ * h) ?_).trans ?_
      · intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        refine (hG _ _).trans ?_
        have hk : 0 ≤ κ := by
          have := hG 0 1; have h0 := norm_nonneg (G 0 - G 1); norm_num at this; linarith
        gcongr
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
      · rw [show x0 + len * h + h - (x0 + len * h) = h by ring, abs_of_pos hh]; nlinarith [hh]
    rw [sum_range_succ, mul_add, show x0 + ((len + 1 : ℕ) : ℝ) * h = x0 + len * h + h by
      push_cast; ring, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    calc _ = ‖((h : ℂ) * ∑ i ∈ range len, G (x0 + i * h) - ∫ x in x0..x0 + len * h, G x) +
          ((h : ℂ) * G (x0 + len * h) - ∫ x in x0 + len * h..x0 + len * h + h, G x)‖ := by
          congr 1; ring
      _ ≤ κ * h ^ 2 * len + κ * h ^ 2 := (norm_add_le _ _).trans (add_le_add ih hcell)
      _ = _ := by push_cast; ring

theorem sum_e_indicator (d : ℕ) (hd : 1 ≤ d) (f : ℕ) :
    ∑ j ∈ range d, e (j * (f : ℝ) / d) = if d ∣ f then (d : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    have : ∀ j ∈ range d, e (j * ((d * m : ℕ) : ℝ) / d) = 1 := by
      intro j _
      rw [show (j * ((d * m : ℕ) : ℝ) / d) = ((j * m : ℕ) : ℤ) by
        push_cast; field_simp]
      exact e_intCast _
    rw [sum_congr rfl this]; simp
  · have hj : ¬ (d : ℤ) ∣ (f : ℤ) := by exact_mod_cast h
    have := sum_e_block d hd f hj 0
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    congr 1; push_cast; ring

/-- Moving the endpoints of an integral of a function bounded by `B`. -/
theorem norm_integral_sub_integral_le (G : ℝ → ℂ) (hc : Continuous G) (B : ℝ)
    (hB : ∀ x, ‖G x‖ ≤ B) (a b a' b' : ℝ) :
    ‖(∫ x in a..b, G x) - ∫ x in a'..b', G x‖ ≤ B * (|a - a'| + |b - b'|) := by
  rw [intervalIntegral.integral_interval_sub_interval_comm (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine (norm_sub_le _ _).trans ?_
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a') (f := G)
    (C := B) (fun x _ => hB x)
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := b') (f := G)
    (C := B) (fun x _ => hB x)
  rw [abs_sub_comm] at h1 h2
  linarith

/-- `Ψ(x) = ∫_{1/2}^1 e(cxy) dy`. -/
noncomputable def sd_psi (c x : ℝ) : ℂ := ∫ y in (1/2 : ℝ)..1, e (c * x * y)

theorem sd_norm_psi_le (c x : ℝ) : ‖sd_psi c x‖ ≤ 1 / 2 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun y _ => ?_).trans ?_
  · rw [sd_norm_e]
  · norm_num

theorem sd_psi_lipschitz (c x x' : ℝ) : ‖sd_psi c x - sd_psi c x'‖ ≤ π * |c| * |x - x'| := by
  have hi : ∀ z : ℝ, IntervalIntegrable (fun y : ℝ => e (c * z * y)) volume (1/2) 1 :=
    fun z => (sd_continuous_e.comp (by fun_prop : Continuous fun y : ℝ => c * z * y)).intervalIntegrable _ _
  rw [sd_psi, sd_psi, ← intervalIntegral.integral_sub (hi x) (hi x')]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 2 * π * (|c| * |x - x'|)) fun y hy => ?_).trans ?_
  · rw [Set.uIoc_of_le (by norm_num)] at hy
    refine (norm_e_sub _ _).trans ?_
    have : |c * x * y - c * x' * y| ≤ |c| * |x - x'| := by
      rw [show c * x * y - c * x' * y = c * (x - x') * y by ring, abs_mul, abs_mul,
        abs_of_pos (by linarith [hy.1] : 0 < y)]
      have : 0 ≤ |c| * |x - x'| := by positivity
      nlinarith [hy.2]
    have := Real.pi_pos
    nlinarith
  · norm_num; nlinarith [Real.pi_pos, abs_nonneg c, abs_nonneg (x - x')]

theorem sd_continuous_psi (c : ℝ) : Continuous (sd_psi c) := by
  have hK : 0 ≤ π * |c| := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := ⟨π * |c|, hK⟩) fun x x' => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  exact sd_psi_lipschitz c x x'

/-- Riemann sum with step `1/D` over `[lo/D, (lo+n)/D]`, compared with the integral over `[1/2,1]`. -/
theorem riemann_endpoints (G : ℝ → ℂ) (hc : Continuous G) (κ B : ℝ)
    (hG : ∀ y y', ‖G y - G y'‖ ≤ κ * |y - y'|) (hB : ∀ y, ‖G y‖ ≤ B)
    (D : ℝ) (hD : 0 < D) (lo n : ℕ) (hlo : |(lo : ℝ) / D - 1 / 2| ≤ 1 / D)
    (hn : |((lo : ℝ) + n) / D - 1| ≤ 1 / D) :
    ‖∑ i ∈ range n, G (((lo + i : ℕ) : ℝ) / D) - D * ∫ y in (1/2 : ℝ)..1, G y‖ ≤
      κ * n / D + 2 * B := by
  have hr := riemann G κ hG hc (1 / D) (by positivity) (lo / D) n
  have he := norm_integral_sub_integral_le G hc B hB (lo / D) (lo / D + n * (1 / D)) (1/2) 1
  have hsum : ∑ i ∈ range n, G (((lo + i : ℕ) : ℝ) / D) =
      (D : ℂ) * (((1 / D : ℝ) : ℂ) * ∑ i ∈ range n, G (lo / D + i * (1 / D))) := by
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hD.ne', Complex.ofReal_one, one_mul]
    refine sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  rw [hsum, show (D : ℂ) * (((1 / D : ℝ) : ℂ) * ∑ i ∈ range n, G (lo / D + i * (1 / D))) -
      D * ∫ y in (1/2 : ℝ)..1, G y =
      D * ((((1 / D : ℝ) : ℂ) * ∑ i ∈ range n, G (lo / D + i * (1 / D)) -
        ∫ x in lo / D..lo / D + n * (1 / D), G x) +
        ((∫ x in lo / D..lo / D + n * (1 / D), G x) - ∫ y in (1/2 : ℝ)..1, G y)) by ring]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  have h2 : |(lo : ℝ) / D + n * (1 / D) - 1| ≤ 1 / D := by
    rw [show (lo : ℝ) / D + n * (1 / D) = ((lo : ℝ) + n) / D by ring]; exact hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  calc D * ‖_ + _‖ ≤ D * (κ * (1 / D) ^ 2 * n + B * (1 / D + 1 / D)) := by
        gcongr
        refine (norm_add_le _ _).trans (add_le_add hr (he.trans ?_))
        gcongr
    _ = κ * n / D + 2 * B := by field_simp; ring

/-- The inner sum when `d` does not divide the frequency. -/
theorem inner_nondiv (D : ℝ) (hD : 0 < D) (d : ℕ) (hd : 1 ≤ d) (j : ℤ) (hj : ¬ (d : ℤ) ∣ j)
    (c x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (lo n : ℕ) :
    ‖∑ i ∈ range n, e (j * ((lo + i : ℕ) : ℝ) / d) * e (c * x * (((lo + i : ℕ) : ℝ) / D))‖ ≤
      2 * π * |c| / D * d * n + d := by
  refine block_sum d hd j hj (fun i => e (c * x * ((i : ℝ) / D))) (2 * π * |c| / D)
    (by positivity) (fun i => (sd_norm_e _).le) (fun i i' => ?_) n lo
  refine (norm_e_sub _ _).trans ?_
  rw [show c * x * ((i : ℝ) / D) - c * x * ((i' : ℝ) / D) = c * x * ((i : ℝ) - i') / D by ring,
    abs_div, abs_mul, abs_mul, abs_of_pos hD, abs_of_nonneg hx0]
  have : |c| * x * |(i : ℝ) - i'| ≤ |c| * |(i : ℝ) - i'| := by
    have := mul_nonneg (abs_nonneg c) (abs_nonneg ((i : ℝ) - i'))
    nlinarith
  calc 2 * π * (|c| * x * |(i : ℝ) - i'| / D) ≤ 2 * π * (|c| * |(i : ℝ) - i'| / D) := by
        gcongr
    _ = _ := by ring

/-- The inner sum when `d` divides the frequency. -/
theorem inner_div (D : ℝ) (hD : 0 < D) (c x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (lo n : ℕ)
    (hlo : |(lo : ℝ) / D - 1 / 2| ≤ 1 / D) (hn : |((lo : ℝ) + n) / D - 1| ≤ 1 / D) :
    ‖∑ i ∈ range n, e (c * x * (((lo + i : ℕ) : ℝ) / D)) - D * sd_psi c x‖ ≤
      2 * π * |c| * n / D + 2 := by
  have := riemann_endpoints (fun y => e (c * x * y)) (sd_continuous_e.comp (by fun_prop))
    (2 * π * |c|) 1 (fun y y' => ?_) (fun y => (sd_norm_e _).le) D hD lo n hlo hn
  · simpa [sd_psi] using this
  refine (norm_e_sub _ _).trans ?_
  rw [show c * x * y - c * x * y' = c * x * (y - y') by ring, abs_mul, abs_mul, abs_of_nonneg hx0]
  have h0 := mul_nonneg (abs_nonneg c) (abs_nonneg (y - y'))
  have h1 : |c| * x * |y - y'| ≤ |c| * |y - y'| := by nlinarith
  have := Real.pi_pos
  calc 2 * π * (|c| * x * |y - y'|) ≤ 2 * π * (|c| * |y - y'|) := by gcongr
    _ = _ := by ring

theorem outer_zero (D : ℝ) (hD : 0 < D) (c : ℝ) (lo n : ℕ)
    (hlo : |(lo : ℝ) / D - 1 / 2| ≤ 1 / D) (hn : |((lo : ℝ) + n) / D - 1| ≤ 1 / D) :
    ‖∑ i ∈ range n, sd_psi c (((lo + i : ℕ) : ℝ) / D) - D * ∫ x in (1/2 : ℝ)..1, sd_psi c x‖ ≤
      π * |c| * n / D + 1 := by
  have := riemann_endpoints (sd_psi c) (sd_continuous_psi c) (π * |c|) (1 / 2)
    (sd_psi_lipschitz c) (sd_norm_psi_le c) D hD lo n hlo hn
  linarith

theorem outer_nonzero (D : ℝ) (hD : 0 < D) (d : ℕ) (hd : 1 ≤ d) (j : ℤ) (hj : ¬ (d : ℤ) ∣ j)
    (c : ℝ) (lo n : ℕ) :
    ‖∑ i ∈ range n, e (j * ((lo + i : ℕ) : ℝ) / d) * sd_psi c (((lo + i : ℕ) : ℝ) / D)‖ ≤
      π * |c| / D * d * n + d := by
  refine block_sum d hd j hj (fun i => sd_psi c ((i : ℝ) / D)) (π * |c| / D)
    (by positivity) (fun i => (sd_norm_psi_le c _).trans (by norm_num)) (fun i i' => ?_) n lo
  refine (sd_psi_lipschitz c _ _).trans (le_of_eq ?_)
  rw [show (i : ℝ) / D - (i' : ℝ) / D = ((i : ℝ) - i') / D by ring, abs_div, abs_of_pos hD]
  ring

/-- (4) for one pair of prime tuples, with `c = u V V'`. -/
theorem pair_bound (D : ℝ) (hD : 64 ≤ D) (lo n : ℕ)
    (hlo : |(lo : ℝ) / D - 1 / 2| ≤ 1 / D) (hn : |((lo : ℝ) + n) / D - 1| ≤ 1 / D)
    (hnD : D / 3 ≤ n) (hnD' : (n : ℝ) ≤ D) (hDn : |D - 2 * n| ≤ 2)
    (hx : ∀ i < n, ((lo + i : ℕ) : ℝ) ≤ D)
    (d : ℕ) (hd : 1 ≤ d) (μ : ℤ) (hμ : ∀ f : ℕ, (d : ℤ) ∣ μ * f ↔ d ∣ f) (c : ℝ) :
    ‖(∑ i' ∈ range n, ∑ i ∈ range n,
        e (μ * ((lo + i : ℕ) : ℝ) * ((lo + i' : ℕ) : ℝ) / d +
          c * (((lo + i : ℕ) : ℝ) / D) * (((lo + i' : ℕ) : ℝ) / D))) / (n : ℂ) ^ 2 -
      (∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (c * x * y)) / d‖ ≤
      2 ^ 10 * (d * (1 + |c|)) / D := by
  have hD0 : 0 < D := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set xs : ℕ → ℝ := fun i' => ((lo + i' : ℕ) : ℝ) / D with hxs
  have hx01 : ∀ i' < n, 0 ≤ xs i' ∧ xs i' ≤ 1 := fun i' hi' =>
    ⟨by positivity, by rw [hxs]; exact (div_le_one hD0).mpr (hx i' hi')⟩
  set Inner : ℕ → ℂ := fun i' => ∑ i ∈ range n,
    e ((μ * (lo + i' : ℕ) : ℤ) * ((lo + i : ℕ) : ℝ) / d) * e (c * xs i' * (((lo + i : ℕ) : ℝ) / D))
    with hInner
  set Main : ℕ → ℂ := fun i' => if d ∣ (lo + i') then (D : ℂ) * sd_psi c (xs i') else 0 with hMain
  have hterm : ∀ i' ∈ range n, ∑ i ∈ range n,
      e (μ * ((lo + i : ℕ) : ℝ) * ((lo + i' : ℕ) : ℝ) / d +
        c * (((lo + i : ℕ) : ℝ) / D) * (((lo + i' : ℕ) : ℝ) / D)) = Inner i' := by
    intro i' _
    refine sum_congr rfl fun i _ => ?_
    rw [← sd_e_add]; congr 1; simp only [hxs]; push_cast; ring
  rw [sum_congr rfl hterm]
  -- step 1: inner sums
  have hstep1 : ∀ i' ∈ range n, ‖Inner i' - Main i'‖ ≤ 2 * π * |c| * d + 2 * d := by
    intro i' hi'
    have hi'n := mem_range.mp hi'
    obtain ⟨h0, h1⟩ := hx01 i' hi'n
    by_cases hdv : d ∣ (lo + i')
    · simp only [hMain, if_pos hdv]
      obtain ⟨k, hk⟩ := hdv
      have hone : ∀ i ∈ range n, e ((μ * (lo + i' : ℕ) : ℤ) * ((lo + i : ℕ) : ℝ) / d) *
          e (c * xs i' * (((lo + i : ℕ) : ℝ) / D)) = e (c * xs i' * (((lo + i : ℕ) : ℝ) / D)) := by
        intro i _
        rw [show ((μ * (lo + i' : ℕ) : ℤ) : ℝ) * ((lo + i : ℕ) : ℝ) / d =
            ((μ * k * (lo + i : ℕ) : ℤ) : ℝ) by
          rw [hk]; push_cast; field_simp, e_intCast, one_mul]
      simp only [hInner]; rw [sum_congr rfl hone]
      refine (inner_div D hD0 c (xs i') h0 h1 lo n hlo hn).trans ?_
      have : 2 * π * |c| * n / D ≤ 2 * π * |c| := by
        rw [div_le_iff₀ hD0]; have := Real.pi_pos
        nlinarith [abs_nonneg c, mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * π) (abs_nonneg c)) (by linarith : (0:ℝ) ≤ D - n)]
      nlinarith [Real.pi_pos, abs_nonneg c, mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg c)) (by linarith : (0:ℝ) ≤ d - 1)]
    · simp only [hMain, if_neg hdv, sub_zero]
      have hj : ¬ (d : ℤ) ∣ μ * (lo + i' : ℕ) := fun h => hdv ((hμ _).mp h)
      refine (inner_nondiv D hD0 d hd _ hj c (xs i') h0 h1 lo n).trans ?_
      have : 2 * π * |c| / D * d * n ≤ 2 * π * |c| * d := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hD0]
        have := Real.pi_pos
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * π) (abs_nonneg c)) (by linarith : (0:ℝ) ≤ d)) (by linarith : (0:ℝ) ≤ D - n)]
      linarith
  have hS1 : ‖∑ i' ∈ range n, Inner i' - ∑ i' ∈ range n, Main i'‖ ≤
      n * (2 * π * |c| * d + 2 * d) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum hstep1).trans (le_of_eq ?_)
    simp; ring
  -- step 2: the indicator
  set J : ℂ := ∫ x in (1/2 : ℝ)..1, sd_psi c x with hJ
  set S : ℕ → ℂ := fun j => ∑ i' ∈ range n, e (j * ((lo + i' : ℕ) : ℝ) / d) * sd_psi c (xs i')
    with hS
  have hMainS : (d : ℂ) * ∑ i' ∈ range n, Main i' = D * ∑ j ∈ range d, S j := by
    rw [mul_sum, hS, sum_comm, mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    simp only [hMain]
    rw [← sum_mul, sum_e_indicator d hd]
    split_ifs <;> ring
  have hSj : ∀ j ∈ range d, ‖S j - (if j = 0 then (D : ℂ) * J else 0)‖ ≤ π * |c| * d + d := by
    intro j hj
    split_ifs with hj0
    · subst hj0
      have : S 0 = ∑ i ∈ range n, sd_psi c (((lo + i : ℕ) : ℝ) / D) := by
        simp only [hS, Nat.cast_zero, zero_mul, zero_div]
        refine sum_congr rfl fun i _ => ?_
        rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, e_intCast, one_mul]
      rw [this]
      refine (outer_zero D hD0 c lo n hlo hn).trans ?_
      have : π * |c| * n / D ≤ π * |c| := by
        rw [div_le_iff₀ hD0]
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg c)) (by linarith : (0:ℝ) ≤ D - n)]
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg c)) (by linarith : (0:ℝ) ≤ d - 1)]
    · rw [sub_zero]
      have hjd : j < d := mem_range.mp hj
      have hj' : ¬ (d : ℤ) ∣ (j : ℤ) := by
        intro h
        have := Int.le_of_dvd (by omega) h
        omega
      have := outer_nonzero D hD0 d hd j hj' c lo n
      simp only [hS]
      refine (le_of_eq_of_le ?_ this).trans ?_
      · congr 1
      have : π * |c| / D * d * n ≤ π * |c| * d := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hD0]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg c)) (by linarith : (0:ℝ) ≤ d)) (by linarith : (0:ℝ) ≤ D - n)]
      linarith
  have hS2 : ‖∑ j ∈ range d, S j - D * J‖ ≤ d * (π * |c| * d + d) := by
    have : ∑ j ∈ range d, S j - D * J =
        ∑ j ∈ range d, (S j - (if j = 0 then (D : ℂ) * J else 0)) := by
      rw [sum_sub_distrib, sum_ite_eq' (range d) 0, if_pos (mem_range.mpr (by omega))]
    rw [this]
    refine (norm_sum_le _ _).trans ((sum_le_sum hSj).trans (le_of_eq ?_))
    simp; ring
  have hSM : ‖∑ i' ∈ range n, Main i' - D ^ 2 * J / d‖ ≤ D * (π * |c| * d + d) := by
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have : ∑ i' ∈ range n, Main i' - D ^ 2 * J / d = (D / d) * (∑ j ∈ range d, S j - D * J) := by
      have h2 : ∑ i' ∈ range n, Main i' = D * (∑ j ∈ range d, S j) / d := by
        rw [eq_div_iff hdC, mul_comm]; exact hMainS
      rw [h2]; field_simp
    rw [this, norm_mul, norm_div, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos hD0]
    calc D / d * ‖_‖ ≤ D / d * (d * (π * |c| * d + d)) := by gcongr
      _ = _ := by field_simp
  -- step 3: the model
  have hM : (∫ x in (1/2 : ℝ)..1, ∫ y in (1/2 : ℝ)..1, 4 * e (c * x * y)) = 4 * J := by
    simp only [intervalIntegral.integral_const_mul, hJ, sd_psi]
  have hJle : ‖J‖ ≤ 1 / 4 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1/2)
      fun x _ => sd_norm_psi_le c x).trans ?_
    norm_num
  rw [hM]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hid : (∑ i' ∈ range n, Inner i') / (n : ℂ) ^ 2 - 4 * J / d =
      (∑ i' ∈ range n, Inner i' - ∑ i' ∈ range n, Main i') / (n : ℂ) ^ 2 +
      (∑ i' ∈ range n, Main i' - D ^ 2 * J / d) / (n : ℂ) ^ 2 +
      (((D : ℂ) ^ 2 / (n : ℂ) ^ 2 - 4) / d) * J := by
    field_simp; ring
  rw [hid]
  have hq : |D ^ 2 / (n : ℝ) ^ 2 - 4| ≤ 30 / D := by
    rw [show D ^ 2 / (n : ℝ) ^ 2 - 4 = (D - 2 * n) * (D + 2 * n) / (n : ℝ) ^ 2 by
      field_simp; ring, abs_div, abs_mul, abs_of_pos (by positivity : 0 < D + 2 * n),
      abs_of_pos (by positivity : (0:ℝ) < (n : ℝ) ^ 2), div_le_div_iff₀ (by positivity) hD0]
    have h3 : D ≤ 3 * n := by linarith
    have : |D - 2 * ↑n| * (D + 2 * ↑n) * D ≤ 2 * (5 * n) * (3 * n) := by
      gcongr
      · linarith
    nlinarith
  have e1 : ‖(∑ i' ∈ range n, Inner i' - ∑ i' ∈ range n, Main i') / (n : ℂ) ^ 2‖ ≤
      3 * (2 * π * |c| * d + 2 * d) / D := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hD0]
    have hA : 0 ≤ 2 * π * |c| * d + 2 * d := by positivity
    calc _ ≤ n * (2 * π * |c| * d + 2 * d) * D := by gcongr
      _ ≤ 3 * (2 * π * |c| * d + 2 * d) * (n : ℝ) ^ 2 := by
          have h3 : D ≤ 3 * n := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h3 (mul_nonneg hn0.le hA)]
  have e2 : ‖(∑ i' ∈ range n, Main i' - D ^ 2 * J / d) / (n : ℂ) ^ 2‖ ≤
      9 * (π * |c| * d + d) / D := by
    rw [norm_div, norm_pow, Complex.norm_natCast, div_le_div_iff₀ (by positivity) hD0]
    have hA : 0 ≤ π * |c| * d + d := by positivity
    calc _ ≤ D * (π * |c| * d + d) * D := by gcongr
      _ ≤ 9 * (π * |c| * d + d) * (n : ℝ) ^ 2 := by
          have h3 : D ≤ 3 * n := by linarith
          have h4 : D * D ≤ 9 * (n : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h4 hA]
  have e3 : ‖(((D : ℂ) ^ 2 / (n : ℂ) ^ 2 - 4) / d) * J‖ ≤ 30 / D * (1 / 4) := by
    rw [norm_mul, norm_div,
      show ((D : ℂ) ^ 2 / (n : ℂ) ^ 2 - 4) = ((D ^ 2 / (n : ℝ) ^ 2 - 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
    exact mul_le_mul ((div_le_self (abs_nonneg _) hd0).trans hq) hJle (norm_nonneg _)
      (by positivity)
  have hpi : π < 3.2 := by have := Real.pi_lt_d2; norm_num at this ⊢; linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 3 * (2 * π * |c| * d + 2 * d) / D + 9 * (π * |c| * d + d) / D + 30 / D * (1 / 4) :=
        add_le_add (add_le_add e1 e2) e3
    _ ≤ 2 ^ 10 * (d * (1 + |c|)) / D := by
        rw [show 3 * (2 * π * |c| * d + 2 * d) / D + 9 * (π * |c| * d + d) / D + 30 / D * (1 / 4)
            = (3 * (2 * π * |c| * d + 2 * d) + 9 * (π * |c| * d + d) + 30 / 4) / D by ring,
          div_le_div_iff_of_pos_right hD0]
        have hcd := mul_nonneg (abs_nonneg c) (by linarith : (0:ℝ) ≤ d)
        nlinarith [mul_le_mul_of_nonneg_right hpi.le hcd]

end Young.Filler
