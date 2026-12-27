/- Source: claude-short-khale, WithBV/ShortKhale/Char.lean. -/
import WithBV.ShortKhale.Interface

/-!
# From one character at a time to the progression (deduction.tex Lemma 4, first part)

`VKChar b` is the bound of Lemma 4 for each character separately, with von Mangoldt
weights: `|B^Lambda_chi(xi) - delta_chi int b(y/Q) y^(-1-i xi) dy| <= exp(-(log X)^0.29)`.
`vkBound_of_vkChar` derives `VKBound b` from it by orthogonality of characters and
Chebyshev's bound `psi - theta << sqrt x log x` for the proper prime powers.
-/

open Real Complex Finset Filter MeasureTheory ArithmeticFunction

namespace ShortKhale

open Review.Almost

/-- `B^Lambda_chi(xi) = sum_n Lambda(n) chi(n) b(n/Q) n^(-1-i xi)`. -/
noncomputable def BLam (b : ℝ → ℝ) (X : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (ξ : ℝ) : ℂ :=
  ∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
    ((Λ n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))

/-- `int_0^infty b(y/Q) y^(-1-i xi) dy`, so that `B0 = Bmain / phi(d)`. -/
noncomputable def Bmain (b : ℝ → ℝ) (X : ℕ) (ξ : ℝ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), ((b (y / Q X) : ℝ) : ℂ) * (y : ℂ) ^ (-(1 + ξ * I))

/-- Lemma 4 for one character, von Mangoldt weights. -/
def VKChar (b : ℝ → ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 →
    ∀ (χ : DirichletCharacter ℂ d) (ξ : ℝ), |ξ| ≤ (X : ℝ) ^ 2 →
      ‖BLam b X χ ξ - (if χ = 1 then Bmain b X ξ else 0)‖ ≤
        Real.exp (-(Real.log X ^ (0.29 : ℝ)))

/-- `lambda` against `Lambda`: the proper prime powers up to `x`. -/
lemma sum_vonMangoldt_sub_lam (N : ℕ) :
    ∑ n ∈ range (N + 1), (Λ n - lam n) = Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    sum_sub_distrib, ← Nat.range_succ_eq_Icc_zero, sum_filter]
  rfl

lemma vonMangoldt_sub_lam_nonneg (n : ℕ) : 0 ≤ Λ n - lam n := by
  unfold lam
  split_ifs with h
  · rw [vonMangoldt_apply_prime h]; simp
  · simp [vonMangoldt_nonneg]

lemma norm_natCast_cpow_neg_one_sub (n : ℕ) (hn : 0 < n) (ξ : ℝ) :
    ‖(n : ℂ) ^ (-(1 + ξ * I))‖ = (n : ℝ)⁻¹ := by
  rw [norm_natCast_cpow_of_pos hn]
  simp [Real.rpow_neg_one]


/-- `b` is bounded. -/
lemma AdmB.bound {b : ℝ → ℝ} (hb : AdmB b) : ∃ C, 1 ≤ C ∧ ∀ y, b y ≤ C := by
  have hcont : Continuous b := hb.1.continuous
  have hcs : HasCompactSupport b := by
    apply HasCompactSupport.intro (isCompact_Icc (a := (1 / 10 : ℝ)) (b := 1 / 3))
    intro y hy
    by_contra hne
    exact hy (Set.Ioo_subset_Icc_self (hb.2.2.1 hne))
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  refine ⟨max C 1, le_max_right _ _, fun y => ?_⟩
  have := hC y
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans (this.trans (le_max_left _ _))

/-- Where `b(n/Q) /= 0`, `1/n < 10/Q`. -/
lemma AdmB.inv_lt {b : ℝ → ℝ} (hb : AdmB b) {n : ℕ} {Qv : ℝ} (hQ : 0 < Qv)
    (h : b (n / Qv) ≠ 0) : 0 < n ∧ (n : ℝ)⁻¹ < 10 / Qv := by
  have hm := hb.2.2.1 h
  have h1 : 1 / 10 < (n : ℝ) / Qv := hm.1
  have hn : (0 : ℝ) < n := by
    by_contra hle
    push Not at hle
    have : (n : ℝ) / Qv ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hQ.le
    linarith
  refine ⟨by exact_mod_cast hn, ?_⟩
  rw [lt_div_iff₀ hQ] at h1
  rw [inv_eq_one_div, div_lt_div_iff₀ hn hQ]
  linarith

open Classical in
/-- Orthogonality: the progression sum as an average over characters. -/
lemma Bsum_eq_char (b : ℝ → ℝ) (X d r : ℕ) [NeZero d] (hr : Nat.Coprime r d) (ξ : ℝ) :
    Bsum b X d r ξ = ((d.totient : ℂ))⁻¹ * ∑ χ : DirichletCharacter ℂ d,
      χ ((r : ZMod d)⁻¹) * ∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
        ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) := by
  have hu : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hr
  have hφ : ((d.totient : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, Bsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n _
  have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod d)
  have hrw : ∀ χ : DirichletCharacter ℂ d,
      χ ((r : ZMod d)⁻¹) * (((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))) =
        (((lam n * b (n / Q X) : ℝ) : ℂ) * (n : ℂ) ^ (-(1 + ξ * I))) *
          (χ ((r : ZMod d)⁻¹) * χ n) := fun χ => by ring
  simp_rw [hrw, ← Finset.mul_sum, horth]
  have hiff : n % d = r % d ↔ (r : ZMod d) = (n : ZMod d) := by
    rw [eq_comm, ZMod.natCast_eq_natCast_iff']
  by_cases h : n % d = r % d
  · rw [if_pos h, if_pos (hiff.mp h)]
    field_simp
  · rw [if_neg h, if_neg (mt hiff.mpr h)]
    simp

/-- The proper prime powers: `|B^lambda_chi - B^Lambda_chi| <= C (10/Q) 2 sqrt(Q/3) log(Q/3)`. -/
lemma lam_sub_vonMangoldt_le (b : ℝ → ℝ) (hb : AdmB b) {C : ℝ} (hC1 : 1 ≤ C) (hC : ∀ y, b y ≤ C)
    (X : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) (ξ : ℝ) (hQ : 3 ≤ Q X) :
    ‖(∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
        ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))) - BLam b X χ ξ‖ ≤
      C * (10 / Q X) * (2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3)) := by
  have hQ0 : 0 < Q X := by linarith
  set N := ⌊Q X / 3⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNle : (N : ℝ) ≤ Q X / 3 := Nat.floor_le (by positivity)
  rw [BLam, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ range (N + 1),
      ‖((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) -
        ((Λ n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))‖ ≤
        (Λ n - lam n) * (C * (10 / Q X)) := by
    intro n _
    have hsub : ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) -
        ((Λ n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) =
        (((lam n - Λ n) * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) := by
      push_cast; ring
    rw [hsub]
    by_cases hbn : b (n / Q X) = 0
    · simp [hbn]
      exact mul_nonneg (vonMangoldt_sub_lam_nonneg n) (by positivity)
    obtain ⟨hn0, hinv⟩ := hb.inv_lt hQ0 hbn
    rw [norm_mul, norm_mul, norm_natCast_cpow_neg_one_sub n hn0, Complex.norm_real,
      Real.norm_eq_abs]
    have hχ := DirichletCharacter.norm_le_one χ (n : ZMod d)
    have hb0 : 0 ≤ b (n / Q X) := hb.2.1 _
    have hd := vonMangoldt_sub_lam_nonneg n
    rw [abs_of_nonpos (by nlinarith : (lam n - Λ n) * b (n / Q X) ≤ 0)]
    have hinv0 : 0 ≤ (n : ℝ)⁻¹ := by positivity
    calc -((lam n - Λ n) * b (n / Q X)) * ‖χ n‖ * (n : ℝ)⁻¹
        ≤ ((Λ n - lam n) * C) * 1 * (10 / Q X) := by
          apply mul_le_mul _ hinv.le hinv0 (by positivity)
          apply mul_le_mul _ hχ (norm_nonneg _) (by positivity)
          nlinarith [hC (n / Q X)]
      _ = (Λ n - lam n) * (C * (10 / Q X)) := by ring
  calc _ ≤ ∑ n ∈ range (N + 1), ‖((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I)) -
        ((Λ n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ range (N + 1), (Λ n - lam n) * (C * (10 / Q X)) := Finset.sum_le_sum hterm
    _ = (Chebyshev.psi N - Chebyshev.theta N) * (C * (10 / Q X)) := by
        rw [← Finset.sum_mul, sum_vonMangoldt_sub_lam]
    _ ≤ (2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3)) * (C * (10 / Q X)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (x := (N : ℝ)) (by exact_mod_cast hN1)
        have h2 : 2 * Real.sqrt N * Real.log N ≤ 2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3) := by
          have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
          apply mul_le_mul _ (Real.log_le_log (by exact_mod_cast hN1) hNle) hl (by positivity)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hNle) (by norm_num)
        linarith [le_abs_self (Chebyshev.psi N - Chebyshev.theta N)]
    _ = C * (10 / Q X) * (2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3)) := by ring


lemma ev_rpow_le_mul {p : ℝ} (hp : p < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, u ^ p ≤ c * u := by
  filter_upwards [(tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < 1 - p)).eventually
    (ge_mem_nhds hc), eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have : u ^ p = u ^ (-(1 - p)) * u := by
    rw [← Real.rpow_add_one hu0.ne']; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right hu hu0.le

/-- The eventual inequalities in `u = log X` used below. -/
lemma ev_char (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ u : ℝ in atTop, u ^ (9 / 10 : ℝ) ≤ u / 2 ∧ 2 * Real.log 3 ≤ u ∧
      40 * C * u ≤ Real.exp (u / 4 - u ^ (0.28 : ℝ)) ∧
      u ^ (0.28 : ℝ) + Real.log 2 ≤ u ^ (0.29 : ℝ) := by
  filter_upwards [ev_rpow_le_mul (by norm_num : (9 / 10 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2),
    ev_rpow_le_mul (by norm_num : (0.28 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 8),
    ev_log_le 1 (1 / 16) (by norm_num) (by norm_num),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.01)).eventually_ge_atTop 2,
    eventually_ge_atTop (max (2 * Real.log 3) (max 1 (16 * Real.log (40 * C))))] with
    u h1 h2 h3 h4 h5
  have hu1 : 1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans h5)
  have hu0 : 0 < u := by linarith
  rw [Real.rpow_one] at h3
  refine ⟨by linarith, (le_max_left _ _).trans h5, ?_, ?_⟩
  · have hlog : Real.log (40 * C * u) ≤ u / 8 := by
      rw [Real.log_mul (by positivity) hu0.ne']
      have := (le_max_right _ _).trans ((le_max_right _ _).trans h5)
      linarith
    calc 40 * C * u = Real.exp (Real.log (40 * C * u)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (u / 4 - u ^ (0.28 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
  · have h28 : 1 ≤ u ^ (0.28 : ℝ) := Real.one_le_rpow hu1 (by norm_num)
    have hsplit : u ^ (0.29 : ℝ) = u ^ (0.01 : ℝ) * u ^ (0.28 : ℝ) := by
      rw [← Real.rpow_add hu0]; norm_num
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [hsplit]
    nlinarith

lemma Q_eq_exp {X : ℕ} (hX : 1 ≤ X) :
    Q X = Real.exp (Real.log X - Real.log X ^ (9 / 10 : ℝ)) := by
  rw [Q, Y, Real.exp_sub, Real.exp_log (by exact_mod_cast hX)]

/-- deduction.tex Lemma 4, the reduction to single characters. -/
theorem vkBound_of_vkChar {b : ℝ → ℝ} (hb : AdmB b) (h : VKChar b) : VKBound b := by
  obtain ⟨C, hC1, hC⟩ := hb.bound
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually (ev_char C hC1), eventually_ge_atTop 1] with
    X hX ⟨h1, h2, h3, h4⟩ hX1
  intro d hd1 hd r hr ξ hξ
  have : NeZero d := ⟨by omega⟩
  set u := Real.log (X : ℝ) with hu
  have hu0 : 0 < u := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); linarith
  set v := u - u ^ (9 / 10 : ℝ) with hv
  have hQ : Q X = Real.exp v := Q_eq_exp hX1
  have hv2 : u / 2 ≤ v := by linarith
  have hQ3 : 3 ≤ Q X := by
    rw [hQ, ← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_le_exp.mpr (by linarith)
  set E := Real.exp (-(u ^ (0.28 : ℝ))) with hE
  -- the prime power error
  have hpp : C * (10 / Q X) * (2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3)) ≤ E / 2 := by
    have hQ0 : 0 < Q X := by linarith
    have hs : Real.sqrt (Q X / 3) ≤ Real.exp (v / 2) := by
      rw [show Real.exp (v / 2) = Real.sqrt (Q X) by
        rw [hQ, Real.sqrt_eq_rpow, ← Real.exp_mul]; ring_nf]
      exact Real.sqrt_le_sqrt (by linarith)
    have hl : Real.log (Q X / 3) ≤ u := by
      have : Real.log (Q X / 3) ≤ Real.log (Q X) := Real.log_le_log (by positivity) (by linarith)
      have hlQ : Real.log (Q X) = v := by rw [hQ, Real.log_exp]
      have : 0 ≤ u ^ (9 / 10 : ℝ) := Real.rpow_nonneg hu0.le _
      linarith
    have hl0 : 0 ≤ Real.log (Q X / 3) := Real.log_nonneg (by linarith)
    have hinv : 10 / Q X * Real.exp (v / 2) = 10 * Real.exp (-(v / 2)) := by
      rw [hQ, div_mul_eq_mul_div, mul_div_assoc, ← Real.exp_sub]; ring_nf
    have hexp : Real.exp (-(v / 2)) ≤ Real.exp (-(u / 4)) := Real.exp_le_exp.mpr (by linarith)
    have hkey : 40 * C * u * Real.exp (-(u / 4)) ≤ E := by
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-(u / 4))).le
      rwa [← Real.exp_add, show u / 4 - u ^ (0.28 : ℝ) + -(u / 4) = -(u ^ (0.28 : ℝ)) by ring] at this
    calc C * (10 / Q X) * (2 * Real.sqrt (Q X / 3) * Real.log (Q X / 3))
        ≤ C * (10 / Q X) * (2 * Real.exp (v / 2) * u) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith) hl hl0 (by positivity)
      _ = 2 * C * u * (10 / Q X * Real.exp (v / 2)) := by ring
      _ = 20 * C * u * Real.exp (-(v / 2)) := by rw [hinv]; ring
      _ ≤ 20 * C * u * Real.exp (-(u / 4)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ E / 2 := by nlinarith [Real.exp_pos (-(u / 4))]
  have hchar : Real.exp (-(u ^ (0.29 : ℝ))) ≤ E / 2 := by
    rw [hE, le_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  -- each character
  have heach : ∀ χ : DirichletCharacter ℂ d,
      ‖(∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
        ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))) -
          (if χ = 1 then Bmain b X ξ else 0)‖ ≤ E := by
    intro χ
    have hA := lam_sub_vonMangoldt_le b hb hC1 hC X χ ξ hQ3
    have hB := hX d hd χ ξ hξ
    calc _ ≤ ‖(∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
          ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))) - BLam b X χ ξ‖ +
          ‖BLam b X χ ξ - (if χ = 1 then Bmain b X ξ else 0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ E / 2 + E / 2 := add_le_add (hA.trans hpp) (hB.trans hchar)
      _ = E := by ring
  -- orthogonality
  have hu' : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hr
  have hinvu : IsUnit ((r : ZMod d)⁻¹) :=
    IsUnit.of_mul_eq_one (r : ZMod d) (by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu')
  have hφ0 : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ : ((d.totient : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hφ0.ne'
  have hmain : ∑ χ : DirichletCharacter ℂ d, χ ((r : ZMod d)⁻¹) *
      (if χ = 1 then Bmain b X ξ else 0) = Bmain b X ξ := by
    rw [Finset.sum_eq_single (1 : DirichletCharacter ℂ d)]
    · simp [MulChar.one_apply hinvu]
    · intro χ _ hχ; simp [hχ]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdiff : Bsum b X d r ξ - B0 b X d ξ = ((d.totient : ℂ))⁻¹ *
      ∑ χ : DirichletCharacter ℂ d, χ ((r : ZMod d)⁻¹) *
        ((∑ n ∈ range (⌊Q X / 3⌋₊ + 1),
          ((lam n * b (n / Q X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-(1 + ξ * I))) -
            (if χ = 1 then Bmain b X ξ else 0)) := by
    have hB0 : B0 b X d ξ = ((d.totient : ℂ))⁻¹ * Bmain b X ξ := rfl
    rw [Bsum_eq_char b X d r hr ξ, hB0]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hmain, mul_sub]
  have hcard : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc ((d.totient : ℝ))⁻¹ * ‖∑ χ : DirichletCharacter ℂ d, χ ((r : ZMod d)⁻¹) * _‖
      ≤ ((d.totient : ℝ))⁻¹ * ∑ χ : DirichletCharacter ℂ d, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
        rw [norm_mul]
        calc _ ≤ 1 * E := mul_le_mul (DirichletCharacter.norm_le_one _ _) (heach χ)
              (norm_nonneg _) (by norm_num)
          _ = E := one_mul E
    _ = E := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp

end ShortKhale
