/- Source: claude-review-base, Young/FM/Model6.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Model5

/-! `FormsHyp` from `TransferHyp`. -/

open Finset Filter Real

namespace Young.FM
open Young.Review Count1

/-- The primes in `(a, b]`. -/
noncomputable def primesIoc (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

/-- A product of local factors over the primes in `(a, b]`, `a ≥ 1`, is within
`exp(2·5^18/(a+1)) - 1` of one. -/
lemma tail_near_one (a b : ℕ) (T : Finset (Fin 18)) :
    |∏ p ∈ primesIoc a b, locf p T - 1| ≤ exp (5 ^ 18 * (2 / ((a:ℝ) + 1))) - 1 := by
  have pn := prod_near_one (primesIoc a b) (fun p => locf p T - 1) (fun p => 5 ^ 18 / (p:ℝ) ^ 2)
    (fun p _ => by positivity) (fun p _ => locf_bound p _)
  have e : ∀ p, 1 + (locf p T - 1) = locf p T := fun p => by ring
  simp only [e] at pn
  refine pn.trans ?_
  gcongr
  rw [show (∑ p ∈ primesIoc a b, (5:ℝ) ^ 18 / (p:ℝ) ^ 2) = 5 ^ 18 * ∑ p ∈ primesIoc a b,
    ((p:ℝ) ^ 2)⁻¹ by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
  gcongr
  have sub : primesIoc a b ⊆ Ioo a (b + 1) := by
    intro p hp
    simp only [primesIoc, mem_filter, mem_Ioc] at hp
    exact mem_Ioo.mpr ⟨hp.1.1, by omega⟩
  calc ∑ p ∈ primesIoc a b, ((p:ℝ) ^ 2)⁻¹ ≤ ∑ p ∈ Ioo a (b + 1), ((p:ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := sum_Ioo_inv_sq_le _ _

lemma exp_sub_one_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x - 1 ≤ 2 * x := by
  have := abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at this
  exact (le_abs_self _).trans this

lemma PR_split {R z : ℝ} (hz : 2 ≤ z) (hzR : z ≤ R) (S : Finset (Fin 4 × Bool)) :
    ∏ p ∈ PR R, locf p (Tset z S p) =
      (∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2), locf p univ) *
        ∏ p ∈ primesIoc ⌊z⌋₊ ⌊R⌋₊, locf p (lamForms S) := by
  have fz : ⌊z⌋₊ ≤ ⌊R⌋₊ := Nat.floor_le_floor hzR
  have z2 : 2 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have e : PR R = (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2) ∪
      primesIoc ⌊z⌋₊ ⌊R⌋₊ := by
    ext p
    simp only [PR, primesIoc, mem_union, mem_filter, mem_range, mem_Ioc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hp : p ≤ ⌊z⌋₊
      · exact Or.inl ⟨by omega, h2, h3⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by omega, h2, h3⟩
      · exact ⟨by omega, h3, by omega⟩
  rw [e, prod_union]
  · congr 1
    · refine prod_congr rfl fun p hp => ?_
      simp only [mem_filter, mem_range] at hp
      unfold Tset; rw [if_pos (by omega)]
    · refine prod_congr rfl fun p hp => ?_
      simp only [primesIoc, mem_filter, mem_Ioc] at hp
      unfold Tset; rw [if_neg (by omega)]
  · rw [disjoint_left]
    intro p h1 h2
    simp only [primesIoc, mem_filter, mem_range, mem_Ioc] at h1 h2
    omega

lemma largeP_split {X R : ℝ} (h1 : log X ^ 12 ≤ R) (h2 : R ≤ Yof X) (S : Finset (Fin 4 × Bool)) :
    ∏ p ∈ largeP X, locf p (lamForms S) =
      (∏ p ∈ primesIoc ⌊log X ^ 12⌋₊ ⌊R⌋₊, locf p (lamForms S)) *
        ∏ p ∈ primesIoc ⌊R⌋₊ ⌊Yof X⌋₊, locf p (lamForms S) := by
  have f1 : ⌊log X ^ 12⌋₊ ≤ ⌊R⌋₊ := Nat.floor_le_floor h1
  have f2 : ⌊R⌋₊ ≤ ⌊Yof X⌋₊ := Nat.floor_le_floor h2
  rw [← prod_union]
  · congr 1
    ext p
    simp only [largeP, primesIoc, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      by_cases hp : p ≤ ⌊R⌋₊
      · exact Or.inl ⟨⟨a, hp⟩, c⟩
      · exact Or.inr ⟨⟨by omega, b⟩, c⟩
    · rintro (⟨⟨a, b⟩, c⟩ | ⟨⟨a, b⟩, c⟩)
      · exact ⟨⟨a, by omega⟩, c⟩
      · exact ⟨⟨by omega, b⟩, c⟩
  · rw [disjoint_left]
    intro p h1 h2
    simp only [primesIoc, mem_filter, mem_Ioc] at h1 h2
    omega

lemma R_le_Y (c0 : ℕ) {u : ℝ} (hu : 1 ≤ u) (hc : 3 * (c0:ℝ) ≤ u ^ (1/10 : ℝ)) :
    u ^ c0 ≤ exp (u ^ (9/10 : ℝ)) := by
  have u0 : 0 < u := by linarith
  rw [← exp_log (pow_pos u0 c0), log_pow]
  apply exp_le_exp.mpr
  have Llog : log u ≤ u ^ (4/10 : ℝ) / (4/10) := log_le_rpow_div u0.le (by norm_num)
  have a : u ^ (4/10 : ℝ) ≤ u ^ (8/10 : ℝ) := rpow_le_rpow_of_exponent_le hu (by norm_num)
  have u9 : u ^ (9/10 : ℝ) = u ^ (8/10 : ℝ) * u ^ (1/10 : ℝ) := by
    rw [← rpow_add u0]; norm_num
  have c00 : (0:ℝ) ≤ c0 := Nat.cast_nonneg _
  have : 0 ≤ u ^ (4/10 : ℝ) := by positivity
  calc (c0:ℝ) * log u ≤ c0 * (u ^ (4/10 : ℝ) / (4/10)) := mul_le_mul_of_nonneg_left Llog c00
    _ = u ^ (4/10 : ℝ) * (2.5 * c0) := by ring
    _ ≤ u ^ (8/10 : ℝ) * u ^ (1/10 : ℝ) := by
        apply mul_le_mul a (by linarith) (by positivity) (by positivity)
    _ = _ := u9.symm

/-- The local factors for `p ≤ z` (as in `Main`). -/
lemma E0_bound (zf : ℕ) :
    0 ≤ ∏ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), locf p univ ∧
      ∏ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), locf p univ ≤ exp (5 ^ 18) := by
  refine ⟨prod_nonneg fun p _ => locf_nonneg p _, ?_⟩
  have pn := prod_near_one ((range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2))
    (fun p => locf p univ - 1) (fun p => 5 ^ 18 / (p:ℝ) ^ 2) (fun p _ => by positivity)
    (fun p _ => locf_bound p _)
  have e : ∀ p, 1 + (locf p univ - 1) = locf p univ := fun p => by ring
  simp only [e] at pn
  have hs : ∑ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), (5:ℝ) ^ 18 / (p:ℝ) ^ 2 ≤
      5 ^ 18 := by
    rw [show (∑ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), (5:ℝ) ^ 18 / (p:ℝ) ^ 2) =
      5 ^ 18 * ∑ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), ((p:ℝ) ^ 2)⁻¹ by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    have sub : (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2) ⊆ Ioo 2 (zf + 1) := by
      intro p hp
      simp only [mem_filter, mem_range] at hp
      have := hp.2.1.two_le
      exact mem_Ioo.mpr ⟨by omega, hp.1⟩
    have : ∑ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), ((p:ℝ) ^ 2)⁻¹ ≤ 1 := by
      calc _ ≤ ∑ p ∈ Ioo 2 (zf + 1), ((p:ℝ) ^ 2)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ ≤ 2 / ((2:ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le _ _
        _ ≤ 1 := by norm_num
    nlinarith
  have e1 : ∏ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), locf p univ - 1 ≤
      exp (∑ p ∈ (range (zf + 1)).filter (fun p => p.Prime ∧ p ≠ 2), (5:ℝ) ^ 18 / (p:ℝ) ^ 2) - 1 :=
    (abs_le.mp pn).2
  have h2 := exp_le_exp.mpr hs
  exact ((sub_le_sub_iff_right (1:ℝ)).mp e1).trans h2

set_option maxHeartbeats 1000000 in
theorem formsHyp_of_transfer (hT : TransferHyp) : FormsHyp := by
  obtain ⟨c0, hc0, C1, C1pos, hev⟩ := hT
  set K5 : ℝ := 5 ^ 18
  set M3 : ℝ := 2 ^ 18 * 9 ^ 7 * exp K5 * exp 1 * (4 * K5)
  set D : ℝ := 18 * (c0:ℝ) + 200 * ((c0:ℝ) + 1) + 1 + (4 + 7 * c0) * (200 * ((c0:ℝ) + 1) + 1) + 31
  refine ⟨C1 + 3 + 2 ^ 18 * 9 ^ 7, by positivity, ?_⟩
  -- thresholds on u = log X
  have tu : Tendsto (fun X : ℝ => log X) atTop atTop := tendsto_log_atTop
  have tr : Tendsto (fun X : ℝ => log X ^ (1/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tu
  filter_upwards [hev, tu.eventually_ge_atTop (exp 35), tu.eventually_ge_atTop M3,
    tr.eventually_ge_atTop (7 * D), tr.eventually_ge_atTop (3 * (c0:ℝ))]
    with X hX h35 hM3 hD hc
  set u := log X with hu
  have e35 : (1:ℝ) ≤ exp 35 := one_le_exp (by norm_num)
  have u1 : 1 ≤ u := e35.trans h35
  have u0 : 0 < u := by linarith
  set Y := Yof X with hYdef
  have Yeq : Y = exp (u ^ (9/10 : ℝ)) := rfl
  have Y1 : 1 ≤ Y := one_le_exp (by positivity)
  set z := u ^ 12
  set R := u ^ c0
  have K50 : 0 < K5 := by positivity
  have M3ge : 4 * K5 ≤ M3 := by
    have a1 : (1:ℝ) ≤ 2 ^ 18 * 9 ^ 7 := by norm_num
    have a2 := one_le_exp K50.le
    have a3 := one_le_exp (zero_le_one' ℝ)
    have : 1 ≤ 2 ^ 18 * 9 ^ 7 * exp K5 * exp 1 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3
    exact le_mul_of_one_le_left (by positivity) this
  have uz : u ≤ z := by
    simp only [z]; calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ 12 := pow_le_pow_right₀ u1 (by norm_num)
  have hz2 : 2 ≤ z := by linarith [M3ge, hM3]
  have hz4 : 4 * K5 ≤ z := by linarith
  have hzR : z ≤ R := pow_le_pow_right₀ u1 (by omega)
  have hRY : R ≤ Y := R_le_Y c0 u1 hc
  have R14 : u ^ 14 ≤ R := pow_le_pow_right₀ u1 hc0
  -- the volume factor
  refine ⟨2 ^ 18 * (Bx Y).card, by positivity, ?_, ?_⟩
  · have := Bx_card_le (by linarith : (0:ℝ) ≤ Y)
    have Y9 : (8 * Y + 1) ^ 7 ≤ 9 ^ 7 * Y ^ 7 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 7
    have : 0 ≤ C1 + 3 := by linarith
    nlinarith [pow_pos (by linarith : (0:ℝ) < Y) 7]
  intro S hS
  have hT := hX S hS
  -- the model sum
  have hM := model_explicit Y1 hz2 hzR S (Kdep c0 u)
  have p1 := part1 c0 h35 Y1
  have p2 := part2 c0 h35 hD
  rw [← Yeq] at p2
  have hM' : |Pw (Cz R) z Y S - 2 ^ 18 * (Bx Y).card * ∏ p ∈ PR R, locf p (Tset z S p)| ≤
      2 * (Y ^ 7 / u ^ 13) := by
    refine hM.trans ?_
    rw [mul_add]; linarith
  -- the Euler product from R to Y
  rw [PR_split hz2 hzR S] at hM'
  have hfl : (⌊z⌋₊ : ℕ) = ⌊log X ^ 12⌋₊ := rfl
  set E0 := ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ 2), locf p univ
  have E0s : ∏ p ∈ smallP X, locf p univ = E0 := rfl
  obtain ⟨E00, E0le⟩ := E0_bound ⌊z⌋₊
  set Pm := ∏ p ∈ primesIoc ⌊z⌋₊ ⌊R⌋₊, locf p (lamForms S)
  set Pr' := ∏ p ∈ primesIoc ⌊R⌋₊ ⌊Y⌋₊, locf p (lamForms S)
  have hL : ∏ p ∈ largeP X, locf p (lamForms S) = Pm * Pr' := largeP_split hzR hRY S
  have fz1 : z ≤ (⌊z⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one z).le
  have fR1 : R ≤ (⌊R⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one R).le
  have hPm := tail_near_one ⌊z⌋₊ ⌊R⌋₊ (lamForms S)
  have hPr := tail_near_one ⌊R⌋₊ ⌊Y⌋₊ (lamForms S)
  have x1 : K5 * (2 / ((⌊z⌋₊ : ℝ) + 1)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  have x2 : K5 * (2 / ((⌊R⌋₊ : ℝ) + 1)) ≤ 2 * K5 / R := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have R1 : 1 ≤ R := le_trans (by linarith) hzR
  have x2' : 2 * K5 / R ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have Pm_abs : |Pm| ≤ exp 1 := by
    have h1 : |Pm - 1| ≤ exp (K5 * (2 / ((⌊z⌋₊ : ℝ) + 1))) - 1 := hPm
    have h2 : exp (K5 * (2 / ((⌊z⌋₊ : ℝ) + 1))) ≤ exp 1 := exp_le_exp.mpr x1
    have h3 := abs_sub_abs_le_abs_sub Pm 1
    rw [abs_one] at h3
    linarith
  have Pr_near : |Pr' - 1| ≤ 4 * K5 / R := by
    refine hPr.trans ?_
    have := exp_sub_one_le_two (by positivity) (x2.trans x2')
    calc _ ≤ 2 * (K5 * (2 / ((⌊R⌋₊ : ℝ) + 1))) := this
      _ ≤ 2 * (2 * K5 / R) := by linarith
      _ = 4 * K5 / R := by ring
  have V0b : 2 ^ 18 * ((Bx Y).card : ℝ) ≤ 2 ^ 18 * 9 ^ 7 * Y ^ 7 := by
    have := Bx_card_le (by linarith : (0:ℝ) ≤ Y)
    have Y9 : (8 * Y + 1) ^ 7 ≤ 9 ^ 7 * Y ^ 7 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 7
    nlinarith
  have third : |2 ^ 18 * ((Bx Y).card : ℝ) * (E0 * Pm) - 2 ^ 18 * (Bx Y).card * E0 * (Pm * Pr')| ≤
      Y ^ 7 / u ^ 13 := by
    have eq : 2 ^ 18 * ((Bx Y).card : ℝ) * (E0 * Pm) - 2 ^ 18 * (Bx Y).card * E0 * (Pm * Pr') =
        (2 ^ 18 * (Bx Y).card) * E0 * Pm * (1 - Pr') := by ring
    rw [eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ 18 * (Bx Y).card),
      abs_of_nonneg E00, abs_sub_comm]
    have V0n : (0:ℝ) ≤ 2 ^ 18 * (Bx Y).card := by positivity
    calc 2 ^ 18 * ((Bx Y).card : ℝ) * E0 * |Pm| * |Pr' - 1|
        ≤ (2 ^ 18 * 9 ^ 7 * Y ^ 7) * exp K5 * exp 1 * (4 * K5 / R) := by
          gcongr
      _ = Y ^ 7 * (M3 / R) := by simp only [M3]; ring
      _ ≤ Y ^ 7 / u ^ 13 := by
          have hm : M3 / R ≤ 1 / u ^ 13 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc M3 * u ^ 13 ≤ u * u ^ 13 := by gcongr
              _ = u ^ 14 := by ring
              _ ≤ R := R14
              _ = 1 * R := by ring
          calc Y ^ 7 * (M3 / R) ≤ Y ^ 7 * (1 / u ^ 13) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = Y ^ 7 / u ^ 13 := by ring
  -- combine
  rw [E0s, hL]
  have hT' : |P z Y S - Pw (Cz R) z Y S| ≤ C1 * Y ^ 7 / u ^ 13 := hT
  have Y7u : 0 ≤ Y ^ 7 / u ^ 13 := by positivity
  calc |P z Y S - 2 ^ 18 * ((Bx Y).card : ℝ) * E0 * (Pm * Pr')|
      ≤ |P z Y S - Pw (Cz R) z Y S| +
        |Pw (Cz R) z Y S - 2 ^ 18 * (Bx Y).card * (E0 * Pm)| +
        |2 ^ 18 * ((Bx Y).card : ℝ) * (E0 * Pm) - 2 ^ 18 * (Bx Y).card * E0 * (Pm * Pr')| := by
        have := abs_sub_le (P z Y S) (Pw (Cz R) z Y S) (2 ^ 18 * (Bx Y).card * E0 * (Pm * Pr'))
        have := abs_sub_le (Pw (Cz R) z Y S) (2 ^ 18 * (Bx Y).card * (E0 * Pm))
          (2 ^ 18 * (Bx Y).card * E0 * (Pm * Pr'))
        linarith
    _ ≤ C1 * Y ^ 7 / u ^ 13 + 2 * (Y ^ 7 / u ^ 13) + Y ^ 7 / u ^ 13 := by
        gcongr
    _ ≤ (C1 + 3 + 2 ^ 18 * 9 ^ 7) * Y ^ 7 / u ^ 13 := by
        have e : (C1 + 3 + 2 ^ 18 * 9 ^ 7) * Y ^ 7 / u ^ 13 = C1 * Y ^ 7 / u ^ 13 +
            3 * (Y ^ 7 / u ^ 13) + 2 ^ 18 * 9 ^ 7 * (Y ^ 7 / u ^ 13) := by ring
        rw [e]
        have : 0 ≤ 2 ^ 18 * 9 ^ 7 * (Y ^ 7 / u ^ 13) := by positivity
        linarith

end Young.FM
