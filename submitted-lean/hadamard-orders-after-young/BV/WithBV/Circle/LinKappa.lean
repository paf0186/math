/- Source: claude-lean-analytic, LinKappa.lean. -/
/-
Evaluation of the singular series terms `A q` for p3 = p1 + 2 p2 + 2 with
p1 = p2 = 1 mod 4: `A q = μ(m)²/(4 φ(m)³)` for `q = m` or `2m` with `m` odd, and
`A q = 0` when `4 ∣ q`.
-/
import WithBV.Circle.LinMajor
import WithBV.Circle.VinogradovMajorArcEval

open Real Complex Finset
open RHDirect.Vinogradov

namespace Young.Linear

noncomputable section

local notation "μ" => ArithmeticFunction.moebius
local notation "ee" => RHDirect.Vinogradov.e

theorem moebius_eq_zero_of_four_dvd {n : ℕ} (h : 4 ∣ n) : μ n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  have := hs 2 (by simpa using h)
  exact absurd this (by decide)

theorem four_dvd_of_odd {x g : ℕ} (h : 4 ∣ x * g) (hg : Odd g) : 4 ∣ x := by
  have c : Nat.Coprime 4 g := by
    have : Nat.Coprime 2 g := Nat.coprime_two_left.mpr hg
    simpa using Nat.Coprime.pow_left 2 this
  exact c.dvd_of_dvd_mul_right h

theorem four_dvd_of_eight {x g : ℕ} (h : 8 ∣ x * g) (hg : ¬ 4 ∣ g) : 4 ∣ x := by
  rcases Nat.even_or_odd g with ⟨t, ht⟩ | hodd
  · have ht' : g = 2 * t := by omega
    have todd : Odd t := by
      rcases Nat.even_or_odd t with ⟨s, hs⟩ | h
      · exfalso; apply hg; exact ⟨s, by omega⟩
      · exact h
    have : 4 ∣ x * t := by
      rw [ht'] at h
      obtain ⟨k, hk⟩ := h
      exact ⟨k, by nlinarith⟩
    exact four_dvd_of_odd this todd
  · exact (four_dvd_of_odd (dvd_trans (by norm_num) h) hodd)

theorem qj_mul_gj {a q : ℕ} (j : ℕ) : qj a q j * gj a q j = 4 * q :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)

theorem qj_zero {a q : ℕ} (hq : q ≠ 0) (cop : Nat.Coprime a q) : qj a q 0 = q := by
  unfold qj gj
  simp only [zero_mul, add_zero]
  rw [Nat.gcd_mul_left, cop.gcd_eq_one, mul_one]
  omega

/-- If `4a + jq` is odd then `4 ∣ qj`. -/
theorem four_dvd_qj_of_odd {a q j : ℕ} (h : Odd (4 * a + j * q)) : 4 ∣ qj a q j := by
  apply four_dvd_of_odd (g := gj a q j)
  · rw [qj_mul_gj]; exact dvd_mul_right 4 q
  · exact Odd.of_dvd_nat h (Nat.gcd_dvd_left _ _)

/-- If `q` is even and `4a + jq` is twice an odd number then `4 ∣ qj`. -/
theorem four_dvd_qj_of_even {a q j : ℕ} (hq : Even q) (h : ¬ 4 ∣ (4 * a + j * q)) :
    4 ∣ qj a q j := by
  apply four_dvd_of_eight (g := gj a q j)
  · rw [qj_mul_gj]; obtain ⟨t, ht⟩ := hq; exact ⟨t, by omega⟩
  · intro h4; exact h (dvd_trans h4 (Nat.gcd_dvd_left _ _))

theorem mu_div_phi_zero {n : ℕ} (h : 4 ∣ n) : (μ n : ℂ) / (n.totient : ℂ) = 0 := by
  rw [moebius_eq_zero_of_four_dvd h]; simp

theorem e_neg_half : ee (-((2 : ℕ) : ℝ) / 4) = -1 := by
  rw [RHDirect.Vinogradov.e, show (2 * Real.pi * (-((2 : ℕ) : ℝ) / 4) : ℝ) = -Real.pi by push_cast; ring]
  push_cast
  rw [show (-(Real.pi : ℂ)) * Complex.I = -(Real.pi * Complex.I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]
  norm_num

theorem mu_two_mul {m : ℕ} (hm : Odd m) : μ (2 * m) = -μ m := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
    (Nat.coprime_two_left.mpr hm), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

theorem totient_two_mul {m : ℕ} (hm : Odd m) : (2 * m).totient = m.totient := by
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hm)]; simp

theorem kappa_expand (a q : ℕ) : kappa a q = (1 / 4 : ℂ) *
    (((μ (qj a q 0) : ℂ) / ((qj a q 0).totient : ℂ)) +
      ee (-((1 : ℕ) : ℝ) / 4) * ((μ (qj a q 1) : ℂ) / ((qj a q 1).totient : ℂ)) +
      ee (-((2 : ℕ) : ℝ) / 4) * ((μ (qj a q 2) : ℂ) / ((qj a q 2).totient : ℂ)) +
      ee (-((3 : ℕ) : ℝ) / 4) * ((μ (qj a q 3) : ℂ) / ((qj a q 3).totient : ℂ))) := by
  rw [kappa]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.cast_zero, zero_div, neg_zero,
    e_zero, one_mul, neg_div]

/-- `κ(a, q) = μ(q)/(2φ(q))` for odd `q` and `(a, q) = 1`. -/
theorem kappa_odd {a q : ℕ} (hq : Odd q) (cop : Nat.Coprime a q) :
    kappa a q = (μ q : ℂ) / (2 * (q.totient : ℂ)) := by
  have q0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [kappa_expand, qj_zero q0 cop]
  have o1 : Odd (4 * a + 1 * q) := by
    rw [one_mul]; exact Even.add_odd ⟨2 * a, by ring⟩ hq
  have o3 : Odd (4 * a + 3 * q) := by
    apply Even.add_odd
    · exact ⟨2 * a, by ring⟩
    · exact Nat.odd_mul.mpr ⟨by decide, hq⟩
  rw [mu_div_phi_zero (four_dvd_qj_of_odd o1), mu_div_phi_zero (four_dvd_qj_of_odd o3)]
  have q2 : qj a q 2 = 2 * q := by
    have c : Nat.Coprime (2 * a + q) (2 * q) := by
      apply Nat.Coprime.mul_right
      · apply Nat.coprime_two_right.mpr
        exact Even.add_odd ⟨a, by ring⟩ hq
      · rw [Nat.coprime_add_self_left]
        exact Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr hq, cop⟩
    unfold qj gj
    rw [show 4 * a + 2 * q = 2 * (2 * a + q) by ring, show 4 * q = 2 * (2 * q) by ring,
      Nat.gcd_mul_left, c.gcd_eq_one, mul_one]
    omega
  rw [q2, mu_two_mul hq, totient_two_mul hq, e_neg_half]
  have : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  push_cast
  field_simp
  ring

/-- `κ(a, 2m) = -μ(m)/(2φ(m))` for odd `m` and `(a, 2m) = 1`. -/
theorem kappa_two_odd {a m : ℕ} (hm : Odd m) (cop : Nat.Coprime a (2 * m)) :
    kappa a (2 * m) = -(μ m : ℂ) / (2 * (m.totient : ℂ)) := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  have aodd : Odd a := by
    have := Nat.Coprime.coprime_mul_right_right cop
    exact Nat.coprime_two_right.mp this
  have copm : Nat.Coprime a m := Nat.Coprime.coprime_mul_left_right cop
  rw [kappa_expand, qj_zero (by omega) cop]
  have ev : Even (2 * m) := even_two_mul m
  have n1 : ¬ 4 ∣ (4 * a + 1 * (2 * m)) := by
    obtain ⟨t, ht⟩ := hm; omega
  have n3 : ¬ 4 ∣ (4 * a + 3 * (2 * m)) := by
    obtain ⟨t, ht⟩ := hm; omega
  rw [mu_div_phi_zero (four_dvd_qj_of_even ev n1), mu_div_phi_zero (four_dvd_qj_of_even ev n3)]
  have q2 : qj a (2 * m) 2 = m := by
    obtain ⟨c, hc⟩ : Even (a + m) := Odd.add_odd aodd hm
    have cc : Nat.Coprime c m := by
      have : Nat.Coprime (a + m) m := by rw [Nat.coprime_add_self_left]; exact copm
      rw [show a + m = 2 * c by omega] at this
      exact Nat.Coprime.coprime_mul_left this
    unfold qj gj
    rw [show 4 * a + 2 * (2 * m) = 8 * c by omega, show 4 * (2 * m) = 8 * m by ring,
      Nat.gcd_mul_left, cc.gcd_eq_one, mul_one]
    omega
  rw [q2, mu_two_mul hm, totient_two_mul hm, e_neg_half]
  have : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
  push_cast
  field_simp
  ring

theorem kappa2_odd {a q : ℕ} (hq : Odd q) (cop : Nat.Coprime a q) :
    kappa2 a q = (μ q : ℂ) / (2 * (q.totient : ℂ)) := by
  have g : Nat.gcd (2 * a) q = 1 := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr hq, cop⟩
  unfold kappa2 a2 q2
  rw [g, Nat.div_one, Nat.div_one]
  exact kappa_odd hq (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_two_left.mpr hq, cop⟩)

theorem kappa2_two_odd {a m : ℕ} (hm : Odd m) (cop : Nat.Coprime a (2 * m)) :
    kappa2 a (2 * m) = (μ m : ℂ) / (2 * (m.totient : ℂ)) := by
  have copm : Nat.Coprime a m := Nat.Coprime.coprime_mul_left_right cop
  have g : Nat.gcd (2 * a) (2 * m) = 2 := by rw [Nat.gcd_mul_left, copm.gcd_eq_one]
  unfold kappa2 a2 q2
  rw [g, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)]
  exact kappa_odd hm copm

theorem A_four {q : ℕ} (h : 4 ∣ q) : A q = 0 := by
  unfold A
  refine sum_eq_zero fun a _ => ?_
  rw [mu_div_phi_zero h]; ring

theorem ramanujan_two_odd {q : ℕ} (hq : Odd q) : ramanujanSum q 2 = (μ q : ℂ) := by
  have q0 : q ≠ 0 := by rintro rfl; simp at hq
  rw [ramanujanSum_eq_sum_moebius q 2 q0]
  have : Nat.gcd q 2 = 1 := Nat.Coprime.symm (Nat.coprime_two_left.mpr hq)
  rw [this, Nat.divisors_one, sum_singleton, Nat.div_one]; simp

theorem ramanujan_two_two_odd {m : ℕ} (hm : Odd m) : ramanujanSum (2 * m) 2 = (μ m : ℂ) := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [ramanujanSum_eq_sum_moebius (2 * m) 2 (by omega)]
  have : Nat.gcd (2 * m) 2 = 2 := by
    rw [Nat.gcd_comm]; exact Nat.gcd_eq_left (dvd_mul_right 2 m)
  rw [this, Nat.Prime.divisors Nat.prime_two, sum_insert (by decide), sum_singleton,
    Nat.div_one, Nat.mul_div_cancel_left _ (by norm_num), mu_two_mul hm]
  push_cast; ring

theorem sum_e_two (q : ℕ) :
    ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ee (2 * ((a : ℝ) / q)) =
      ramanujanSum q 2 := by
  unfold ramanujanSum
  refine sum_congr rfl fun a _ => ?_
  congr 1; push_cast; ring

theorem mu_pow_four (n : ℕ) : ((μ n : ℂ)) ^ 4 = ((μ n : ℂ)) ^ 2 := by
  by_cases h : μ n = 0
  · rw [h]; simp
  · rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp h with h1 | h1 <;> rw [h1] <;> norm_num

theorem A_odd {q : ℕ} (hq : Odd q) :
    A q = ((μ q : ℂ)) ^ 2 / (4 * (q.totient : ℂ) ^ 3) := by
  have q0 : q ≠ 0 := by rintro rfl; simp at hq
  unfold A
  have hc : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      kappa a q * kappa2 a q * ((μ q : ℂ) / (q.totient : ℂ)) * ee (2 * ((a : ℝ) / q)) =
        ((μ q : ℂ) ^ 3 / (4 * (q.totient : ℂ) ^ 3)) * ee (2 * ((a : ℝ) / q)) := by
    intro a ha
    have cop := (mem_filter.mp ha).2
    rw [kappa_odd hq cop, kappa2_odd hq cop]
    have : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    field_simp; ring
  rw [sum_congr rfl hc, ← mul_sum, sum_e_two, ramanujan_two_odd hq]
  have : (μ q : ℂ) ^ 3 / (4 * (q.totient : ℂ) ^ 3) * (μ q : ℂ) =
      (μ q : ℂ) ^ 4 / (4 * (q.totient : ℂ) ^ 3) := by ring
  rw [this, mu_pow_four]

theorem A_two_odd {m : ℕ} (hm : Odd m) :
    A (2 * m) = ((μ m : ℂ)) ^ 2 / (4 * (m.totient : ℂ) ^ 3) := by
  have m0 : m ≠ 0 := by rintro rfl; simp at hm
  unfold A
  have hc : ∀ a ∈ (range (2 * m)).filter (fun a => Nat.Coprime a (2 * m)),
      kappa a (2 * m) * kappa2 a (2 * m) * ((μ (2 * m) : ℂ) / ((2 * m).totient : ℂ)) *
        ee (2 * ((a : ℝ) / ((2 * m : ℕ) : ℝ))) =
        ((μ m : ℂ) ^ 3 / (4 * (m.totient : ℂ) ^ 3)) * ee (2 * ((a : ℝ) / ((2 * m : ℕ) : ℝ))) := by
    intro a ha
    have cop := (mem_filter.mp ha).2
    rw [kappa_two_odd hm cop, kappa2_two_odd hm cop, mu_two_mul hm, totient_two_mul hm]
    have : (m.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne'
    push_cast
    field_simp; ring
  rw [sum_congr rfl hc, ← mul_sum, sum_e_two, ramanujan_two_two_odd hm]
  have : (μ m : ℂ) ^ 3 / (4 * (m.totient : ℂ) ^ 3) * (μ m : ℂ) =
      (μ m : ℂ) ^ 4 / (4 * (m.totient : ℂ) ^ 3) := by ring
  rw [this, mu_pow_four]

/-- Every term is real, nonnegative, at most `1/φ(q)²`; the first two are `1/4`. -/
theorem A_real (q : ℕ) (hq : 1 ≤ q) : ∃ r : ℝ, A q = r ∧ 0 ≤ r ∧ r ≤ 1 / (q.totient : ℝ) ^ 2 := by
  have tq : ∀ n : ℕ, 1 ≤ n → (1:ℝ) ≤ n.totient := fun n hn => by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have bound : ∀ n : ℕ, 1 ≤ n → ((μ n : ℝ)) ^ 2 / (4 * (n.totient : ℝ) ^ 3) ≤
      1 / (n.totient : ℝ) ^ 2 := by
    intro n hn
    have t1 := tq n hn
    have m1 : ((μ n : ℝ)) ^ 2 ≤ 1 := by
      have := ArithmeticFunction.abs_moebius_le_one (n := n)
      have : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast this
      nlinarith [abs_nonneg (μ n : ℝ), sq_abs (μ n : ℝ)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) t1 3, sq_nonneg ((n.totient : ℝ))]
  by_cases h4 : 4 ∣ q
  · exact ⟨0, by rw [A_four h4]; simp, le_rfl, by positivity⟩
  rcases Nat.even_or_odd q with ⟨t, ht⟩ | hodd
  · have tm : Odd t := by
      rcases Nat.even_or_odd t with ⟨s, hs⟩ | h
      · exfalso; apply h4; exact ⟨s, by omega⟩
      · exact h
    have qt : q = 2 * t := by omega
    refine ⟨((μ t : ℝ)) ^ 2 / (4 * (t.totient : ℝ) ^ 3), ?_, by positivity, ?_⟩
    · rw [qt, A_two_odd tm]; push_cast; rfl
    · rw [qt, totient_two_mul tm]; exact bound t (by obtain ⟨s, hs⟩ := tm; omega)
  · refine ⟨((μ q : ℝ)) ^ 2 / (4 * (q.totient : ℝ) ^ 3), ?_, by positivity, bound q hq⟩
    rw [A_odd hodd]; push_cast; rfl

theorem A_one : A 1 = 1 / 4 := by
  rw [A_odd odd_one]; simp

theorem A_two : A 2 = 1 / 4 := by
  calc A 2 = A (2 * 1) := rfl
    _ = 1 / 4 := by rw [A_two_odd odd_one]; simp

end

end Young.Linear
