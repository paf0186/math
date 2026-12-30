import Completions.KlineSource

namespace Completions

open Filter Matrix PartialHad
open ButsonTowers.ShortIntervalBound

variable {w t s u K : ℕ}

/-- The bounds on h, the widths, both eigenvalues and the surplus, from
Kline 2612.07897v1, Sections 4 and 5, and the completion paper,
Section 3. Here d is the sum of the widths. -/
theorem width_estimates {w t h s u N Δ : ℝ}
    (ht : 4 ≤ t) (hN : 0 ≤ N) (hw : w = t * h + (s + u))
    (hcenter : w = (t + 2) * N) (hΔ : Δ * t ^ 2 = w)
    (hs : N ≤ s) (hu : N ≤ u) (hs' : s ≤ N + Δ / 4) (hu' : u ≤ N + Δ / 4) :
    61 * N ≤ 64 * h ∧ h ≤ N ∧ 32 * s ≤ 35 * N ∧ 32 * u ≤ 35 * N ∧
      13 * N ≤ 8 * (w - t * s) ∧ 13 * N ≤ 8 * (w - t * u) ∧
      s + u - 2 * h ≤ Δ ∧ s + u - 2 * h ≤ h := by
  have ht0 : 0 < t := by linarith
  have hΔN : 8 * Δ ≤ 3 * N := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht0)
    have ht' : 8 * (t + 2) ≤ 3 * t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 3 * t + 4 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right ht' hN, hΔ, hcenter]
  have hh : t * (N - h) = s + u - 2 * N := by nlinarith only [hw, hcenter]
  have hh' : h ≤ N := by
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hh, hs, hu]
  have hlo : 61 * N ≤ 64 * h := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh'), hh, hs', hu', hΔN]
  have htd : 2 * t * Δ ≤ 3 * N := by
    apply le_of_mul_le_mul_right _ ht0
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 * (t + 2) ≤ 3 * t by linarith) hN,
      hΔ, hcenter]
  have hrs : s + u - 2 * h ≤ Δ := by
    nlinarith only [hh, hs, hs', hu', mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh')]
  refine ⟨hlo, hh', by linarith, by linarith, ?_, ?_, hrs, by linarith⟩
  · nlinarith only [hcenter, htd, mul_le_mul_of_nonneg_left hs' ht0.le]
  · nlinarith only [hcenter, htd, mul_le_mul_of_nonneg_left hu' ht0.le]

private theorem window_mul {w t : ℕ} (ht : 0 < t) :
    widthWindow w t * (t : ℝ) ^ 2 = w := by
  exact div_mul_cancel₀ _ (by positivity)

private theorem center_mul (w t : ℕ) :
    (w : ℝ) = ((t : ℝ) + 2) * centerWidth w t := by
  rw [mul_comm]
  exact (div_mul_cancel₀ _ (by positivity)).symm

/-- The small positive displacement to the chosen residue class. -/
private theorem residue_offset (a b q : ℕ) (hq : 0 < q) :
    ∃ e < q, (a + e) % q = b % q := by
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  by_cases hab : a % q ≤ b % q
  · refine ⟨b % q - a % q, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show a % q + (b % q - a % q) = b % q by omega, Nat.mod_mod]
  · refine ⟨q + b % q - a % q, by omega, ?_⟩
    rw [← Nat.mod_add_mod, show a % q + (q + b % q - a % q) = b % q + q by omega]
    simp

/-- A whole residue class across the width window supplies a width in
its upper half once the step is at most Delta/8. -/
theorem width_in_upper_half {N Δ : ℝ} {r q : ℕ} (hq : 0 < q)
    (ha : 0 ≤ N + Δ / 8) (hstep : (q : ℝ) ≤ Δ / 8) :
    ∃ s : ℕ, N + Δ / 8 ≤ (s : ℝ) ∧ (s : ℝ) ≤ N + Δ / 4 ∧ s % q = r % q := by
  let a := ⌈N + Δ / 8⌉₊
  obtain ⟨e, he, hr⟩ := residue_offset a r q hq
  have he' : (e : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show e + 1 ≤ q by omega)
  have hal : N + Δ / 8 ≤ (a : ℝ) := Nat.le_ceil _
  have hau : (a : ℝ) < N + Δ / 8 + 1 := Nat.ceil_lt_add_one ha
  refine ⟨a + e, ?_, ?_, hr⟩ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) e]

/-- The sign property of the appended matrices follows from that of A. -/
private theorem appended_sign {h : ℕ} (B : Blocks h t s u) (ht : 0 < t) :
    IsSignMat B.P ∧ IsSignMat B.Q := by
  let j : Fin t := ⟨0, ht⟩
  constructor
  · intro a b
    have hp : B.P a b * B.v j = 1 ∨ B.P a b * B.v j = -1 :=
      B.sign (a, j) (Sum.inr (Sum.inl b))
    rcases B.hv j with hj | hj <;> rw [hj] at hp <;> omega
  · intro a b
    have hp : B.Q a b * B.v' j = 1 ∨ B.Q a b * B.v' j = -1 :=
      B.sign (a, j) (Sum.inr (Sum.inr b))
    rcases B.hv' j with hj | hj <;> rw [hj] at hp <;> omega

private theorem eigenvalue_odd {m P s : ℕ} {μ : ℤ}
    (hm : Odd m) (hs : 4 ∣ s)
    (hl : 4 * μ + ((4 * P : ℕ) : ℤ) * s = ((4 * m : ℕ) : ℤ)) : Odd μ := by
  obtain ⟨b, rfl⟩ := hs
  obtain ⟨a, ha⟩ := hm
  refine ⟨(a : ℤ) - 2 * P * b, ?_⟩
  push_cast at hl
  have ha' : (m : ℤ) = 2 * a + 1 := by exact_mod_cast ha
  linarith only [hl, ha']

/-- Kline 2612.07897v1, Section 5, for each supplied small-branch array.
The final maximality step uses the criterion in Kline's Lean release. -/
theorem KlineArray.isMaximal {m P : ℕ} {A : KlineArray (4 * m) (4 * P) s u K}
    (hm : Odd m) (ht : 0 < 4 * P) (hs : 4 ∣ s) (hu : 4 ∣ u) (hh : 0 < A.h) (hgap : Gap A.B) :
    IsMaximal A.B.A := by
  obtain ⟨hP, hQ⟩ := appended_sign A.B ht
  have hh' : 0 < (A.h : ℤ) := by exact_mod_cast hh
  refine criterion_isMaximal A.B.S A.B.v A.B.v' A.B.P A.B.Q A.B.T A.B.U A.B.mu A.B.nu
    ht A.B.hv A.B.hv' A.B.ho hP hQ A.B.pp A.B.qq hs hu A.nonsingular A.comm₀ A.comm₁
    A.B.act A.B.act' A.B.tt (eigenvalue_odd hm hs A.lambda₀)
    A.B.uu (eigenvalue_odd hm hu A.lambda₁) ?_ ?_
  · nlinarith only [hgap.1, sq_pos_of_pos hh', sq_nonneg (s : ℤ)]
  · nlinarith only [hgap.2, sq_pos_of_pos hh', sq_nonneg (u : ℤ)]

private theorem prime_square_scale {n P : ℕ} {ε : ℝ} (hn : 1 < n)
    (h₁ : firstPrimeScale n (ε / 2) ≤ (P : ℝ))
    (h₂ : (P : ℝ) ≤ 2 * firstPrimeScale n (ε / 2)) :
    16 * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ ((4 * P : ℕ) : ℝ) ^ 2 * Real.log n ^ ε ∧
      ((4 * P : ℕ) : ℝ) ^ 2 * Real.log n ^ ε ≤ 64 * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hY : 0 ≤ firstPrimeScale n (ε / 2) := by unfold firstPrimeScale; positivity
  have he : firstPrimeScale n (ε / 2) ^ 2 * Real.log n ^ ε = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      norm_num
    have hlog2 : (Real.log n ^ (-(ε / 2))) ^ 2 * Real.log n ^ ε = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_add hl]
      rw [show -(ε / 2) * ((2 : ℕ) : ℝ) + ε = 0 by ring, Real.rpow_zero]
    rw [firstPrimeScale, mul_pow, mul_assoc, hn2, hlog2, mul_one]
  have hlo := mul_le_mul_of_nonneg_right (square_mono hY h₁) (Real.rpow_nonneg hl.le ε)
  have hhi := mul_le_mul_of_nonneg_right (square_mono (Nat.cast_nonneg P : 0 ≤ (P : ℝ)) h₂)
    (Real.rpow_nonneg hl.le ε)
  push_cast
  rw [he] at hlo
  rw [mul_pow, mul_assoc, he] at hhi
  constructor <;> nlinarith only [hlo, hhi]

private theorem eventually_width_cube (C : ℕ) (hC : 3 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 8 * commonWidth C n ^ 3 ≤ n := by
  have hpow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gap_pow_le_iterated_log C 4 0)
  filter_upwards [hpow] with n hn
  have hW : 8 ≤ commonWidth C n := by
    have hE : 3 ≤ commonExponent C n := by
      unfold commonExponent
      have hpow : 1 ≤ (3 : ℕ) ^ logStar (n : ℝ) := by
        exact Nat.one_le_pow _ _ (by decide)
      nlinarith
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hE
  have hnreal : (commonWidth C n : ℝ) ^ 4 ≤ (n : ℝ) := by
    simpa [commonWidth, commonExponent] using hn
  have hn' : commonWidth C n ^ 4 ≤ n := by exact_mod_cast hnreal
  calc
    8 * commonWidth C n ^ 3 ≤ commonWidth C n * commonWidth C n ^ 3 :=
      Nat.mul_le_mul_right _ hW
    _ = commonWidth C n ^ 4 := by ring
    _ ≤ n := hn'

private theorem eventually_width_le_loglog (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, (commonWidth C n : ℝ) ≤ Real.log (Real.log n) := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have hpow := hcast.eventually (eventually_gap_pow_le_iterated_log C 2 2)
  have hll := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)).eventually
    (eventually_ge_atTop (max (2 / Real.log 2) |Real.log (Real.log 2)|))
  filter_upwards [hpow, hll, eventually_gt_atTop (1 : ℕ)] with n hp hll hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change max (2 / Real.log 2) |Real.log (Real.log 2)| ≤ Real.log (Real.log n) at hll
  have hl₁ := (le_max_left ..).trans hll
  have hl₂ := (le_max_right ..).trans hll
  have hll₀ : 0 ≤ Real.log (Real.log n) := (abs_nonneg _).trans hl₂
  have hb : ((Real.logb 2)^[2] (n : ℝ)) ≤ Real.log (Real.log n) ^ 2 := by
    rw [show ((Real.logb 2)^[2] (n : ℝ)) = Real.logb 2 (Real.logb 2 n) by rfl,
      Real.logb, Real.logb, Real.log_div hlog.ne' hlog2.ne', div_le_iff₀ hlog2]
    have hl₃ := (div_le_iff₀ hlog2).1 hl₁
    nlinarith only [mul_le_mul_of_nonneg_right hl₃ hll₀, (neg_le_abs _).trans hl₂]
  apply le_of_sq_le_sq _ hll₀
  simpa [commonWidth, commonExponent] using hp.trans hb

private theorem common_width_dvd_listPower {C n : ℕ}
    (hle : (commonWidth C n : ℝ) ≤ Real.log (Real.log n)) :
    commonWidth C n ∣ listPower (commonWidth C n) n := by
  apply pow_dvd_pow
  apply (Nat.lt_two_pow_self (n := commonExponent C n)).le.trans
  have hW : 0 ≤ (commonWidth C n : ℝ) := by positivity
  have hm := mul_le_mul_of_nonneg_left hle hW
  have hs : (commonWidth C n : ℝ) ≤
      Real.sqrt ((commonWidth C n : ℝ) * Real.log (Real.log n)) := by
    rw [Real.le_sqrt hW (mul_nonneg hW (hW.trans hle))]
    simpa [sq] using hm
  exact_mod_cast hs.trans (Nat.le_ceil _)

private theorem common_width_four_dvd {C n : ℕ} (hC : 3 ≤ C) :
    4 ∣ commonWidth C n := by
  change 2 ^ 2 ∣ 2 ^ commonExponent C n
  apply pow_dvd_pow
  have h : 0 < (3 : ℕ) ^ logStar (n : ℝ) := by positivity
  unfold commonExponent
  nlinarith

private theorem exists_padding {n D w W d : ℕ} (hn : n = D * w)
    (hW : 0 < W) (hD : D < 8 * W) (hbound : 8 * W ^ 3 ≤ n)
    (hd : 0 < d) (hdw : 2 * d ≤ w) (hwn : w ≤ n) :
    ∃ e < W, W ∣ d + e ∧ e ^ 2 ≤ w ∧ d + e ≤ n := by
  obtain ⟨e, he, hmod⟩ := residue_offset d 0 W hW
  have hWw : W ^ 2 ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * W by positivity)
    calc
      8 * W * W ^ 2 = 8 * W ^ 3 := by ring
      _ ≤ n := hbound
      _ ≤ 8 * W * w := by rw [hn]; exact Nat.mul_le_mul_right _ hD.le
  have hWn : 2 * W ≤ n := by
    have hpos : 1 ≤ W ^ 2 := Nat.one_le_pow _ _ hW
    have hW3 : W ≤ W ^ 3 := by
      simpa [pow_succ] using Nat.mul_le_mul_right W hpos
    omega
  have he2 := Nat.pow_le_pow_left he.le 2
  exact ⟨e, he, Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hmod), he2.trans hWw, by omega⟩

/-- The arithmetic reduction applies to each supplied array and preserves
its rows in Parameters. The Hadamard orders for the two auxiliary squares
come from Kolpakov 2612.00445v3, Lemma 5 and equation (2). -/
theorem parameters_of_kline_array {n v m P s u C : ℕ} {ε : ℝ}
    (hm : Odd m) (hn : n = 2 ^ v * (4 * m)) (hn' : 1 < n)
    (hC : 3 ≤ C)
    (hpacket : ∀ a : ℕ, 0 < a → a ≤ n → PacketAt (commonExponent C n) a)
    (hsmall : 2 ^ v < 8 * commonWidth C n) (hbound : 8 * commonWidth C n ^ 3 ≤ n)
    (hlist : commonWidth C n ∣ listPower (commonWidth C n) n)
    (hP : P.Prime) (hP₁ : firstPrimeScale n (ε / 2) ≤ (P : ℝ))
    (hP₂ : (P : ℝ) ≤ 2 * firstPrimeScale n (ε / 2))
    (hs₄ : 4 ∣ s) (hgu : listPower (commonWidth C n) n ∣ u)
    (hs₀ : centerWidth (4 * m) (4 * P) ≤ (s : ℝ))
    (hu₀ : centerWidth (4 * m) (4 * P) ≤ (u : ℝ))
    (hs₁ : (s : ℝ) ≤ centerWidth (4 * m) (4 * P) + widthWindow (4 * m) (4 * P) / 4)
    (hu₁ : (u : ℝ) ≤ centerWidth (4 * m) (4 * P) + widthWindow (4 * m) (4 * P) / 4)
    (A : KlineArray (4 * m) (4 * P) s u (listPower (commonWidth C n) n ^ 2)) :
    ∃ p : Parameters n ε,
      p.h = A.h ∧ p.t = 4 * P ∧ p.s = s ∧ p.u = u ∧ p.w = 4 * m ∧
      p.D = 2 ^ v ∧ HEq p.B A.B := by
  let t := 4 * P
  let w := 4 * m
  let D := 2 ^ v
  let W := commonWidth C n
  let g := listPower W n
  let N := centerWidth w t
  let Δ := widthWindow w t
  have ht : 4 ≤ t := by dsimp [t]; have := hP.two_le; omega
  have ht₀ : 0 < t := by omega
  have hw₀ : 0 < w := by obtain ⟨k, hk⟩ := hm; dsimp [w]; omega
  have hN : 0 < N := by unfold N centerWidth; positivity
  have hW₀ : 0 < W := Nat.two_pow_pos _
  have h₄ : 4 ∣ W := common_width_four_dvd hC
  have hu₄ : 4 ∣ u := h₄.trans (hlist.trans hgu)
  have hw : (w : ℝ) = (t : ℝ) * A.h + ((s : ℝ) + u) := by exact_mod_cast A.width
  obtain ⟨hhl, hhu, hsu, huu, hml, hnu, hrΔ, hrh⟩ := width_estimates
    (by exact_mod_cast ht) hN.le hw (center_mul w t) (window_mul ht₀) hs₀ hu₀ hs₁ hu₁
  have hh₀ : 0 < A.h := by
    have hp : 0 < (A.h : ℝ) := by linarith
    exact_mod_cast hp
  have hhs : A.h ≤ s := by exact_mod_cast hhu.trans hs₀
  have hhu' : A.h ≤ u := by exact_mod_cast hhu.trans hu₀
  let r := s + u - 2 * A.h
  have hr : s + u = 2 * A.h + r := by dsimp [r]; omega
  have hr' : (s : ℝ) + u = 2 * A.h + r := by exact_mod_cast hr
  have hrh' : r ≤ A.h := by exact_mod_cast (show (r : ℝ) ≤ A.h by linarith only [hr', hrh])
  have hrt : r * t ^ 2 ≤ w := by
    have h := window_mul (w := w) ht₀
    have hrle : (r : ℝ) ≤ Δ := by linarith only [hr', hrΔ]
    exact_mod_cast (mul_le_mul_of_nonneg_right hrle (sq_nonneg (t : ℝ))).trans_eq h
  have hlam : 4 * (A.B.mu : ℝ) + (t : ℝ) * s = w := by exact_mod_cast A.lambda₀
  have hlam' : 4 * (A.B.nu : ℝ) + (t : ℝ) * u = w := by exact_mod_cast A.lambda₁
  have hml' : 13 * N ≤ 32 * (A.B.mu : ℝ) := by linarith only [hlam, hml]
  have hnu' : 13 * N ≤ 32 * (A.B.nu : ℝ) := by linarith only [hlam', hnu]
  have hgap : Gap A.B := by
    exact ⟨by exact_mod_cast window_gap hN.le (Nat.cast_nonneg s) hhl hhu hsu hml',
      by exact_mod_cast window_gap hN.le (Nat.cast_nonneg u) hhl hhu huu hnu'⟩
  have hhalf : 2 * (s + u) ≤ w := by
    have hsign₀ : 0 < (A.B.mu : ℝ) := by exact_mod_cast A.B.pm
    have hsign₁ : 0 < (A.B.nu : ℝ) := by exact_mod_cast A.B.pn
    have h := mul_le_mul_of_nonneg_right (show 4 ≤ (t : ℝ) by exact_mod_cast ht)
      (show 0 ≤ (s : ℝ) + u by positivity)
    have hb : 2 * ((s : ℝ) + u) ≤ w := by nlinarith only [h, hlam, hlam', hsign₀, hsign₁]
    exact_mod_cast hb
  have hwn : w ≤ n := by
    rw [hn]
    simpa [w] using Nat.mul_le_mul_right w (Nat.one_le_two_pow (n := v))
  obtain ⟨e, _, heW, hew, hen⟩ :=
    exists_padding (D := D) hn hW₀ hsmall hbound (by omega : 0 < s + u) hhalf hwn
  have hhW : W ∣ A.h := by
    obtain ⟨q, hq⟩ := A.count
    rw [hq]
    exact dvd_mul_of_dvd_right (hlist.trans (dvd_pow_self g (by decide))) _
  have hmode : Young.H A.h := hadamard_of_common_width hpacket hh₀
    (hhs.trans (by omega)) hhW
  have htail : Young.H (s + u + e) :=
    hadamard_of_common_width hpacket (by omega) hen heW
  obtain ⟨hpl, hpu⟩ := prime_square_scale hn' hP₁ hP₂
  refine ⟨{
    h := A.h, t := t, s := s, u := u, w := w, D := D, r := r, e := e, B := A.B
    width := hn
    sizes := ⟨A.width, hr, hrh', hrt, hew, hhs, hhu', A.lambda₀, A.lambda₁⟩
    large := by omega
    maximal := A.isMaximal hm ht₀ hs₄ hu₄ hh₀ hgap
    factor := walsh_order v
    modes := hmode
    tails := htail
    N := N
    np := hN.le
    hl := hhl
    hu := hhu
    sl := hsu
    ul := huu
    ml := hml'
    nl := hnu'
    pl := hpl
    pu := hpu }, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩

/-- The source of the unchanged hypothesis Kline. The only external input
is the small-branch construction. -/
theorem kline_from_source (hk : KlineSmallBranch) : Kline := by
  intro ε hε
  obtain ⟨C, hC, packets⟩ := common_packets
  filter_upwards [hk C packets (ε / 2) (by positivity),
    eventually_width_cube C hC, eventually_width_le_loglog C, eventually_gt_atTop (1 : ℕ)]
    with n harray hcube hlog hn
  rintro ⟨a, ha⟩
  have hap : a ≠ 0 := by rintro rfl; simp at ha; omega
  obtain ⟨v, m, hm, hm'⟩ := Nat.exists_eq_two_pow_mul_odd hap
  have hmn : n = 2 ^ v * (4 * m) := by rw [ha, hm']; ring
  have hm₀ : 0 < m := by obtain ⟨k, hk⟩ := hm; omega
  by_cases hD : 8 * commonWidth C n ≤ 2 ^ v
  · exact Or.inl (large_power_of_two_order (packets n) hm₀ hmn hD)
  right
  have hsmall := Nat.lt_of_not_ge hD
  obtain ⟨F⟩ := harray v m hm hmn hsmall
  have hstep : 0 < 4 * (4 * F.P) * listPower (commonWidth C n) n ^ 2 := by
    have := F.primeP.pos
    unfold listPower
    positivity
  have hN : 0 ≤ centerWidth (4 * m) (4 * F.P) := by unfold centerWidth; positivity
  have hΔ : 0 ≤ widthWindow (4 * m) (4 * F.P) := by unfold widthWindow; positivity
  obtain ⟨s₁, hsl, hsu, hr⟩ := width_in_upper_half hstep
    (by positivity : 0 ≤ centerWidth (4 * m) (4 * F.P) + widthWindow (4 * m) (4 * F.P) / 8)
    F.spacing
  have hsl' : centerWidth (4 * m) (4 * F.P) ≤ (s₁ : ℝ) := by linarith
  obtain ⟨hdiv, ⟨A⟩⟩ := F.arrays s₁ hsl' hsu hr
  have hY : 0 ≤ firstPrimeScale n (ε / 2) := by unfold firstPrimeScale; positivity
  have h₁ : firstPrimeScale n (ε / 2) ≤ (F.P : ℝ) := by
    rcases F.firstRange with h | h <;> linarith [h.1]
  have h₂ : (F.P : ℝ) ≤ 2 * firstPrimeScale n (ε / 2) := by
    rcases F.firstRange with h | h <;> linarith [h.2]
  have hs₄ : 4 ∣ F.p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := F.residuep
    omega
  have hs₀ : centerWidth (4 * m) (4 * F.P) ≤ ((F.p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [F.secondRange.1]
  have hs₁ : ((F.p + 1 : ℕ) : ℝ) ≤
      centerWidth (4 * m) (4 * F.P) + widthWindow (4 * m) (4 * F.P) / 4 := by
    simpa only [Nat.cast_add, Nat.cast_one] using F.firstWidth
  obtain ⟨p, _⟩ := parameters_of_kline_array hm hmn hn hC (packets n) hsmall hcube
    (common_width_dvd_listPower hlog) F.primeP h₁ h₂ hs₄ hdiv hs₀ hsl' hs₁ hsu A
  exact ⟨p⟩

/-- Kline 2612.07897v1, Section 5, invoking the imported
Bulutoglu and Kaziska tensor lemma on the supplied maximal array. -/
theorem maximal_tensor {n : ℕ} {ε : ℝ} (p : Parameters n ε) (hD : 0 < p.D)
    (H : Matrix (Fin p.D) (Fin p.D) ℤ) (hs : IsSignMat H) (ho : orth H) :
    IsMaximal (H.kronecker p.B.A) := by
  have : Nonempty (Fin p.D) := ⟨⟨0, hD⟩⟩
  have hgram : H * H.transpose = (p.D : ℤ) • (1 : Matrix (Fin p.D) (Fin p.D) ℤ) := by
    ext i j
    have he : (H * H.transpose) i j = dotProduct (H i) (H j) := rfl
    rw [he]
    by_cases hij : i = j
    · subst j
      simp [dot_self_sign_fin (hs i)]
    · simp [ho i j hij, Matrix.one_apply_ne hij]
  apply tensor_isMaximal _ _ _ p.maximal
  intro hz
  have he := congrArg Matrix.det hgram
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at he
  exact (pow_ne_zero _ (by exact_mod_cast hD.ne') he.symm)

end Completions
