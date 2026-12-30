/- Source: claude-review-four, Young/FD/Final.lean. -/
import WithBV.FD.Ev

/-!
# `TransferHyp` from Teravainen's Theorem 1.1

`transferHyp_of_tera : TeravainenThm11 -> Young.FM.TransferHyp`: in every
pattern sum of the fourth moment, `lambda` may be replaced by `C_R`,
`R = (log X)^c0` with `c0 = 31 * 2^19`, at cost `O(Y^7/(log X)^13)`.
Teravainen is used at `k = 17`, `eps = 1/8`, `w = R`; Siegel's theorem
(claude-lean-analytic) with `eps = 1/(2 c0)` bounds the Siegel correction.
-/

open Finset Real Filter

namespace Young.FD
open Young.Review Young.FM Review.Lemma1

/-- The three intervals satisfy Teravainen's conditions and lie in `[3Y, 11Y)`. -/
theorem interval_facts {Y R : ℝ} (hY : 16 ≤ Y) (hJ : (11 * Y) ^ (3/4:ℝ) + 1 ≤ 0.01 * Y)
    (hR2 : 2 ≤ R) (hRY : R ≤ exp (log (3 * Y) ^ (1/10:ℝ))) (X' H : ℝ)
    (hXH : (X' = XL Y ∧ H = HL Y) ∨ (X' = XV Y ∧ H = HV Y) ∨ (X' = 3 * Y ∧ H = 2 * Y)) :
    3 * Y ≤ X' ∧ X' + H ≤ 10.4 * Y ∧ 1 ≤ H ∧
      2 ≤ X' ^ (5/8 + 1/8:ℝ) ∧ X' ^ (5/8 + 1/8:ℝ) ≤ H ∧ H ≤ X' ∧
      R ≤ exp (log X' ^ (1/10:ℝ)) := by
  have c7 := Int.ceil_lt_add_one (7 * Y)
  have c10 := Int.ceil_lt_add_one (10 * Y)
  have c7' := Int.le_ceil (7 * Y)
  have c10' := Int.le_ceil (10 * Y)
  have e34 : (5/8 + 1/8 : ℝ) = 3/4 := by norm_num
  have base : 3 * Y ≤ X' ∧ X' ≤ 11 * Y ∧ X' + H ≤ 10.4 * Y ∧ 0.01 * Y ≤ H ∧ H ≤ X' := by
    rcases hXH with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold HL XL; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · unfold HV XV; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := base
  have X0 : 0 < X' := by linarith
  have j0 : 0 ≤ (11 * Y) ^ (3/4:ℝ) := rpow_nonneg (by linarith) _
  refine ⟨b1, b3, by linarith, ?_, ?_, b5, ?_⟩
  · rw [e34]
    have : (16:ℝ) ^ (3/4:ℝ) = 8 := by
      rw [show (16:ℝ) = 2 ^ (4:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
    have := rpow_le_rpow (by norm_num) (show (16:ℝ) ≤ X' by linarith) (show (0:ℝ) ≤ 3/4 by norm_num)
    linarith
  · rw [e34]
    have := rpow_le_rpow X0.le b2 (show (0:ℝ) ≤ 3/4 by norm_num)
    linarith
  · refine hRY.trans (exp_le_exp.mpr ?_)
    exact rpow_le_rpow (log_nonneg (by linarith)) (log_le_log (by linarith) b1) (by norm_num)

/-- One slot of the telescoped difference, bounded by `K Y^7 / u^13`. -/
theorem slot_final {Y u R η c0 C : ℝ} (hY : 16 ≤ Y) (hJ : (11 * Y) ^ (3/4:ℝ) + 1 ≤ 0.01 * Y)
    (hu : 1 ≤ u) (hR2 : 2 ≤ R) (hRY : R ≤ exp (log (3 * Y) ^ (1/10:ℝ)))
    (z : ℝ) (S : Finset (Fin 4 × Bool)) (j : Fin 18)
    (hlam : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |lam m| ≤ u) (hz : ∀ m : ℕ, |Cz z m| ≤ u)
    (hCR : ∀ m : ℕ, |Cz R m| ≤ u)
    (hη : 0 ≤ η) (hgap : ∀ s : SiegelZero c0 R, s.β ≤ 1 - η) (hC : 0 ≤ C)
    (hTer : ∀ X' H : ℝ, 3 * Y ≤ X' → 2 ≤ X' ^ (5/8 + 1/8:ℝ) → X' ^ (5/8 + 1/8:ℝ) ≤ H → H ≤ X' →
      R ≤ exp (log X' ^ (1/10:ℝ)) → normI 17 X' H (diffT c0 R) ≤ 2 * C / u ^ 31)
    (hlog : log (12 * Y) ≤ u)
    (h2 : 60 ^ 6 * 8 * u ^ 31 ≤ √Y) (h3 : 60 ^ 6 * 12 * u ^ 31 * (3 * Y) ^ (-η) ≤ 1)
    (N P : ℕ) [Fact P.Prime] (hN : 11 * Y < N) (hN' : (N:ℝ) ≤ 12 * Y) (hP : 18 * N < P)
    (hP' : P ≤ 36 * N) :
    ‖Bsum (hyb (Wfd lam z Y S) (Wfd (Cz R) z Y S) j
        (fun n => Wfd lam z Y S j n - Wfd (Cz R) z Y S j n)) (2 * N)‖ ≤
      (2 * C * 432 ^ 7 + 2) * (Y ^ 7 / u ^ 13) := by
  have hY10 : (10:ℝ) ≤ Y := by linarith
  have u0 : 0 < u := by linarith
  have Y0 : 0 < Y := by linarith
  have hK : 0 ≤ (2 * C * 432 ^ 7 + 2) * (Y ^ 7 / u ^ 13) := by positivity
  rcases slot_diff hY10 z R S j with h0 | ⟨X', H, m, hXH, he⟩
  · rw [show (fun n => Wfd lam z Y S j n - Wfd (Cz R) z Y S j n) = fun _ => 0 from funext h0,
      bsum_zero, norm_zero]
    exact hK
  rw [show (fun n => Wfd lam z Y S j n - Wfd (Cz R) z Y S j n) = fun n =>
      iota X' H m n * ((lam n.toNat : ℂ) - Cz R n.toNat) from funext he]
  have hXH' : (X' = XL Y ∧ H = HL Y) ∨ (X' = XV Y ∧ H = HV Y) ∨ (X' = 3 * Y ∧ H = 2 * Y) := by
    rcases hXH with ⟨a, b, -⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr (Or.inl ⟨a, b⟩)
    · exact Or.inr (Or.inr ⟨a, b⟩)
  have hm : 1 ≤ m := by rcases hXH with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := interval_facts hY hJ hR2 hRY X' H hXH'
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hNn : 1 ≤ N := by exact_mod_cast hN1
  have hP2 : P ≠ 2 := by omega
  have hW := Wfd_props hY10 N hN lam z S u hlam hz
  have hW' := Wfd_props hY10 N hN (Cz R) z S u (fun m _ => hCR m) hz
  have hI : ∀ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H → 0 ≤ n ∧ n < N := by
    intro n ⟨a1, a2⟩
    constructor
    · have : (0:ℝ) ≤ n := by linarith
      exact_mod_cast this
    · have : (n:ℝ) < N := by linarith
      exact_mod_cast this
  have hne : ∃ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H := by
    refine ⟨⌊X'⌋ + 1, ?_, ?_⟩
    · push_cast; exact Int.lt_floor_add_one X'
    · push_cast; have := Int.floor_le X'; linarith
  have st := slot_total (N := N) (N1 := 2 * N) hP2 _ _ j hW.1 hW'.1 u u0 hW.2 hW'.2 (by omega) (by omega) (by omega)
    (by omega) c0 R η hη hgap (fun n => (le_abs_self _).trans (hCR n)) X' H m hm (by linarith)
    hI hne (2 * C / u ^ 31) (by positivity) (hTer X' H i1 i4 i5 i6 i7)
  refine st.trans ?_
  push_cast
  have hPr : (P:ℝ) ≤ 432 * Y := by
    have : (P:ℝ) ≤ 36 * N := by exact_mod_cast hP'
    linarith
  have hNr : (2 * (2 * (N:ℝ)) + 1) ≤ 60 * Y := by linarith
  have P0 : (0:ℝ) ≤ P := Nat.cast_nonneg P
  -- Teravainen term
  have t1 : (P:ℝ) ^ 7 * u ^ 17 * (2 * C / u ^ 31) ≤ 2 * C * 432 ^ 7 * (Y ^ 7 / u ^ 13) := by
    have e : (P:ℝ) ^ 7 * u ^ 17 * (2 * C / u ^ 31) = 2 * C * P ^ 7 / u ^ 14 := by
      field_simp
    rw [e]
    have a : (P:ℝ) ^ 7 ≤ 432 ^ 7 * Y ^ 7 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ P0 hPr 7
    have b : 1 / u ^ 14 ≤ 1 / u ^ 13 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by norm_num))
    calc 2 * C * (P:ℝ) ^ 7 / u ^ 14 = 2 * C * (P:ℝ) ^ 7 * (1 / u ^ 14) := by ring
      _ ≤ 2 * C * (432 ^ 7 * Y ^ 7) * (1 / u ^ 13) := by gcongr
      _ = 2 * C * 432 ^ 7 * (Y ^ 7 / u ^ 13) := by ring
  -- prime powers
  have t2 : u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (2 * √(N:ℝ) * log N) ≤ Y ^ 7 / u ^ 13 := by
    have sq : √(N:ℝ) ≤ 4 * √Y := by
      calc √(N:ℝ) ≤ √(16 * Y) := Real.sqrt_le_sqrt (by linarith)
        _ = 4 * √Y := by
          rw [Real.sqrt_mul (by norm_num), show (16:ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have lg : log N ≤ u := (log_le_log (by linarith) hN').trans hlog
    have lg0 : 0 ≤ log (N:ℝ) := log_nonneg hN1
    have sY : √Y * √Y = Y := Real.mul_self_sqrt Y0.le
    have s0 : 0 ≤ √Y := Real.sqrt_nonneg Y
    calc u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (2 * √(N:ℝ) * log N)
        ≤ u ^ 17 * (60 * Y) ^ 6 * (2 * (4 * √Y) * u) := by gcongr
      _ = (60 ^ 6 * 8 * u ^ 31) * (√Y * Y ^ 6) / u ^ 13 := by field_simp; ring
      _ ≤ √Y * (√Y * Y ^ 6) / u ^ 13 := by gcongr
      _ = Y ^ 7 / u ^ 13 := by rw [← mul_assoc, sY]; ring
  -- Siegel
  have t3 : u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (N * (u * X' ^ (-η))) ≤ Y ^ 7 / u ^ 13 := by
    have xp : X' ^ (-η) ≤ (3 * Y) ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) i1 (by linarith)
    have x0 : 0 ≤ X' ^ (-η) := rpow_nonneg (by linarith) _
    calc u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (N * (u * X' ^ (-η)))
        ≤ u ^ 17 * (60 * Y) ^ 6 * (12 * Y * (u * (3 * Y) ^ (-η))) := by gcongr
      _ = (60 ^ 6 * 12 * u ^ 31 * (3 * Y) ^ (-η)) * Y ^ 7 / u ^ 13 := by field_simp
      _ ≤ 1 * Y ^ 7 / u ^ 13 := by gcongr
      _ = Y ^ 7 / u ^ 13 := by ring
  calc (P:ℝ) ^ 7 * u ^ 17 * (2 * C / u ^ 31) +
        u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (2 * √(N:ℝ) * log N) +
        u ^ 17 * (2 * (2 * (N:ℝ)) + 1) ^ 6 * (N * (u * X' ^ (-η)))
      ≤ 2 * C * 432 ^ 7 * (Y ^ 7 / u ^ 13) + Y ^ 7 / u ^ 13 + Y ^ 7 / u ^ 13 := by
        linarith
    _ = (2 * C * 432 ^ 7 + 2) * (Y ^ 7 / u ^ 13) := by ring

/-- The whole difference at one `X`, given the size conditions. -/
theorem transfer_at {Y u R η c0 C : ℝ} (hY : 16 ≤ Y) (hJ : (11 * Y) ^ (3/4:ℝ) + 1 ≤ 0.01 * Y)
    (hu : 1 ≤ u) (hR2 : 2 ≤ R) (hRY : R ≤ exp (log (3 * Y) ^ (1/10:ℝ)))
    (z : ℝ) (S : Finset (Fin 4 × Bool))
    (hlam : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |lam m| ≤ u) (hz : ∀ m : ℕ, |Cz z m| ≤ u)
    (hCR : ∀ m : ℕ, |Cz R m| ≤ u)
    (hη : 0 ≤ η) (hgap : ∀ s : SiegelZero c0 R, s.β ≤ 1 - η) (hC : 0 ≤ C)
    (hTer : ∀ X' H : ℝ, 3 * Y ≤ X' → 2 ≤ X' ^ (5/8 + 1/8:ℝ) → X' ^ (5/8 + 1/8:ℝ) ≤ H → H ≤ X' →
      R ≤ exp (log X' ^ (1/10:ℝ)) → normI 17 X' H (diffT c0 R) ≤ 2 * C / u ^ 31)
    (hlog : log (12 * Y) ≤ u)
    (h2 : 60 ^ 6 * 8 * u ^ 31 ≤ √Y) (h3 : 60 ^ 6 * 12 * u ^ 31 * (3 * Y) ^ (-η) ≤ 1) :
    |P z Y S - Pw (Cz R) z Y S| ≤ 18 * (2 * C * 432 ^ 7 + 2) * (Y ^ 7 / u ^ 13) := by
  set N := ⌊11 * Y⌋₊ + 1 with hNdef
  have hN : 11 * Y < N := by rw [hNdef]; push_cast; exact Nat.lt_floor_add_one _
  have hN' : (N:ℝ) ≤ 12 * Y := by
    rw [hNdef]; push_cast
    have := Nat.floor_le (show (0:ℝ) ≤ 11 * Y by linarith)
    linarith
  have hN0 : 1 ≤ N := by omega
  obtain ⟨Pr, hPp, hP, hP'⟩ := Nat.exists_prime_lt_and_le_two_mul (18 * N) (by omega)
  haveI : Fact Pr.Prime := ⟨hPp⟩
  have h8 : 8 * Y ≤ ((2 * N : ℕ) : ℝ) := by push_cast; linarith
  have e : ((P z Y S - Pw (Cz R) z Y S : ℝ) : ℂ) =
      Bsum (Wfd lam z Y S) (2 * N) - Bsum (Wfd (Cz R) z Y S) (2 * N) := by
    push_cast
    rw [P_eq_Pw, Pw_box lam z (by linarith) S (2 * N) h8,
      Pw_box (Cz R) z (by linarith) S (2 * N) h8]
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e, telescope]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun j _ => slot_final hY hJ hu hR2 hRY z S j hlam hz hCR hη hgap hC hTer
    hlog h2 h3 N Pr hN hN' hP (by omega)).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem jfact {Y : ℝ} (hY : 1200 ^ 4 ≤ Y) : (11 * Y) ^ (3/4:ℝ) + 1 ≤ 0.01 * Y := by
  have Y0 : 0 < Y := lt_of_lt_of_le (by norm_num) hY
  have a1 : (1200:ℝ) ≤ Y ^ (1/4:ℝ) := by
    have := rpow_le_rpow (by norm_num) hY (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← rpow_natCast, ← rpow_mul (by norm_num), show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,
      rpow_one] at this
  have split : Y = Y ^ (3/4:ℝ) * Y ^ (1/4:ℝ) := by
    rw [← rpow_add Y0]; norm_num
  have b1 : (1:ℝ) ≤ Y ^ (3/4:ℝ) := one_le_rpow (by linarith) (by norm_num)
  have m : (11 * Y) ^ (3/4:ℝ) ≤ 11 * Y ^ (3/4:ℝ) := by
    rw [mul_rpow (by norm_num) Y0.le]
    have : (11:ℝ) ^ (3/4:ℝ) ≤ 11 ^ (1:ℝ) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [rpow_one] at this
    exact mul_le_mul_of_nonneg_right this (rpow_nonneg Y0.le _)
  nlinarith

/-- `log (12 Y) <= u`. -/
theorem ev_log12Y : ∀ᶠ X : ℝ in atTop, log (12 * Yof X) ≤ log X := by
  have t : Tendsto (fun u : ℝ => u ^ (1/10:ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [ev_log (t.eventually (eventually_ge_atTop 2)), ev_log (eventually_ge_atTop 24)]
    with X h1 h2
  rw [log_mul (by norm_num) (Yof_pos X).ne', logY_eq]
  have u0 : 0 < log X := by linarith
  have e : log X ^ (9/10:ℝ) * log X ^ (1/10:ℝ) = log X := by
    rw [← rpow_add u0]; norm_num
  have : log X ^ (9/10:ℝ) ≤ log X / 2 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h1 (rpow_nonneg u0.le (9/10:ℝ))
    linarith
  have l12 : log (12:ℝ) ≤ 11 := by
    have := log_le_sub_one_of_pos (x := (12:ℝ)) (by norm_num); linarith
  linarith

theorem sqrt_Yof (X : ℝ) : √(Yof X) = exp (log X ^ (9/10:ℝ) / 2) := by
  unfold Yof
  rw [show exp (log X ^ (9/10:ℝ)) = exp (log X ^ (9/10:ℝ) / 2) * exp (log X ^ (9/10:ℝ) / 2) by
    rw [← exp_add]; ring_nf, Real.sqrt_mul_self (exp_pos _).le]

/-- `(u^c0)^(-(2^(-19))) = 1/u^31` for `c0 = 31 * 2^19`. -/
theorem R_tera {u : ℝ} (hu : 0 < u) :
    (u ^ (31 * 2 ^ 19 : ℕ)) ^ (-((2:ℝ) ^ (-((17:ℕ):ℝ) - 2))) = 1 / u ^ 31 := by
  rw [← rpow_natCast, ← rpow_mul hu.le]
  have e : ((31 * 2 ^ 19 : ℕ) : ℝ) * -((2:ℝ) ^ (-((17:ℕ):ℝ) - 2)) = -((31:ℕ):ℝ) := by
    rw [show (-((17:ℕ):ℝ) - 2) = -((19:ℕ):ℝ) by push_cast; ring, rpow_neg (by norm_num),
      rpow_natCast]
    push_cast; ring
  rw [e, rpow_neg hu.le, rpow_natCast, one_div]

/-- `(u^c0)^(-1/(2 c0)) = u^(-1/2)`. -/
theorem R_siegel {u : ℝ} (hu : 0 < u) :
    (u ^ (31 * 2 ^ 19 : ℕ)) ^ (-(1 / (2 * ((31 * 2 ^ 19 : ℕ) : ℝ)))) = u ^ (-(1/2:ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul hu.le]
  congr 1
  field_simp

/-- **`TransferHyp` from Teravainen's Theorem 1.1** (and Siegel's theorem, proved). -/
theorem transferHyp_of_tera (hT : TeravainenThm11) : Young.FM.TransferHyp := by
  obtain ⟨c0, hc0, hk⟩ := hT
  obtain ⟨c, hc, C, hC, hTer⟩ := hk 17 (by norm_num) (1/8) (by norm_num)
  set cn : ℕ := 31 * 2 ^ 19 with hcn
  have cn0 : (0:ℝ) < cn := by rw [hcn]; positivity
  obtain ⟨cs, hcs, w0, hgap⟩ := siegel_gap c0 hc0 (1 / (2 * (cn:ℝ))) (by positivity)
  refine ⟨cn, by rw [hcn]; norm_num, 18 * (2 * C * 432 ^ 7 + 2), by positivity, ?_⟩
  filter_upwards [ev_Y_ge (1200 ^ 4), ev_log (eventually_ge_atTop (max (max 3 w0) (60 ^ 6 * 12))),
    ev_log (ev_pow_le_exp cn 1 (9/10 * (1/10)) one_pos (by norm_num)), ev_log11Y, ev_log12Y,
    ev_euler_le 12 (by norm_num), ev_euler_le cn (by rw [hcn]; norm_num),
    ev_log (ev_pow_le_exp 31 1 (9/10 * c) one_pos (by positivity)),
    ev_pow_le_Ypow 32 (1/2) (by norm_num),
    ev_log (ev_pow_le_exp 32 cs (2/5) hcs (by norm_num))]
    with X hY hu hRexp hl11 hl12 hez heR hter h2' h3' S _
  set u := log X with hudef
  set Y := Yof X with hYdef
  have u3 : 3 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu)
  have uw0 : w0 ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu)
  have uK : 60 ^ 6 * 12 ≤ u := le_trans (le_max_right _ _) hu
  have u0 : 0 < u := by linarith
  have u1 : 1 ≤ u := by linarith
  have hY16 : 16 ≤ Y := le_trans (by norm_num) hY
  have Y0 : 0 < Y := by linarith
  have upow : ∀ k : ℕ, 1 ≤ k → u ≤ u ^ k := fun k hk => by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ k := pow_le_pow_right₀ u1 hk
  set R : ℝ := u ^ cn with hRdef
  have hR3 : 3 ≤ R := le_trans u3 (upow cn (by rw [hcn]; norm_num))
  have hz3 : 3 ≤ u ^ 12 := le_trans u3 (upow 12 (by norm_num))
  have hRY : R ≤ exp (log (3 * Y) ^ (1/10:ℝ)) := by
    refine le_trans ?_ (exp_le_exp.mpr (log3Y_pow_ge u1 (by norm_num)))
    simpa using hRexp
  -- weights bounds
  have hlam : ∀ m : ℕ, (m:ℝ) ≤ 11 * Y → |lam m| ≤ u := by
    intro m hm
    unfold lam
    split_ifs with hp
    · have m2 : (2:ℝ) ≤ m := by exact_mod_cast hp.two_le
      rw [abs_of_nonneg (log_nonneg (by linarith))]
      exact (log_le_log (by linarith) hm).trans hl11
    · simp; linarith
  have hCz : ∀ (a : ℕ) (w : ℝ), w = u ^ a → 3 ≤ w → exp 1 * (1 + log (u ^ a)) ^ 3 ≤ u →
      ∀ m : ℕ, |Cz w m| ≤ u := by
    intro a w hw h3 he m
    rw [abs_of_nonneg (Cz_nonneg w m)]
    exact (Cz_le_euler h3 m).trans (by rw [hw]; exact he)
  have hz := hCz 12 (u ^ 12) rfl hz3 hez
  have hCR := hCz cn R rfl hR3 heR
  -- Siegel
  set η := cs * R ^ (-(1 / (2 * (cn:ℝ)))) with hηdef
  have hη : 0 ≤ η := by positivity
  have hgap' : ∀ s : SiegelZero c0 R, s.β ≤ 1 - η := fun s =>
    hgap R (le_trans uw0 (upow cn (by rw [hcn]; norm_num))) s
  have hηu : η = cs * u ^ (-(1/2:ℝ)) := by rw [hηdef, hRdef, R_siegel u0]
  have h3 : 60 ^ 6 * 12 * u ^ 31 * (3 * Y) ^ (-η) ≤ 1 := by
    have a : (3 * Y) ^ (-η) ≤ Y ^ (-η) :=
      Real.rpow_le_rpow_of_nonpos Y0 (by linarith) (by linarith)
    have b : Y ^ (-η) = exp (-(cs * u ^ (2/5:ℝ))) := by
      rw [hYdef, Yof, ← exp_mul, hηu]
      apply congrArg Real.exp
      rw [show log X = u from rfl]
      have : u ^ (9/10:ℝ) * u ^ (-(1/2:ℝ)) = u ^ (2/5:ℝ) := by
        rw [← rpow_add u0]; norm_num
      linear_combination (-cs) * this
    have c' : 60 ^ 6 * 12 * u ^ 31 ≤ u ^ 32 := by
      calc 60 ^ 6 * 12 * u ^ 31 ≤ u * u ^ 31 := mul_le_mul_of_nonneg_right uK (by positivity)
        _ = u ^ 32 := by ring
    have d : 0 ≤ (3 * Y) ^ (-η) := rpow_nonneg (by linarith) _
    calc 60 ^ 6 * 12 * u ^ 31 * (3 * Y) ^ (-η) ≤ u ^ 32 * exp (-(cs * u ^ (2/5:ℝ))) := by
          rw [← b]; gcongr
      _ ≤ exp (cs * u ^ (2/5:ℝ)) * exp (-(cs * u ^ (2/5:ℝ))) := by gcongr
      _ = 1 := by rw [← exp_add]; simp
  have h2 : 60 ^ 6 * 8 * u ^ 31 ≤ √Y := by
    rw [hYdef, sqrt_Yof]
    have c' : 60 ^ 6 * 8 * u ^ 31 ≤ u ^ 32 := by
      calc 60 ^ 6 * 8 * u ^ 31 ≤ u * u ^ 31 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = u ^ 32 := by ring
    refine c'.trans (h2'.trans (le_of_eq ?_))
    apply congrArg Real.exp; ring
  -- Teravainen
  have hTer' : ∀ X' H : ℝ, 3 * Y ≤ X' → 2 ≤ X' ^ (5/8 + 1/8:ℝ) → X' ^ (5/8 + 1/8:ℝ) ≤ H →
      H ≤ X' → R ≤ exp (log X' ^ (1/10:ℝ)) → normI 17 X' H (diffT c0 R) ≤ 2 * C / u ^ 31 := by
    intro X' H h1 a1 a2 a3 a4
    refine (hTer X' H R a1 a2 a3 (by linarith) a4).trans ?_
    rw [hRdef, R_tera u0]
    have lX : u ^ (9/10:ℝ) ≤ log X' :=
      (log3Y_ge X).trans (log_le_log (by linarith) h1)
    have e1 : exp (-(log X' ^ c)) ≤ 1 / u ^ 31 := by
      have m1 : u ^ (9/10 * c) ≤ log X' ^ c := by
        rw [rpow_mul u0.le]; exact rpow_le_rpow (by positivity) lX hc.le
      rw [le_div_iff₀ (by positivity)]
      calc exp (-(log X' ^ c)) * u ^ 31 ≤ exp (-(u ^ (9/10 * c))) * exp (1 * u ^ (9/10 * c)) := by
            gcongr
        _ = 1 := by rw [← exp_add]; simp
    calc C * (1 / u ^ 31 + exp (-(log X' ^ c))) ≤ C * (1 / u ^ 31 + 1 / u ^ 31) := by gcongr
      _ = 2 * C / u ^ 31 := by ring
  have hJ := jfact hY
  have res := transfer_at hY16 hJ u1 (by linarith) hRY (u ^ 12) S hlam hz hCR hη hgap' hC.le
    hTer' hl12 h2 h3
  calc |P (u ^ 12) Y S - Pw (Cz R) (u ^ 12) Y S| ≤
      18 * (2 * C * 432 ^ 7 + 2) * (Y ^ 7 / u ^ 13) := res
    _ = 18 * (2 * C * 432 ^ 7 + 2) * Y ^ 7 / u ^ 13 := by ring

end Young.FD
