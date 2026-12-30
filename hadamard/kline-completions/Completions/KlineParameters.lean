import Completions.KlineSource
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Filter Matrix PartialHad
open ButsonTowers.ShortIntervalBound

variable {w t s u K : Nat}

/-- The bounds on h, the widths, both eigenvalues and the surplus, from
Kline 2612.07897v1, Sections 4 and 5, and the completion paper,
Section 3. Here d is the sum of the widths. -/
theorem width_estimates {w t h s u N delta : Real}
    (ht : 4 <= t) (hN : 0 <= N) (hw : w = t * h + (s + u))
    (hcenter : w = (t + 2) * N) (hdelta : delta * t ^ 2 = w)
    (hs : N <= s) (hu : N <= u) (hs' : s <= N + delta / 4) (hu' : u <= N + delta / 4) :
    61 * N <= 64 * h /\ h <= N /\ 32 * s <= 35 * N /\ 32 * u <= 35 * N /\
      13 * N <= 8 * (w - t * s) /\ 13 * N <= 8 * (w - t * u) /\
      s + u - 2 * h <= delta /\ s + u - 2 * h <= h := by
  have ht0 : 0 < t := by linarith
  have hdeltaN : 8 * delta <= 3 * N := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht0)
    have ht' : 8 * (t + 2) <= 3 * t ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 <= 3 * t + 4 by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_right ht' hN, hdelta, hcenter]
  have hh : t * (N - h) = s + u - 2 * N := by nlinarith only [hw, hcenter]
  have hh' : h <= N := by
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hh, hs, hu]
  have hlo : 61 * N <= 64 * h := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh'), hh, hs', hu', hdeltaN]
  have htd : 2 * t * delta <= 3 * N := by
    apply le_of_mul_le_mul_right _ ht0
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 * (t + 2) <= 3 * t by linarith) hN,
      hdelta, hcenter]
  have hrs : s + u - 2 * h <= delta := by
    nlinarith only [hh, hs, hs', hu', mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh')]
  refine ctor[hlo, hh', by linarith, by linarith, ?_, ?_, hrs, by linarith]
  next =>
    nlinarith only [hcenter, htd, mul_le_mul_of_nonneg_left hs' ht0.le]
  next =>
    nlinarith only [hcenter, htd, mul_le_mul_of_nonneg_left hu' ht0.le]

private theorem window_mul {w t : Nat} (ht : 0 < t) :
    widthWindow w t * (t : Real) ^ 2 = w := by
  exact subscriptZero[div_mul_cancel] _ (by positivity)

private theorem center_mul (w t : Nat) :
    (w : Real) = ((t : Real) + 2) * centerWidth w t := by
  rw [mul_comm]
  exact (subscriptZero[div_mul_cancel] _ (by positivity)).symm

/-- The small positive displacement to the chosen residue class. -/
private theorem residue_offset (a b q : Nat) (hq : 0 < q) :
    Exists fun e : Nat => e < q /\ (a + e) % q = b % q := by
  have ha := Nat.mod_lt a hq
  have hb := Nat.mod_lt b hq
  by_cases hab : a % q <= b % q
  next =>
    refine ctor[b % q - a % q, by omega, ?_]
    rw [<- Nat.mod_add_mod, show a % q + (b % q - a % q) = b % q by omega, Nat.mod_mod]
  next =>
    refine ctor[q + b % q - a % q, by omega, ?_]
    rw [<- Nat.mod_add_mod, show a % q + (q + b % q - a % q) = b % q + q by omega]
    simp

/-- A whole residue class across the width window supplies a width in
its upper half once the step is at most Delta/8. -/
theorem width_in_upper_half {N delta : Real} {r q : Nat} (hq : 0 < q)
    (ha : 0 <= N + delta / 8) (hstep : (q : Real) <= delta / 8) :
    Exists fun s : Nat => N + delta / 8 <= (s : Real) /\ (s : Real) <= N + delta / 4 /\ s % q = r % q := by
  let a := Nat.ceil (N + delta / 8)
  cases residue_offset a r q hq
  rename_i e rest
  cases rest
  rename_i he hr
  have he' : (e : Real) + 1 <= (q : Real) := by exact_mod_cast (show e + 1 <= q by omega)
  have hal : N + delta / 8 <= (a : Real) := Nat.le_ceil _
  have hau : (a : Real) < N + delta / 8 + 1 := Nat.ceil_lt_add_one ha
  refine ctor[a + e, ?_, ?_, hr] <;> push_cast <;> linarith [(Nat.cast_nonneg e : 0 <= (e : Real))]

/-- The sign property of the appended matrices follows from that of A. -/
private theorem appended_sign {h : Nat} (B : Blocks h t s u) (ht : 0 < t) :
    IsSignMat B.P /\ IsSignMat B.Q := by
  let j : Fin t := ctor[0, ht]
  constructor
  next =>
    intro a b
    have hp : B.P a b * B.v j = 1 \/ B.P a b * B.v j = -1 :=
      B.sign (a, j) (Sum.inr (Sum.inl b))
    rcases B.hv j with hj | hj <;> rw [hj] at hp <;> omega
  next =>
    intro a b
    have hp : B.Q a b * B.v' j = 1 \/ B.Q a b * B.v' j = -1 :=
      B.sign (a, j) (Sum.inr (Sum.inr b))
    rcases B.hv' j with hj | hj <;> rw [hj] at hp <;> omega

private theorem eigenvalue_odd {m P s : Nat} {mu : Int}
    (hm : Odd m) (hs : 4 divides s)
    (hl : 4 * mu + ((4 * P : Nat) : Int) * s = ((4 * m : Nat) : Int)) : Odd mu := by
  cases hs
  rename_i b hb
  subst s
  cases hm
  rename_i a ha
  refine ctor[(a : Int) - 2 * P * b, ?_]
  push_cast at hl
  have ha' : (m : Int) = 2 * a + 1 := by exact_mod_cast ha
  linarith only [hl, ha']

/-- Kline 2612.07897v1, Section 5, for each supplied small-branch array.
The final maximality step uses the criterion in Kline's Lean release. -/
theorem KlineArray.isMaximal {m P : Nat} {A : KlineArray (4 * m) (4 * P) s u K}
    (hm : Odd m) (ht : 0 < 4 * P) (hs : 4 divides s) (hu : 4 divides u) (hh : 0 < A.h) (hgap : Gap A.B) :
    IsMaximal A.B.A := by
  cases appended_sign A.B ht
  rename_i hP hQ
  have hh' : 0 < (A.h : Int) := by exact_mod_cast hh
  refine criterion_isMaximal A.B.S A.B.v A.B.v' A.B.P A.B.Q A.B.T A.B.U A.B.mu A.B.nu
    ht A.B.hv A.B.hv' A.B.ho hP hQ A.B.pp A.B.qq hs hu A.nonsingular A.comm0 A.comm1
    A.B.act A.B.act' A.B.tt (eigenvalue_odd hm hs A.lambda0)
    A.B.uu (eigenvalue_odd hm hu A.lambda1) ?_ ?_
  next =>
    nlinarith only [hgap.1, sq_pos_of_pos hh', sq_nonneg (s : Int)]
  next =>
    nlinarith only [hgap.2, sq_pos_of_pos hh', sq_nonneg (u : Int)]

private theorem prime_square_scale {n P : Nat} {eps : Real} (hn : 1 < n)
    (h1 : firstPrimeScale n (eps / 2) <= (P : Real))
    (h2 : (P : Real) <= 2 * firstPrimeScale n (eps / 2)) :
    16 * (n : Real) ^ ((2 : Real) / 3) <= ((4 * P : Nat) : Real) ^ 2 * Real.log n ^ eps /\
      ((4 * P : Nat) : Real) ^ 2 * Real.log n ^ eps <= 64 * (n : Real) ^ ((2 : Real) / 3) := by
  have hn0 : 0 < (n : Real) := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hY : 0 <= firstPrimeScale n (eps / 2) := by unfold firstPrimeScale; positivity
  have he : firstPrimeScale n (eps / 2) ^ 2 * Real.log n ^ eps = (n : Real) ^ ((2 : Real) / 3) := by
    have hn2 : ((n : Real) ^ ((1 : Real) / 3)) ^ 2 = (n : Real) ^ ((2 : Real) / 3) := by
      rw [<- Real.rpow_natCast, <- Real.rpow_mul hn0.le]
      norm_num
    have hlog2 : (Real.log n ^ (-(eps / 2))) ^ 2 * Real.log n ^ eps = 1 := by
      rw [<- Real.rpow_natCast, <- Real.rpow_mul hl.le, <- Real.rpow_add hl]
      rw [show -(eps / 2) * ((2 : Nat) : Real) + eps = 0 by ring, Real.rpow_zero]
    rw [firstPrimeScale, mul_pow, mul_assoc, hn2, hlog2, mul_one]
  have hlo := mul_le_mul_of_nonneg_right (square_mono hY h1) (Real.rpow_nonneg hl.le eps)
  have hhi := mul_le_mul_of_nonneg_right (square_mono (Nat.cast_nonneg P : 0 <= (P : Real)) h2)
    (Real.rpow_nonneg hl.le eps)
  push_cast
  rw [he] at hlo
  rw [mul_pow, mul_assoc, he] at hhi
  constructor <;> nlinarith only [hlo, hhi]

private theorem eventually_width_cube (C : Nat) (hC : 3 <= C) :
    Filter.Eventually (fun n : Nat => 8 * commonWidth C n ^ 3 <= n) atTop := by
  have hpow := (tendsto_natCast_atTop_atTop (R := Real)).eventually
    (eventually_gap_pow_le_iterated_log C 4 0)
  filter_upwards [hpow] with n hn
  have hW : 8 <= commonWidth C n := by
    have hE : 3 <= commonExponent C n := by
      unfold commonExponent
      have hpow : 1 <= (3 : Nat) ^ logStar (n : Real) := by
        exact Nat.one_le_pow _ _ (by decide)
      nlinarith
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hE
  have hnreal : (commonWidth C n : Real) ^ 4 <= (n : Real) := by
    simpa [commonWidth, commonExponent] using hn
  have hn' : commonWidth C n ^ 4 <= n := by exact_mod_cast hnreal
  calc
    8 * commonWidth C n ^ 3 <= commonWidth C n * commonWidth C n ^ 3 :=
      Nat.mul_le_mul_right _ hW
    _ = commonWidth C n ^ 4 := by ring
    _ <= n := hn'

private theorem eventually_width_le_loglog (C : Nat) :
    Filter.Eventually (fun n : Nat => (commonWidth C n : Real) <= Real.log (Real.log n)) atTop := by
  have hcast := tendsto_natCast_atTop_atTop (R := Real)
  have hpow := hcast.eventually (eventually_gap_pow_le_iterated_log C 2 2)
  have hll := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcast)).eventually
    (eventually_ge_atTop (max (2 / Real.log 2) |Real.log (Real.log 2)|))
  filter_upwards [hpow, hll, eventually_gt_atTop (1 : Nat)] with n hp hll hn
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change max (2 / Real.log 2) |Real.log (Real.log 2)| <= Real.log (Real.log n) at hll
  have hl1 := (le_max_left ..).trans hll
  have hl2 := (le_max_right ..).trans hll
  have hll0 : 0 <= Real.log (Real.log n) := (abs_nonneg _).trans hl2
  have hb : ((Real.logb 2)^[2] (n : Real)) <= Real.log (Real.log n) ^ 2 := by
    rw [show ((Real.logb 2)^[2] (n : Real)) = Real.logb 2 (Real.logb 2 n) by rfl,
      Real.logb, Real.logb, Real.log_div hlog.ne' hlog2.ne', subscriptZero[div_le_iff] hlog2]
    have hl3 := (subscriptZero[div_le_iff] hlog2).1 hl1
    nlinarith only [mul_le_mul_of_nonneg_right hl3 hll0, (neg_le_abs _).trans hl2]
  apply le_of_sq_le_sq _ hll0
  simpa [commonWidth, commonExponent] using hp.trans hb

private theorem common_width_dvd_listPower {C n : Nat}
    (hle : (commonWidth C n : Real) <= Real.log (Real.log n)) :
    commonWidth C n divides listPower (commonWidth C n) n := by
  apply pow_dvd_pow
  apply (Nat.lt_two_pow_self (n := commonExponent C n)).le.trans
  have hW : 0 <= (commonWidth C n : Real) := by positivity
  have hm := mul_le_mul_of_nonneg_left hle hW
  have hs : (commonWidth C n : Real) <=
      Real.sqrt ((commonWidth C n : Real) * Real.log (Real.log n)) := by
    rw [Real.le_sqrt hW (mul_nonneg hW (hW.trans hle))]
    simpa [sq] using hm
  exact_mod_cast hs.trans (Nat.le_ceil _)

private theorem common_width_four_dvd {C n : Nat} (hC : 3 <= C) :
    4 divides commonWidth C n := by
  change 2 ^ 2 divides 2 ^ commonExponent C n
  apply pow_dvd_pow
  have h : 0 < (3 : Nat) ^ logStar (n : Real) := by positivity
  unfold commonExponent
  nlinarith

private theorem exists_padding {n D w W d : Nat} (hn : n = D * w)
    (hW : 0 < W) (hD : D < 8 * W) (hbound : 8 * W ^ 3 <= n)
    (hd : 0 < d) (hdw : 2 * d <= w) (hwn : w <= n) :
    Exists fun e : Nat => e < W /\ W divides d + e /\ e ^ 2 <= w /\ d + e <= n := by
  cases residue_offset d 0 W hW
  rename_i e rest
  cases rest
  rename_i he hmod
  have hWw : W ^ 2 <= w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 * W by positivity)
    calc
      8 * W * W ^ 2 = 8 * W ^ 3 := by ring
      _ <= n := hbound
      _ <= 8 * W * w := by rw [hn]; exact Nat.mul_le_mul_right _ hD.le
  have hWn : 2 * W <= n := by
    have hpos : 1 <= W ^ 2 := Nat.one_le_pow _ _ hW
    have hW3 : W <= W ^ 3 := by
      simpa [pow_succ] using Nat.mul_le_mul_right W hpos
    omega
  have he2 := Nat.pow_le_pow_left he.le 2
  exact ctor[e, he, Nat.dvd_iff_mod_eq_zero.mpr (by simpa using hmod), he2.trans hWw, by omega]

/-- The arithmetic reduction applies to each supplied array and preserves
its rows in Parameters. The Hadamard orders for the two auxiliary squares
come from Kolpakov 2612.00445v3, Lemma 5 and equation (2). -/
theorem parameters_of_kline_array {n v m P s u C : Nat} {eps : Real}
    (hm : Odd m) (hn : n = 2 ^ v * (4 * m)) (hn' : 1 < n)
    (hC : 3 <= C)
    (hpacket : forall a : Nat, 0 < a -> a <= n -> PacketAt (commonExponent C n) a)
    (hsmall : 2 ^ v < 8 * commonWidth C n) (hbound : 8 * commonWidth C n ^ 3 <= n)
    (hlist : commonWidth C n divides listPower (commonWidth C n) n)
    (hP : P.Prime) (hP1 : firstPrimeScale n (eps / 2) <= (P : Real))
    (hP2 : (P : Real) <= 2 * firstPrimeScale n (eps / 2))
    (hs4 : 4 divides s) (hgu : listPower (commonWidth C n) n divides u)
    (hs0 : centerWidth (4 * m) (4 * P) <= (s : Real))
    (hu0 : centerWidth (4 * m) (4 * P) <= (u : Real))
    (hs1 : (s : Real) <= centerWidth (4 * m) (4 * P) + widthWindow (4 * m) (4 * P) / 4)
    (hu1 : (u : Real) <= centerWidth (4 * m) (4 * P) + widthWindow (4 * m) (4 * P) / 4)
    (A : KlineArray (4 * m) (4 * P) s u (listPower (commonWidth C n) n ^ 2)) :
    Exists fun p : Parameters n eps =>
      p.h = A.h /\ p.t = 4 * P /\ p.s = s /\ p.u = u /\ p.w = 4 * m /\
      p.D = 2 ^ v /\ HEq p.B A.B := by
  let t := 4 * P
  let w := 4 * m
  let D := 2 ^ v
  let W := commonWidth C n
  let g := listPower W n
  let N := centerWidth w t
  let delta := widthWindow w t
  have ht : 4 <= t := by dsimp [t]; have := hP.two_le; omega
  have ht0 : 0 < t := by omega
  have hw0 : 0 < w := by
    cases hm
    rename_i k hk
    dsimp [w]
    omega
  have hN : 0 < N := by unfold N centerWidth; positivity
  have hW0 : 0 < W := Nat.two_pow_pos _
  have h4 : 4 divides W := common_width_four_dvd hC
  have hu4 : 4 divides u := h4.trans (hlist.trans hgu)
  have hw : (w : Real) = (t : Real) * A.h + ((s : Real) + u) := by exact_mod_cast A.width
  cases width_estimates
    (by exact_mod_cast ht) hN.le hw (center_mul w t) (window_mul ht0) hs0 hu0 hs1 hu1
  rename_i hhl rest
  cases rest
  rename_i hhu rest
  cases rest
  rename_i hsu rest
  cases rest
  rename_i huu rest
  cases rest
  rename_i hml rest
  cases rest
  rename_i hnu rest
  cases rest
  rename_i hrdelta hrh
  have hh0 : 0 < A.h := by
    have hp : 0 < (A.h : Real) := by linarith
    exact_mod_cast hp
  have hhs : A.h <= s := by exact_mod_cast hhu.trans hs0
  have hhu' : A.h <= u := by exact_mod_cast hhu.trans hu0
  let r := s + u - 2 * A.h
  have hr : s + u = 2 * A.h + r := by dsimp [r]; omega
  have hr' : (s : Real) + u = 2 * A.h + r := by exact_mod_cast hr
  have hrh' : r <= A.h := by exact_mod_cast (show (r : Real) <= A.h by linarith only [hr', hrh])
  have hrt : r * t ^ 2 <= w := by
    have h := window_mul (w := w) ht0
    have hrle : (r : Real) <= delta := by linarith only [hr', hrdelta]
    exact_mod_cast (mul_le_mul_of_nonneg_right hrle (sq_nonneg (t : Real))).trans_eq h
  have hlam : 4 * (A.B.mu : Real) + (t : Real) * s = w := by exact_mod_cast A.lambda0
  have hlam' : 4 * (A.B.nu : Real) + (t : Real) * u = w := by exact_mod_cast A.lambda1
  have hml' : 13 * N <= 32 * (A.B.mu : Real) := by linarith only [hlam, hml]
  have hnu' : 13 * N <= 32 * (A.B.nu : Real) := by linarith only [hlam', hnu]
  have hgap : Gap A.B := by
    exact ctor[by exact_mod_cast window_gap hN.le (Nat.cast_nonneg s) hhl hhu hsu hml',
      by exact_mod_cast window_gap hN.le (Nat.cast_nonneg u) hhl hhu huu hnu']
  have hhalf : 2 * (s + u) <= w := by
    have hsign0 : 0 < (A.B.mu : Real) := by exact_mod_cast A.B.pm
    have hsign1 : 0 < (A.B.nu : Real) := by exact_mod_cast A.B.pn
    have h := mul_le_mul_of_nonneg_right (show 4 <= (t : Real) by exact_mod_cast ht)
      (show 0 <= (s : Real) + u by positivity)
    have hb : 2 * ((s : Real) + u) <= w := by nlinarith only [h, hlam, hlam', hsign0, hsign1]
    exact_mod_cast hb
  have hwn : w <= n := by
    rw [hn]
    simpa [w] using Nat.mul_le_mul_right w (Nat.one_le_two_pow (n := v))
  cases
    exists_padding (D := D) hn hW0 hsmall hbound (by omega : 0 < s + u) hhalf hwn
  rename_i e rest
  cases rest
  rename_i unused290 rest
  cases rest
  rename_i heW rest
  cases rest
  rename_i hew hen
  have hhW : W divides A.h := by
    cases A.count
    rename_i q hq
    rw [hq]
    exact dvd_mul_of_dvd_right (hlist.trans (dvd_pow_self g (by decide))) _
  have hmode : Young.H A.h := hadamard_of_common_width hpacket hh0
    (hhs.trans (by omega)) hhW
  have htail : Young.H (s + u + e) :=
    hadamard_of_common_width hpacket (by omega) hen heW
  cases prime_square_scale hn' hP1 hP2
  rename_i hpl hpu
  refine ctor[{
    h := A.h, t := t, s := s, u := u, w := w, D := D, r := r, e := e, B := A.B
    width := hn
    sizes := ctor[A.width, hr, hrh', hrt, hew, hhs, hhu', A.lambda0, A.lambda1]
    large := by omega
    maximal := A.isMaximal hm ht0 hs4 hu4 hh0 hgap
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
    pu := hpu }, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl]

/-- The source of the unchanged hypothesis Kline. The only external input
is the small-branch construction. -/
theorem kline_from_source (hk : KlineSmallBranch) : Kline := by
  intro eps heps
  cases common_packets
  rename_i C rest
  cases rest
  rename_i hC packets
  filter_upwards [hk C packets (eps / 2) (by positivity),
    eventually_width_cube C hC, eventually_width_le_loglog C, eventually_gt_atTop (1 : Nat)]
    with n harray hcube hlog hn
  intro hn4
  cases hn4
  rename_i a ha
  have hap : a <> 0 := by rintro rfl; simp at ha; omega
  cases Nat.exists_eq_two_pow_mul_odd hap
  rename_i v rest
  cases rest
  rename_i m rest
  cases rest
  rename_i hm hm'
  have hmn : n = 2 ^ v * (4 * m) := by rw [ha, hm']; ring
  have hm0 : 0 < m := by
    cases hm
    rename_i k hk
    omega
  by_cases hD : 8 * commonWidth C n <= 2 ^ v
  next =>
    exact Or.inl (large_power_of_two_order (packets n) hm0 hmn hD)
  right
  have hsmall := Nat.lt_of_not_ge hD
  cases harray v m hm hmn hsmall false
  rename_i F _
  have hstep : 0 < 4 * (4 * F.P) * listPower (commonWidth C n) n ^ 2 := by
    have := F.primeP.pos
    unfold listPower
    positivity
  have hN : 0 <= centerWidth (4 * m) (4 * F.P) := by unfold centerWidth; positivity
  have hdelta : 0 <= widthWindow (4 * m) (4 * F.P) := by unfold widthWindow; positivity
  cases width_in_upper_half hstep
    (by positivity : 0 <= centerWidth (4 * m) (4 * F.P) + widthWindow (4 * m) (4 * F.P) / 8)
    F.spacing
  rename_i s1 rest
  cases rest
  rename_i hsl rest
  cases rest
  rename_i hsu hr
  have hsl' : centerWidth (4 * m) (4 * F.P) <= (s1 : Real) := by linarith
  have hdiv := F.arithmetic.width_multiple (s := s1) hr
  cases F.arrays s1 hsl' hsu hr
  rename_i A
  have hY : 0 <= firstPrimeScale n (eps / 2) := by unfold firstPrimeScale; positivity
  have h1 : firstPrimeScale n (eps / 2) <= (F.P : Real) := by
    rcases F.firstRange with h | h <;> linarith [h.1]
  have h2 : (F.P : Real) <= 2 * firstPrimeScale n (eps / 2) := by
    rcases F.firstRange with h | h <;> linarith [h.2]
  have hs4 : 4 divides F.p + 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have := F.arithmetic.prime_mod_four
    omega
  have hs0 : centerWidth (4 * m) (4 * F.P) <= ((F.p + 1 : Nat) : Real) := by
    push_cast
    linarith [F.secondRange.1]
  have hs1 : ((F.p + 1 : Nat) : Real) <=
      centerWidth (4 * m) (4 * F.P) + widthWindow (4 * m) (4 * F.P) / 4 := by
    simpa only [Nat.cast_add, Nat.cast_one] using F.firstWidth
  cases parameters_of_kline_array hm hmn hn hC (packets n) hsmall hcube
    (common_width_dvd_listPower hlog) F.primeP h1 h2 hs4 hdiv hs0 hsl' hs1 hsu A
  rename_i p rest373
  exact ctor[p]

/-- Kline 2612.07897v1, Section 5, invoking the imported
Bulutoglu and Kaziska tensor lemma on the supplied maximal array. -/
theorem maximal_tensor {n : Nat} {eps : Real} (p : Parameters n eps) (hD : 0 < p.D)
    (H : Matrix (Fin p.D) (Fin p.D) Int) (hs : IsSignMat H) (ho : orth H) :
    IsMaximal (H.kronecker p.B.A) := by
  have : Nonempty (Fin p.D) := ctor[ctor[0, hD]]
  have hgram : H * H.transpose = (p.D : Int) *s (1 : Matrix (Fin p.D) (Fin p.D) Int) := by
    ext i j
    have he : (H * H.transpose) i j = dotProduct (H i) (H j) := rfl
    rw [he]
    by_cases hij : i = j
    next =>
      subst j
      simp [dot_self_sign_fin (hs i)]
    next =>
      simp [ho i j hij, Matrix.one_apply_ne hij]
  apply tensor_isMaximal _ _ _ p.maximal
  intro hz
  have he := congrArg Matrix.det hgram
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_fin] at he
  exact (pow_ne_zero _ (by exact_mod_cast hD.ne') he.symm)

end Completions

namespace Completions
open Filter PartialHad

/-- The truncation bound with the natural-log gap discharged. -/
theorem unrestricted_proved (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun n : Nat => Exists fun X : Matrix (Fin n) (Fin n) Int =>
      IsSignMat X /\ (energy X : Real) <= (n:Real)^2 * Real.log n ^ eps) atTop :=
  unrestricted kolpakov_proved eps he

/-- The all-order completion bound with the construction input exposed. -/
theorem all_orders_from_source (hk : KlineSmallBranch) (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun n : Nat => Dvd.dvd 4 n ->
      Exists fun X : Matrix (Fin n) (Fin n) Int =>
        IsSignMat X /\ 4*(energy X : Real) <= 11*scale n eps) atTop :=
  all_orders (kline_from_source hk) eps he

end Completions
