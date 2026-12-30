import TeraPrimes.Brun

open Finset Review.Lemma1 Teravainen Filter Real
noncomputable section
namespace TeraPrimes

scoped macro "large " x:ident ", " p:term : term =>
  `(Filter.Eventually (fun $x : Real => $p) Filter.atTop)

def scale (X a : Real) := exp (log X ^ a)

theorem scale_pos (X a : Real) : 0 < scale X a := exp_pos _

theorem scale_mono {X a b : Real} (hx : 1 <= log X) (hab : a <= b) :
    scale X a <= scale X b := exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hx hab)

theorem scale_large {a : Real} (ha : 0 < a) (M : Real) :
    large X, M <= scale X a :=
  ((tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp tendsto_log_atTop))).eventually
    (eventually_ge_atTop M)

theorem log_large (M : Real) : large X, M <= log X :=
  tendsto_log_atTop.eventually (eventually_ge_atTop M)

theorem power_gap {a b : Real} (hab : a < b) (M : Real) :
    large X, M * log X ^ a <= log X ^ b := by
  filter_upwards [log_large 1, ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    tendsto_log_atTop).eventually (eventually_ge_atTop M)] with X hx h
  change M <= log X ^ (b - a) at h
  rw [rpow_sub (by linarith : 0 < log X)] at h
  have hp : 0 < log X := by linarith
  field_simp at h
  exact h

theorem scale_pow {a b : Real} (hab : a < b) (n : Nat) :
    large X, scale X a ^ n <= scale X b := by
  filter_upwards [power_gap hab n] with X h
  unfold scale
  rwa [<- exp_natCast_mul, exp_le_exp]

theorem log_pow_scale {a : Real} (ha : 0 < a) (n : Nat) :
    large X, log X ^ n <= scale X a := by
  have hh := (isLittleO_log_rpow_atTop ha).bound
    (show 0 < 1 / ((n : Real) + 1) by positivity)
  filter_upwards [log_large 1, tendsto_log_atTop.eventually hh] with X hx h
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (rpow_nonneg (by linarith : 0 <= log X) a)] at h
  have hl := log_nonneg hx
  have hp : 0 < log X := by linarith
  unfold scale
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  rw [one_div, inv_mul_eq_div] at h
  field_simp at h
  nlinarith

theorem scale_rpow {a b : Real} (ha : a < 1) (hb : 0 < b) :
    large X, scale X a <= X ^ b := by
  filter_upwards [eventually_ge_atTop 1, power_gap ha (1 / b)] with X hx h
  rw [rpow_one, one_div, inv_mul_eq_div] at h
  rw [scale, rpow_def_of_pos (by linarith : 0 < X), exp_le_exp]
  field_simp at h
  linarith

theorem depth_small :
    large X, cutoff X ^ (2 * (depth (cutoff X) + 1) + 20) <= X ^ (1 / 12 : Real) := by
  filter_upwards [eventually_ge_atTop 1, log_large 1,
    power_gap (show (1 / 10 : Real) + 1 / 10 < 1 by norm_num) 744] with X hx hl h
  have hp : 0 < log X := by linarith
  let u := log X ^ (1 / 10 : Real)
  have hu : 1 <= u := Real.one_le_rpow hl (by norm_num)
  rw [rpow_one, rpow_add hp] at h
  change 744 * (u * u) <= log X at h
  change exp u ^ (2 * (depth (exp u) + 1) + 20) <= _
  rw [<- exp_natCast_mul, rpow_def_of_pos (by linarith : 0 < X), exp_le_exp]
  have hk : (depth (exp u) : Real) <= 20 * u := by
    rw [depth, log_exp]
    exact Nat.floor_le (by linarith)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk (by linarith : 0 <= u)]

theorem coeff_crude {w : Real} (hw : 3 <= w) : coefficient w <= w ^ 4 := by
  have h1 : (1 : Real) <= Nat.floor w := by
    exact_mod_cast Nat.le_floor (show ((1 : Nat) : Real) <= w by norm_num; linarith)
  have h0 := Real.log_nonneg h1
  have hu : 1 + log (Nat.floor w) <= w := by
    have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < (Nat.floor w : Real))
    linarith [Nat.floor_le (by linarith : 0 <= w)]
  have he : exp 1 <= w := by linarith [exp_one_lt_d9]
  refine (coeff_le hw).trans ?_
  calc
    _ <= w * w ^ 3 := by gcongr
    _ = _ := by ring

/-- Parameters for a long interval containing exactly N integers. -/
structure Room (X w N : Real) : Prop where
  hx : 6 <= X
  hw : 3 <= w
  hlog : 1 <= log X
  htop : w <= X
  hsize : w ^ (2 * (depth w + 1) + 20) <= X ^ (1 / 12 : Real)
  hlen : X ^ (7 / 12 : Real) <= N

theorem room_large :
    large X, forall N : Real, X ^ (7 / 12 : Real) <= N -> Room X (cutoff X) N := by
  filter_upwards [eventually_ge_atTop 6, scale_large (show (0 : Real) < 1/10 by norm_num) 3,
    log_large 1, scale_rpow (show (1/10 : Real) < 1 by norm_num) zero_lt_one,
    depth_small] with X hx hw hl ht hd
  rw [rpow_one] at ht
  exact fun _ hn => Room.mk hx hw hl ht hd hn

variable {X w N : Real}

theorem Room.base (h : Room X w N) : 1 <= X ^ (1 / 2 : Real) :=
  one_le_rpow (by linarith [h.hx]) (by norm_num)

theorem Room.main (h : Room X w N) :
    w ^ (2 * (depth w + 1) + 20) * sqrt X <= N := by
  rw [sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_right h.hsize (rpow_nonneg (by linarith [h.hx]) _)).trans ?_
  rw [<- rpow_add (by linarith [h.hx] : 0 < X), show (1/12 : Real) + 1/2 = 7/12 by norm_num]
  exact h.hlen

theorem Room.sieve (h : Room X w N) : w ^ (2 * (depth w + 1) + 20) <= N := by
  have b := h.base
  rw [<- sqrt_eq_rpow] at b
  exact le_trans (le_mul_of_one_le_right (by have := h.hw; positivity) b) h.main

theorem Room.sqrt_le (h : Room X w N) : w ^ 20 * sqrt X <= N := by
  refine le_trans ?_ h.main
  have hw : 1 <= w := by linarith [h.hw]
  gcongr
  omega

theorem Room.pos (h : Room X w N) : 0 < N :=
  (rpow_pos_of_pos (by linarith [h.hx]) _).trans_le h.hlen

end TeraPrimes
