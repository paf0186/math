import Completions.KlineParameters
import Completions.TailBounds
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Filter Matrix TailBounds

/-- The fractional target norm in Section 4 of the completion paper,
with the action and Gram multiplicity of one Kline direction. -/
theorem mode_target_norm {h s : Nat} (P : Matrix (Fin h) (Fin s) Int)
    (T : Matrix (Fin h) (Fin h) Int) {m : Int} (hm : 0 < m) (hs : 0 < s)
    (hp : P * P.transpose = (s : Int) *s (1 : Matrix (Fin h) (Fin h) Int)) (ht : T * T.transpose = m *s (1 : Matrix (Fin h) (Fin h) Int))
    (a : Fin h -> Int) :
    let Pr : Matrix (Fin h) (Fin s) Real := P.map Int.cast
    let v : Fin h -> Real := fun i => (-(2 * T.mulVec a i) : Int)
    normSq (tailLift Pr (s : Real) v) = (4 * (m : Real) * (sqn a : Real)) / (s : Real) := by
  let Pr : Matrix (Fin h) (Fin s) Real := P.map Int.cast
  let v : Fin h -> Real := fun i => (-(2 * T.mulVec a i) : Int)
  change normSq (tailLift Pr (s : Real) v) = _
  have hp' : Pr * Pr.transpose = (s : Real) *s (1 : Matrix (Fin h) (Fin h) Real) := by
    ext i j
    change (Finset.univ.sum fun k => (P i k : Real) * (P j k : Real)) = _
    have he := congrArg (fun M : Matrix (Fin h) (Fin h) Int => M i j) hp
    by_cases hij : i = j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, hij, ite_true, ite_false] at he <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hij, ite_true, ite_false] <;>
      exact_mod_cast he
  have hs' : (s : Real) <> 0 := by exact_mod_cast hs.ne'
  rw [tailLift_norm_div Pr hs' hp']
  congr 1
  have hneg (i : Fin h) : v i * v i = ((2 * T.mulVec a i * (2 * T.mulVec a i) : Int) : Real) := by
    simp [v]
  simp only [normSq, dotProduct, hneg, <- Int.cast_sum]
  exact_mod_cast twice_norm hm ht a

/-- The eigenvalue divided by the width when the excess width is z and
N = w/(t+2). -/
theorem width_ratio_identity {w t N z : Real} (hs : N + z <> 0)
    (hN : w = (t + 2) * N) :
    (w - t * (N + z)) / (N + z) = 2 - (t + 2) * z / (N + z) := by
  rw [hN]
  field_simp
  ring

/-- Write x = 1/t and a = 4 z/Delta. This form of the width ratio
has an ordinary continuous limit at x = 0. -/
noncomputable def modeRatio (x a : Real) : Real :=
  2 - a * (1 + 2 * x)^2 / (4 * (1 + a * x * (1 + 2 * x) / 4))

theorem width_ratio_normalized {w t N delta z : Real}
    (ht : 0 < t) (hN : 0 < N) (hz : 0 <= z)
    (hc : w = (t + 2) * N) (hd : delta = w / t^2) :
    (w - t * (N + z)) / (N + z) = modeRatio (1 / t) (4 * z / delta) := by
  have hw : 0 < w := by rw [hc]; positivity
  have hs : N + z <> 0 := ne_of_gt (by positivity)
  have hdelta : 0 < delta := by rw [hd]; positivity
  have hinner : (1 + (4 * z / delta) * (1 / t) * (1 + 2 * (1 / t)) / 4) <> 0 :=
    ne_of_gt (by positivity)
  rw [width_ratio_identity hs hc, modeRatio]
  field_simp
  rw [hd, hc]
  field_simp

/-- The width ratio tends to 7/4 when t grows and z/(Delta/4) tends to one.
For support h/2, the fractional target norm divided by the width tends
to 7/8 when h/s tends to one. -/
theorem mode_ratio_limits {I : Type} {F : Filter I} {t a hOverS : I -> Real}
    (ht : Tendsto t F atTop) (ha : Tendsto a F (nhds 1))
    (hh : Tendsto hOverS F (nhds 1)) :
    Tendsto (fun i => modeRatio (1 / t i) (a i)) F (nhds (7 / 4)) /\
    Tendsto (fun i => modeRatio (1 / t i) (a i) * (hOverS i / 2)) F (nhds (7 / 8)) := by
  have hx : Tendsto (fun i => 1 / t i) F (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hc : Tendsto (fun i => 1 + 2 * (1 / t i)) F (nhds (1 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hx)
  have hn := ha.mul (hc.pow 2)
  have hd : Tendsto (fun i => 4 * (1 + a i * (1 / t i) * (1 + 2 * (1 / t i)) / 4))
      F (nhds (4 * (1 + 1 * 0 * (1 + 2 * 0) / 4))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add (((ha.mul hx).mul hc).div_const 4))
  have hd' : Tendsto (fun i => 4 * (1 + a i * (1 / t i) * (1 + 2 * (1 / t i)) / 4))
      F (nhds 4) := by simpa using hd
  have hn' : Tendsto (fun i => a i * (1 + 2 * (1 / t i)) ^ 2) F (nhds 1) := by
    simpa using hn
  have hr : Tendsto (fun i => modeRatio (1 / t i) (a i)) F (nhds (7 / 4)) := by
    have he : Tendsto (fun i => modeRatio (1 / t i) (a i)) F (nhds (2 - 1 / 4)) :=
      tendsto_const_nhds.sub (hn'.div hd' (by norm_num))
    convert he using 1 <;> norm_num
  refine ctor[hr, ?_]
  convert hr.mul (hh.div_const 2) using 1 <;> norm_num

/-- The surplus comparison in Section 4 of the completion paper. The
second width was chosen in the upper half of its window. -/
theorem surplus_window_scale {w t h s u N delta : Real}
    (ht : 16 <= t) (hN : 0 < N) (hw : w = t * h + (s + u))
    (hc : w = (t + 2) * N) (hd : delta * t^2 = w)
    (hs : N <= s) (hu : N + delta / 8 <= u)
    (hs' : s <= N + delta / 4) (hu' : u <= N + delta / 4) :
    let r := s + u - 2*h
    let L := t*h
    max (s-h) (u-h) <= r /\
      (r * t^2) * 8 >= w /\
      64 * t^2 * (r * (L^2 - 2 * (t * r) * L)) >= w^3 := by
  dsimp only
  have ht0 : 0 < t := by linarith
  have hw0 : 0 < w := by rw [hc]; positivity
  have hdelta : 0 <= delta := nonneg_of_mul_nonneg_left (by rw [hd]; exact hw0.le) (sq_pos_of_pos ht0)
  have hu0 : N <= u := by linarith
  cases
    width_estimates (show 4 <= t by linarith) hN.le hw hc hd hs hu0 hs' hu'
  rename_i hhlo rest
  cases rest
  rename_i hhhi rest
  cases rest
  rename_i hl rest
  cases rest
  rename_i hr rest
  cases rest
  rename_i unused107 rest
  cases rest
  rename_i unused107 rest
  cases rest
  rename_i hdel hrest
  have hh0 : 0 < h := by linarith
  have hrl : delta / 8 <= s + u - 2 * h := by linarith
  have hcap : 4 * delta <= h := by
    have htd : 8 * delta * t <= 9 * N := by
      apply le_of_mul_le_mul_right _ ht0
      nlinarith only [hd, hc, mul_le_mul_of_nonneg_right (show 8 * (t + 2) <= 9 * t by linarith) hN.le]
    have h64d : 128 * delta <= 9 * N := by
      nlinarith only [htd, mul_le_mul_of_nonneg_right ht hdelta]
    linarith
  have hrr : 0 <= s + u - 2 * h := by linarith only [hdelta, hrl]
  have hth : 0 <= t*h := by positivity
  have htw : w <= 2 * (t * h) := by
    have := mul_le_mul_of_nonneg_right (show 3 <= t by linarith) hh0.le
    nlinarith only [hw, hrest, this]
  have hscale : w <= 8 * ((s + u - 2 * h) * t^2) := by
    nlinarith only [hd, mul_le_mul_of_nonneg_right hrl (sq_nonneg t)]
  have hsquare := square_mono hw0.le htw
  have hcost : (t*h)^2 <= 2 * ((t*h)^2 - 2 * (t * (s + u - 2*h)) * (t*h)) := by
    have hr4 : 4 * (s + u - 2 * h) <= h := by linarith only [hdel, hcap]
    nlinarith only [mul_le_mul_of_nonneg_right hr4 (show 0 <= t * (t*h) by positivity)]
  refine ctor[max_le (by linarith) (by linarith), by nlinarith only [hscale], ?_]
  have h1 := mul_le_mul_of_nonneg_left hsquare hw0.le
  have h2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg (t*h))
  have h3 := mul_le_mul_of_nonneg_left hcost (show 0 <= t^2 * (s + u - 2*h) by positivity)
  nlinarith only [h1, h2, h3]

/-- The small relative surplus and the ratio h/s used in the tail limits. -/
theorem relative_width_estimates {w t h s u N delta : Real}
    (ht : 4 <= t) (hN : 0 < N) (hw : w = t * h + (s + u))
    (hc : w = (t + 2) * N) (hd : delta * t^2 = w)
    (hs : N <= s) (hu : N <= u) (hs' : s <= N + delta / 4) (hu' : u <= N + delta / 4) :
    t * (s + u - 2 * h) <= 2*h /\
      1 - 1 / t <= h / s /\ h / s <= 1 := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := hN.trans_le hs
  cases
    width_estimates ht hN.le hw hc hd hs hu hs' hu'
  rename_i hhlo rest
  cases rest
  rename_i hhhi rest
  cases rest
  rename_i unused144 rest
  cases rest
  rename_i unused144 rest
  cases rest
  rename_i unused144 rest
  cases rest
  rename_i unused144 rest
  cases rest
  rename_i hsurplus rest144
  have hdelta : 0 <= delta := by linarith only [hs, hs']
  have htd : 2 * delta * t <= 3 * N := by
    apply le_of_mul_le_mul_right _ ht0
    nlinarith only [hd, hc, mul_le_mul_of_nonneg_right (show 2 * (t + 2) <= 3*t by linarith) hN.le]
  have hdeltaN : 8 * delta <= 3 * N := by
    nlinarith only [htd, mul_le_mul_of_nonneg_right ht hdelta]
  have hgap : t * (s - h) <= s := by
    have hh : t*(N-h) = s + u - 2*N := by nlinarith only [hw, hc]
    have hsz := mul_le_mul_of_nonneg_left hs' ht0.le
    nlinarith only [hh, hsz, hs, hs', hu', htd, hdeltaN]
  refine ctor[?_, ?_, (div_le_one hs0).2 (hhhi.trans hs)]
  next =>
    nlinarith only [mul_le_mul_of_nonneg_left hsurplus ht0.le, htd, hhlo, hN]
  next =>
    have he : (s - h) / s <= 1 / t := by
      apply (subscriptZero[div_le_div_iff] hs0 ht0).2
      simpa only [one_mul, mul_comm t] using hgap
    rw [sub_div, div_self hs0.ne'] at he
    linarith only [he]

/-- Specialize both limits to the width window. The second limit is
the target norm divided by its tail width when the squared support is h/2. -/
theorem width_window_limits {I : Type} {F : Filter I}
    {w t h s u N delta : I -> Real} (ht : Tendsto t F atTop)
    (hnear : Tendsto (fun i => (s i - N i) / (delta i / 4)) F (nhds 1))
    (hwindow : Filter.Eventually (fun i => 4 <= t i /\ 0 < N i /\
      w i = t i * h i + (s i + u i) /\ w i = (t i + 2) * N i /\ delta i = w i / (t i)^2 /\
      N i <= s i /\ N i <= u i /\ s i <= N i + delta i / 4 /\ u i <= N i + delta i / 4) F) :
    Tendsto (fun i => (w i - t i * s i) / s i) F (nhds (7 / 4)) /\
      Tendsto (fun i => ((w i - t i * s i) * (h i / 2) / s i) / s i) F (nhds (7 / 8)) := by
  have hn : Filter.Eventually (fun i => 1 - 1 / t i <= h i / s i /\ h i / s i <= 1) F := by
    filter_upwards [hwindow] with i hi
    cases hi
    rename_i ht4 rest
    cases rest
    rename_i hN rest
    cases rest
    rename_i hw rest
    cases rest
    rename_i hc rest
    cases rest
    rename_i hd rest
    cases rest
    rename_i hs rest
    cases rest
    rename_i hu rest
    cases rest
    rename_i hs' hu'
    have hD : delta i * (t i)^2 = w i := by rw [hd]; field_simp
    exact (relative_width_estimates ht4 hN hw hc hD hs hu hs' hu').2
  have hzero : Tendsto (fun i => 1 / t i) F (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have hlo : Tendsto (fun i => 1 - 1 / t i) F (nhds (1 : Real)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have hh : Tendsto (fun i => h i / s i) F (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
      (hn.mono fun i hi => hi.1) (hn.mono fun i hi => hi.2)
  have hnorm (i : I) : (s i - N i) / (delta i / 4) = 4 * (s i - N i) / delta i := by
    rw [div_div_eq_mul_div]
    ring
  simp_rw [hnorm] at hnear
  cases mode_ratio_limits ht hnear hh
  rename_i h1 h2
  have hEq : (fun i => (w i - t i * s i) / s i) =eventually[F]
      (fun i => modeRatio (1 / t i) (4 * (s i - N i) / delta i)) := by
    filter_upwards [hwindow] with i hi
    cases hi
    rename_i ht4 rest
    cases rest
    rename_i hN rest
    cases rest
    rename_i unused194 rest
    cases rest
    rename_i hc rest
    cases rest
    rename_i hd rest
    cases rest
    rename_i hs rest194
    have he := width_ratio_normalized (show 0 < t i by linarith) hN (sub_nonneg.mpr hs) hc hd
    rwa [show N i + (s i - N i) = s i by ring] at he
  refine ctor[h1.congr' hEq.symm, h2.congr' ?_]
  filter_upwards [hEq] with i hi
  change modeRatio (1 / t i) (4 * (s i - N i) / delta i) * (h i / s i / 2) =
    ((w i - t i * s i) * (h i / 2) / s i) / s i
  rw [<- hi]
  ring

end Completions
