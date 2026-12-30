import Masks.PackScales
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace Masks

open Filter
open scoped Topology

noncomputable section

/-- Round down to a power of two. The natural floor introduces no additional
factor in the comparison with the next power of two. -/
private theorem dyadic_below {y : Real} (hy : 1 <= y) :
    exists k : Nat, ((2 ^ k : Nat) : Real) <= y /\ y < 2 * ((2 ^ k : Nat) : Real) := by
  let m := Nat.floor y
  have hm : 0 < m := (Nat.one_le_floor_iff y).2 hy
  refine Exists.intro (Nat.log 2 m) (And.intro ?_ ?_)
  . exact (by exact_mod_cast Nat.pow_log_le_self 2 hm.ne' :
      ((2 ^ Nat.log 2 m : Nat) : Real) <= m).trans (Nat.floor_le (by linarith))
  . have hnext := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    rw [pow_succ] at hnext
    have hstep : m + 1 <= (2 ^ Nat.log 2 m) * 2 := hnext
    have hstep' : (m : Real) + 1 <= 2 * ((2 ^ Nat.log 2 m : Nat) : Real) := by
      rw [mul_comm]
      exact_mod_cast hstep
    exact (Nat.lt_floor_add_one y).trans_le hstep'

private theorem log_size_conditions :
    Filter.Eventually (fun n : Nat => 1 <= Real.log n /\
      16 * Real.log n ^ (4 : Nat) <= n /\ 24 * Real.log (8 * Real.log n) <= Real.log n)
      atTop := by
  have hlog : Tendsto (fun n : Nat => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Filter.Eventually (fun z : Real => 16 * Real.log z ^ (4 : Nat) <= z) atTop := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 4)).bound
      (by norm_num : 0 < (1 / 16 : Real)), eventually_ge_atTop (1 : Real)] with z hz hz1
    have hz' : Real.log z ^ (4 : Nat) <= (1 / 16 : Real) * z := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg hz1) 4),
        abs_of_nonneg (show 0 <= z by linarith), id_eq] using hz
    linarith only [hz']
  have hiter : Filter.Eventually (fun z : Real => Real.log z <= (1 / 192 : Real) * z) atTop := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound (by norm_num : 0 < (1 / 192 : Real)),
      eventually_ge_atTop (1 : Real)] with z hz hz1
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hz1), id_eq,
      abs_of_nonneg (show 0 <= z by linarith)] using hz
  have h8 : Tendsto (fun n : Nat => 8 * Real.log n) atTop atTop :=
    hlog.const_mul_atTop (by norm_num)
  filter_upwards [hlog.eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually hpow,
    h8.eventually hiter] with n hn h4 h24
  exact And.intro hn (And.intro h4 (by linarith only [h24]))

private theorem quarter_dyadic {n k : Nat} (hn : n = 2 ^ k) :
    let a : Nat := 2 ^ (k / 4)
    (a : Real) <= (n : Real) ^ (1 / 4 : Real) /\
      (n : Real) ^ (1 / 4 : Real) <= 2 * (a : Real) := by
  let a : Nat := 2 ^ (k / 4)
  change (a : Real) <= (n : Real) ^ (1 / 4 : Real) /\
    (n : Real) ^ (1 / 4 : Real) <= 2 * (a : Real)
  have ha : (a : Real) = (2 : Real) ^ ((k / 4 : Nat) : Real) := by
    simp [a, Real.rpow_natCast]
  have hn' : (n : Real) ^ (1 / 4 : Real) = (2 : Real) ^ ((k : Real) / 4) := by
    rw [hn, Nat.cast_pow, Nat.cast_two, <- Real.rpow_natCast_mul (by norm_num : 0 <= (2 : Real))]
    congr 1
    ring
  have h2a : 2 * (a : Real) = (2 : Real) ^ (((k / 4 : Nat) : Real) + 1) := by
    rw [ha, Real.rpow_add (by norm_num : 0 < (2 : Real)), Real.rpow_one, mul_comm]
  have hkLow : (k / 4 : Nat) * 4 <= k := Nat.div_mul_le_self _ _
  have hkHigh : k < (k / 4 + 1) * 4 := by omega
  have hkLow' : ((k / 4 : Nat) : Real) * 4 <= k := by exact_mod_cast hkLow
  have hkHigh' : (k : Real) < (((k / 4 : Nat) : Real) + 1) * 4 := by exact_mod_cast hkHigh
  constructor
  . rw [ha, hn']
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hkLow'])
  . rw [hn', h2a]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hkHigh'])

/-- The dyadic parameters work uniformly, including the last padded band.
The only limiting inequalities used here are the two logarithm bounds in
`log_size_conditions`. -/
theorem bandChoices : BandChoices := by
  obtain hex := eventually_atTop.mp log_size_conditions
  let N := hex.choose
  refine Exists.intro N ?_
  intro n hnN hn hp R p hx hR hpmin hpmax
  let L := Real.log (n : Real)
  let x := bandScale n R
  let D := Real.log (4 / p)
  let y := L / (8 * D)
  have hlim := hex.choose_spec n hnN
  have hL : 1 <= L := hlim.1
  have h4 : 16 * L ^ (4 : Nat) <= n := hlim.2.1
  have h24 : 24 * Real.log (8 * L) <= L := hlim.2.2
  have hLpos : 0 < L := by linarith only [hL]
  have hnReal : (1 : Real) <= n := by exact_mod_cast hn.le
  have hnpos : (0 : Real) < n := by linarith only [hnReal]
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hg : (R : Real) = x * ((n : Real) / L) := by
    change (R : Real) = (R : Real) / ((n : Real) / L) * ((n : Real) / L)
    field_simp [hLpos.ne', hnpos.ne']
  have hxn : x * (n : Real) = R * L := by rw [hg]; field_simp
  have hRpos : (0 : Real) < R := by rw [hg]; positivity
  have hxmax : x <= 2 * L := by
    have hh : (R : Real) <= 2 * n := by exact_mod_cast hR
    have hh' := mul_le_mul_of_nonneg_right hh hLpos.le
    exact (le_of_mul_le_mul_right (by linarith only [hxn, hh'] :
      x * (n : Real) <= (2 * L) * n) hnpos)
  have hpmin' : (1 / x) ^ (3 : Nat) <= p := hpmin
  have hppos : 0 < p := lt_of_lt_of_le (by positivity) hpmin'
  have hDlow : (3 / 4 : Real) <= D := by
    have h4p : (4 : Real) <= 4 / p := by
      field_simp [hppos]
      linarith only [hpmax]
    refine le_trans ?_ (Real.log_le_log (by norm_num) h4p)
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : Real) < 4)
    norm_num at h
    exact h
  have hDpos : 0 < D := by linarith only [hDlow]
  have hDhigh : D <= 3 * Real.log (4 * x) := by
    have hx3p : (1 : Real) <= x ^ (3 : Nat) * p := by
      have hh := mul_le_mul_of_nonneg_right hpmin' (pow_nonneg hxpos.le 3)
      rw [show (1 / x) ^ (3 : Nat) * x ^ (3 : Nat) = 1 by field_simp] at hh
      simpa only [mul_comm] using hh
    have h4p : (4 : Real) / p <= (4 * x) ^ (3 : Nat) := by
      field_simp [hppos]
      have h := mul_le_mul_of_nonneg_left hx3p (by norm_num : (0 : Real) <= 64)
      nlinarith only [h]
    have h := Real.log_le_log (show 0 < (4 : Real) / p by positivity) h4p
    simpa only [D, Real.log_pow, Nat.cast_ofNat] using h
  have hymin : 1 <= y := by
    unfold y
    field_simp [hDpos]
    have hh : Real.log (4 * x) <= Real.log (8 * L) :=
      Real.log_le_log (by positivity) (by linarith only [hxmax])
    linarith only [h24, hDhigh, hh]
  have hymax : y <= L := by
    unfold y
    field_simp [hDpos]
    nlinarith only [hDlow, hL]
  obtain hround := dyadic_below hymin
  let B := hround.choose
  let b : Nat := 2 ^ B
  have hbY : (b : Real) <= y := hround.choose_spec.1
  have hYb : y < 2 * (b : Real) := hround.choose_spec.2
  have hb : 0 < b := by dsimp [b]; positivity
  have hb0 : (0 : Real) < b := by exact_mod_cast hb
  have hroom : (b : Real) <= p * R / 4 := calc
    _ <= L := hbY.trans hymax
    _ <= (n : Real) / (16 * L ^ (3 : Nat)) :=
      by field_simp [hLpos]; nlinarith only [h4]
    _ <= (n : Real) / (4 * x ^ (2 : Nat) * L) := by
      refine div_le_div_of_nonneg_left hnpos.le (by positivity) ?_
      have hh : x ^ (2 : Nat) <= (2 * L) ^ (2 : Nat) := by gcongr
      nlinarith only [mul_le_mul_of_nonneg_right hh hLpos.le]
    _ = (1 / x) ^ (3 : Nat) * R / 4 := by rw [hg]; field_simp
    _ <= _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpmin' hRpos.le) (by norm_num)
  have hkn : exists k : Nat, n = 2 ^ k := hp
  let k := hkn.choose
  have hn2 : n = 2 ^ k := hkn.choose_spec
  let A := k / 4
  let a : Nat := 2 ^ A
  have ha : 0 < a := by dsimp [a]; positivity
  have ha0 : (0 : Real) < a := by exact_mod_cast ha
  have haQuarter : (a : Real) <= (n : Real) ^ (1 / 4 : Real) := (quarter_dyadic hn2).1
  have hQuartera : (n : Real) ^ (1 / 4 : Real) <= 2 * (a : Real) := (quarter_dyadic hn2).2
  have hLQuarter : L <= (n : Real) ^ (1 / 4 : Real) := by
    have hh : L ^ (4 : Nat) <= (n : Real) := by
      nlinarith only [h4, pow_nonneg hLpos.le 4]
    have h := Real.rpow_le_rpow (pow_nonneg hLpos.le 4) hh (by norm_num : (0 : Real) <= 1 / 4)
    rw [<- Real.rpow_natCast_mul hLpos.le] at h
    norm_num at h
    exact h
  have hab : a * b <= n := by
    have hh : (a : Real) * b <= n := calc
      _ <= (n : Real) ^ (1 / 4 : Real) * (n : Real) ^ (1 / 4 : Real) :=
        mul_le_mul haQuarter ((hbY.trans hymax).trans hLQuarter) hb0.le (by positivity)
      _ = (n : Real) ^ (1 / 2 : Real) := by rw [<- Real.rpow_add hnpos]; congr 1; norm_num
      _ <= n := by
        simpa using Real.rpow_le_rpow_of_exponent_le hnReal (by norm_num : (1 / 2 : Real) <= 1)
    exact_mod_cast hh
  have hAB : A + B <= k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    rw [pow_add, <- hn2]
    exact hab
  let l : Nat := 2 ^ (k - (A + B))
  have hlab : l * a * b = n := by
    rw [hn2]
    change 2 ^ (k - (A + B)) * 2 ^ A * 2 ^ B = 2 ^ k
    rw [mul_assoc, <- pow_add, <- pow_add, Nat.sub_add_cancel hAB]
  have hbD : (b : Real) * (8 * D) <= L := by
    change (b : Real) <= L / (8 * D) at hbY
    field_simp [hDpos] at hbY
    linarith only [hbY]
  have h16 : L < 2 * (b : Real) * (8 * D) := by
    change L / (8 * D) < 2 * (b : Real) at hYb
    field_simp [hDpos] at hYb
    linarith only [hYb]
  have hcomm : (n : Real) ^ (-1 / 8 : Real) <= (p / 4) ^ b := by
    rw [<- Real.rpow_natCast, Real.rpow_def_of_pos hnpos, Real.rpow_def_of_pos (by positivity)]
    apply Real.exp_le_exp.2
    have hlog : Real.log (p / 4) = -D := by
      change Real.log (p / 4) = -Real.log (4 / p)
      rw [show p / 4 = 1 / (4 / p) by field_simp, one_div, Real.log_inv]
    rw [hlog]
    change L * (-1 / 8 : Real) <= -D * b
    linarith only [hbD]
  have hRquarter : (n : Real) ^ (3 / 4 : Real) <= R := calc
    _ = (n : Real) ^ (1 : Real) / (n : Real) ^ (1 / 4 : Real) := by
      rw [<- Real.rpow_sub hnpos]; congr 1; norm_num
    _ <= (n : Real) / L := by rw [Real.rpow_one]; exact div_le_div_of_nonneg_left hnpos.le hLpos hLQuarter
    _ <= R := by
      rw [hg]
      exact le_mul_of_one_le_left (by positivity) hx
  have hsize : (a : Real) <= R * (p / 4) ^ b := calc
    _ <= (n : Real) ^ (1 / 4 : Real) := haQuarter
    _ <= (n : Real) ^ (5 / 8 : Real) :=
      Real.rpow_le_rpow_of_exponent_le hnReal (by norm_num)
    _ = (n : Real) ^ (3 / 4 : Real) * (n : Real) ^ (-1 / 8 : Real) := by
      rw [<- Real.rpow_add hnpos]; congr 1; norm_num
    _ <= _ := mul_le_mul hRquarter hcomm (by positivity) hRpos.le
  have hcoef : 4 * (n : Real) / (b * R) <= bandCoefficient n R := calc
    _ = 4 * L / (b * x) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      linear_combination (4 * (b : Real)) * hxn
    _ = (4 * L / b) / x := by ring
    _ <= 64 * D / x := div_le_div_of_nonneg_right
      (by field_simp [hb0]; linarith only [h16]) hxpos.le
    _ <= _ := div_le_div_of_nonneg_right (by linarith only [hDhigh]) hxpos.le
  have hcol : 2 * (n : Real) ^ (2 : Nat) / a <= 4 * (n : Real) ^ (7 / 4 : Real) := by
    field_simp [ha0]
    rw [show (n : Real) ^ (2 : Nat) =
        (n : Real) ^ (7 / 4 : Real) * (n : Real) ^ (1 / 4 : Real) by
      rw [<- Real.rpow_add hnpos, <- Real.rpow_natCast]
      congr 1
      norm_num]
    linear_combination 2 * (n : Real) ^ (7 / 4 : Real) * hQuartera
  refine Exists.intro l (Exists.intro a (Exists.intro b ?_))
  exact And.intro (Exists.intro (k - (A + B)) rfl) (And.intro (Exists.intro A rfl)
    (And.intro (Exists.intro B rfl) (And.intro hlab (And.intro hroom (And.intro hsize (And.intro hcoef hcol))))))

end
end Masks
