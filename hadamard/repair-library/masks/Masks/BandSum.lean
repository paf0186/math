import Masks.PackScales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! The two orientations of all the bands cost less than half the edges
plus a constant times the area of the central square. -/

namespace Masks
open Finset Filter
noncomputable section
namespace BandSum

theorem weighted (J : Nat) :
    (range J).sum (fun j => ((j : Real) + 24) / 2^(j+1)) <= 25 := by
  have eq : (range J).sum (fun j => ((j : Real) + 24) / 2^(j+1)) +
      ((J : Real) + 25) / 2^J = 25 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, add_assoc]
      convert ih using 2
      push_cast
      rw [pow_succ]
      field_simp
      ring
  exact le_trans (le_add_of_nonneg_right (by positivity)) eq.le

theorem geometric (J : Nat) :
    (range J).sum (fun j => (1 : Real) / 2^(j+1)) <= 1 := by
  have eq : (range J).sum (fun j => (1 : Real) / 2^(j+1)) +
      (1 : Real) / 2^J = 1 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [sum_range_succ, add_assoc]
      convert ih using 2
      rw [pow_succ]
      field_simp
      ring
  exact le_trans (le_add_of_nonneg_right (by positivity)) eq.le

/-- Take the first dyadic enlargement that covers all the ranks. -/
theorem chooseJ {n r : Nat} (hr : 0 < r) (hrn : r <= n) :
    exists J : Nat, n <= bandRadius r J /\ bandRadius r J <= 2 * n := by
  have ex : exists j, n <= bandRadius r j := by
    refine Exists.intro n (le_trans Nat.lt_two_pow_self.le ?_)
    exact Nat.le_mul_of_pos_right _ hr
  let j := Nat.find ex
  refine Exists.intro j (And.intro (Nat.find_spec ex) ?_)
  have hmin : forall i, i < j -> bandRadius r i < n :=
    fun i hi => Nat.lt_of_not_ge (Nat.find_min ex hi)
  generalize j = k at *
  cases k with
  | zero => simpa [bandRadius] using (show r <= 2 * n by omega)
  | succ k =>
    have h := hmin k (by omega)
    unfold bandRadius at *
    rw [pow_succ, mul_right_comm]
    omega

variable {n r J : Nat}

theorem scale_bounds (ht : 0 < maskScale n)
    (hl : 1048576 * maskScale n <= r) (hu : (r : Real) <= 2097152 * maskScale n)
    (j : Nat) :
    1048576 * (2 : Real)^(j+1) <= bandScale n (bandRadius r (j+1)) /\
      4 * bandScale n (bandRadius r (j+1)) <= (2 : Real)^(j+24) := by
  unfold bandScale bandRadius
  push_cast
  constructor
  . field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl (show 0 <= (2 : Real)^(j+1) by positivity)]
  . rw [show j + 24 = (j+1) + 23 by omega, pow_add (2 : Real) (j+1) 23]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 <= (2 : Real)^(j+1) by positivity)]

theorem coefficients (ht : 0 < maskScale n)
    (hl : 1048576 * maskScale n <= r) (hu : (r : Real) <= 2097152 * maskScale n)
    (J : Nat) :
    2 * (range J).sum (fun j => bandCoefficient n (bandRadius r (j+1))) <= 1 / 2 := by
  have hsum : (range J).sum (fun j => bandCoefficient n (bandRadius r (j+1))) <=
      (192 / 1048576 : Real) *
      (range J).sum (fun j => ((j : Real) + 24) / 2^(j+1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    let x := bandScale n (bandRadius r (j+1))
    have hx := scale_bounds ht hl hu j
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hlog : Real.log (4 * x) <= (j : Real) + 24 := by
      apply le_trans (Real.log_le_log (by positivity : 0 < 4*x) hx.2)
      rw [Real.log_pow]
      push_cast
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (2 : Real) by norm_num)
      nlinarith
    change 192 * Real.log (4*x) / x <= _
    calc
      _ <= 192 * ((j : Real) + 24) / (1048576 * 2^(j+1)) := by
        apply le_trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : Real) <= 192)) hx0.le)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hx.1
      _ = _ := by ring
  linarith [weighted J]

theorem remainder (ht : 0 < maskScale n)
    (hl : 1048576 * maskScale n <= r) (hu : (r : Real) <= 2097152 * maskScale n)
    (hJ : (J : Real) * (n : Real)^(7/4 : Real) <= 2 * maskScale n ^ 2) :
    (r : Real)^2 + 2 * (range J).sum (fun j => bandRemainder n (bandRadius r (j+1))) <=
      (2097152^2 + 18 : Real) * maskScale n ^ 2 := by
  have hsum : (range J).sum (fun j => maskScale n ^ 2 /
        bandScale n (bandRadius r (j+1))) <=
      maskScale n ^ 2 * (range J).sum (fun j => (1 : Real) / 2^(j+1)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have hx : (2 : Real)^(j+1) <= bandScale n (bandRadius r (j+1)) :=
      le_trans (by linarith [show 0 < (2 : Real)^(j+1) by positivity])
        (scale_bounds ht hl hu j).1
    rw [<- mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hx
  have hsum' := le_trans hsum (mul_le_mul_of_nonneg_left (geometric J) (sq_nonneg _))
  unfold bandRemainder
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  nlinarith [mul_self_le_mul_self (by positivity) hu]


theorem eventual_growth :
    exists N : Nat, forall n : Nat, N <= n -> 1 < n /\
      1048576 <= Real.log n /\ Real.log n ^ 3 <= (n : Real) ^ (1/4 : Real) := by
  have ht : Tendsto (fun n : Nat => (n : Real)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := (isLittleO_log_rpow_rpow_atTop (3 : Real)
    (show (0 : Real) < 1/4 by norm_num)).bound (c := 1) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1048576, ht.eventually he]
    with n hn hl hp
  refine And.intro hn (And.intro hl ?_)
  have hl0 := Real.log_natCast_nonneg n
  have h3 : Real.log n ^ (3 : Real) = Real.log n ^ (3 : Nat) := by
    simp
  simpa only [h3, Real.norm_of_nonneg (by positivity : 0 <= Real.log n ^ (3 : Nat)),
    Real.norm_of_nonneg (by positivity : 0 <= (n : Real) ^ (1/4 : Real)), one_mul] using hp

theorem error_bound (hn : 1 < n) (hr : maskScale n <= r)
    (hJ : bandRadius r J <= 2 * n) (hp : Real.log n ^ 3 <= (n : Real) ^ (1/4 : Real)) :
    (J : Real) * (n : Real) ^ (7/4 : Real) <= 2 * maskScale n ^ 2 := by
  have hn0 : 0 < (n : Real) := by positivity
  have hl := Real.log_pos (show 1 < (n : Real) by exact_mod_cast hn)
  have hlJ : (J : Real) <= 2 * Real.log n := by
    have h : (J : Real) * maskScale n <= 2 * n := by
      have hj : (J : Real) <= 2^J := by exact_mod_cast (Nat.lt_two_pow_self (n := J)).le
      apply le_trans (mul_le_mul hj hr (by unfold maskScale; positivity) (by positivity))
      unfold bandRadius at hJ
      exact_mod_cast hJ
    unfold maskScale at h
    field_simp at h
    linarith
  have hm : Real.log n ^ 3 * (n : Real)^(7/4 : Real) <= (n : Real)^2 := by
    apply le_trans (mul_le_mul_of_nonneg_right hp (by positivity :
      0 <= (n : Real)^(7/4 : Real)))
    rw [<- Real.rpow_add hn0, show (1/4 : Real) + 7/4 = 2 by norm_num, Real.rpow_two]
  apply le_trans (mul_le_mul_of_nonneg_right hlJ (by positivity :
    0 <= (n : Real)^(7/4 : Real)))
  unfold maskScale
  field_simp
  linarith

end BandSum

open BandSum in
theorem bandSummation : BandSummation := by
  cases eventual_growth
  rename_i N hN
  refine Exists.intro (2097152^2 + 18 : Real) (And.intro (by norm_num) (Exists.intro N ?_))
  intro n hn
  have h := hN n hn
  refine And.intro h.1 ?_
  have hl : 0 < Real.log n := by linarith [h.2.1]
  have hn0 : 0 < (n : Real) := by exact_mod_cast (show 0 < n by linarith [h.1])
  have ht : 1 <= maskScale n := by
    unfold maskScale
    field_simp
    exact Real.log_le_self hn0.le
  have ht0 : 0 < maskScale n := by linarith
  let r := Nat.ceil (1048576 * maskScale n)
  have hr : 1048576 * maskScale n <= r := Nat.le_ceil _
  have hu : (r : Real) <= 2097152 * maskScale n := by
    have hu' : (r : Real) < 1048576 * maskScale n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith
  have hrn : r <= n := by
    apply Nat.ceil_le.mpr
    unfold maskScale
    field_simp
    linarith [h.2.1]
  have hsr : maskScale n <= r := by linarith
  have hr0 : 0 < r := by exact_mod_cast (show 0 < (r : Real) by linarith)
  cases chooseJ hr0 hrn
  rename_i J hJ
  exact Exists.intro r (Exists.intro J (And.intro hsr
    (And.intro hJ.1 (And.intro hJ.2 (And.intro (coefficients ht0 hr hu J)
      (remainder ht0 hr hu (error_bound h.1 hsr hJ.2 h.2.2)))))))

end
end Masks
