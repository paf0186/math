import Completions.Kolpakov
import ButsonTowers.ShortIntervalOrders
import ButsonTowers.ShortIntervalLogGrowth
import Young.Three.Top
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Filter Matrix
open ButsonTowers (HadamardExists)
open ButsonTowers.ShortIntervalBound
open ButsonTowers.ShortIntervalLengths

theorem real_hadamard_of_rational {n : Nat} (h : HadamardExists n) : Young.H n := by
  cases h
  rename_i A rest
  cases rest
  rename_i hn rest
  cases rest
  rename_i hs hA
  let R : Matrix (Fin n) (Fin n) Real := A.map Rat.cast
  refine ctor[R, Matrix.IsHadamard.of_mul_conjTranspose ?_ ?_ ?_]
  next =>
    intro i j
    rcases hs i j with he | he <;> simp [R, he, Unitary.mem_iff]
  next =>
    ext i j
    have he := congrFun (congrFun hA i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, Fintype.card_fin, smul_eq_mul] at he
    simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
      star_trivial, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
    by_cases hij : i = j <;>
      simp only [hij, ite_true, ite_false] at he <;>
      simp only [hij, ite_true, ite_false] <;>
      exact_mod_cast he
  next =>
    apply IsRegular.of_ne_zero
    simpa using hn.ne'

theorem hadamard_mul {m n : Nat} (hm : Young.H m) (hn : Young.H n) :
    Young.H (m * n) := by
  cases hm
  rename_i A hA
  cases hn
  rename_i B hB
  let e : Fin (m * n) equiv Fin m >< Fin n := finProdFinEquiv.symm
  exact ctor[(A.kronecker B).submatrix e e, (Matrix.isHadamard_submatrix_equiv_iff e e).2 (hA.kronecker hB)]

/-- The Walsh matrices are the iterated tensors of the order two matrix. -/
theorem walsh_order (k : Nat) : Young.H (2 ^ k) :=
  real_hadamard_of_rational (ButsonTowers.ShortIntervals.walsh k)

/-- Kolpakov 2612.00445v3, Corollary 2, the binary-logarithm formulation. -/
theorem kolpakov_corollary_two :
    (Exists fun C : Nat => Filter.Eventually (fun x : Real => Exists fun h : Nat =>
      Young.H h /\ 0 < (h : Real) - x /\ (h : Real) - x <= (2 : Real) ^ (C * 3 ^ logStar x)) atTop) /\
    (forall r : Nat, 1 <= r -> forall eps : Real, 0 < eps ->
      Filter.Eventually (fun x : Real => Exists fun h : Nat =>
        Young.H h /\ 0 < (h : Real) - x /\ (h : Real) - x <= ((Real.logb 2)^[r] x) ^ eps) atTop) := by
  cases hadamard_orders_in_short_intervals Young.threeLogSmooth
  rename_i C hC
  have gap : Filter.Eventually (fun x : Real => Exists fun h : Nat =>
      Young.H h /\ 0 < (h : Real) - x /\ (h : Real) - x <= (2 : Real) ^ (C * 3 ^ logStar x)) atTop := by
    filter_upwards [eventually_ge_atTop (0 : Real)] with x hx
    cases hC x hx
    rename_i h rest
    cases rest
    rename_i hh rest
    cases rest
    rename_i hlo hup
    exact ctor[h, real_hadamard_of_rational hh, by linarith, by linarith]
  refine ctor[ctor[C, gap], ?_]
  intro r _ eps heps
  cases exists_nat_gt (1 / eps)
  rename_i p hp
  have hpone : 1 <= (p : Real) * eps := by
    have := (subscriptZero[div_lt_iff] heps).1 hp
    linarith
  filter_upwards [gap, eventually_gap_pow_le_iterated_log C p r] with x hx hpow
  cases hx
  rename_i h rest
  cases rest
  rename_i hh rest
  cases rest
  rename_i hlo hup
  set g : Real := 2 ^ (C * 3 ^ logStar x)
  have hg : 1 <= g := subscriptZero[one_le_pow] (by norm_num)
  have hlog : g <= ((Real.logb 2)^[r] x) ^ eps := by
    calc
      g = g ^ (1 : Real) := (Real.rpow_one _).symm
      _ <= g ^ ((p : Real) * eps) := Real.rpow_le_rpow_of_exponent_le hg hpone
      _ = (g ^ p) ^ eps := by rw [Real.rpow_mul (by positivity : 0 <= g), Real.rpow_natCast]
      _ <= _ := Real.rpow_le_rpow (by positivity) hpow heps.le
  exact ctor[h, hh, hlo, hup.trans hlog]

theorem kolpakov_proved : Kolpakov := by
  intro eps heps
  have hgap := kolpakov_corollary_two.2 1 le_rfl (eps / 2) (by positivity)
  have hcast := (tendsto_natCast_atTop_atTop (R := Real))
  have hlog := (Real.tendsto_log_atTop.comp hcast).eventually
    (eventually_ge_atTop (1 / Real.log 2))
  filter_upwards [hcast.eventually hgap, hlog, eventually_gt_atTop (1 : Nat)] with n hn hl hn1
  simp only [Function.iterate_one] at hn
  cases hn
  rename_i h rest
  cases rest
  rename_i hh rest
  cases rest
  rename_i hd hbound
  have hn' : n < h := by exact_mod_cast (sub_pos.mp hd)
  cases Nat.exists_eq_add_of_le hn'.le
  rename_i d he
  have hlo : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have hb : Real.logb 2 n <= (Real.log n) ^ (2 : Nat) := by
    rw [Real.logb, subscriptZero[div_le_iff] (Real.log_pos (by norm_num : (1 : Real) < 2))]
    change 1 / Real.log 2 <= Real.log n at hl
    have hmul := (subscriptZero[div_le_iff] (Real.log_pos (by norm_num : (1 : Real) < 2))).1 hl
    nlinarith [mul_le_mul_of_nonneg_left hmul hlo.le]
  have hlog_bound := Real.rpow_le_rpow
    (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1.le)) hb (by positivity : 0 <= eps / 2)
  rw [<- Real.rpow_natCast, <- Real.rpow_mul hlo.le] at hlog_bound
  rw [show ((2 : Nat) : Real) * (eps / 2) = eps by ring] at hlog_bound
  refine ctor[d, by omega, ?_, by simpa only [he] using hh]
  rw [he, Nat.cast_add, add_sub_cancel_left] at hbound
  exact hbound.trans hlog_bound

end Completions
