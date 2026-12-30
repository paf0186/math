import PrimeOrders.Primes.Nonempty
import PrimeOrders.Primes.MomentTuples
import Eight.Young91Estimate
import Mathlib.Analysis.MeanInequalities

/- The higher moment in the proof under (NE). The kernel is the one
   from Young 2612.10047, Lemma 9.1, on the cycle of length 8*s.h. -/
open Finset ZMod
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes
open Removal

namespace Moment

variable {m : Nat} [NeZero m] {k N : Nat} {s : Stage}

/-- Constants for a real component and a whole Fourier coefficient. -/
def componentConstant (k : Nat) : Real :=
  2^(6*k) + 2^(3*k) * (k : Real)^(2*k)

def frequencyConstant (k : Nat) : Real :=
  2^(k-1) * (componentConstant k + componentConstant k)

theorem frequencyConstant_pos (k : Nat) : 0 < frequencyConstant k := by
  unfold frequencyConstant componentConstant
  positivity

/-- The total error from the unfinished periods is bounded by a
    constant times B, since q*h*y^(4*k) <= y^(4*k+2). -/
theorem moment_cost {y q h B M : Real} (y1 : 1 <= y) (q0 : 0 <= q)
    (qy : q <= y) (hp : 0 < h) (hy : h <= y) (bp : 0 <= B)
    (room : y^(4*k+2) <= B*h) (mp : 0 <= M) (my : M <= 2*y) :
    M^(2*k) * (2^(2*k) * q * (2*y)^(2*k)) +
      (M^k * (k : Real)^(2*k)) * (B * 2^(2*k)) <= componentConstant k * B * y^k := by
  have yp : 0 < y := by linarith
  have small : q*y^(4*k) <= B := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ <= y*y^(4*k)*y := by gcongr
      _ = y^(4*k+2) := by ring
      _ <= _ := room
  have yk : 1 <= y^k := by
    simpa only [pow_zero] using (show y^0 <= y^k by gcongr; omega)
  have le : q*y^(4*k) <= B*y^k := small.trans (le_mul_of_one_le_right bp yk)
  calc
    _ <= (2*y)^(2*k) * (2^(2*k) * q * (2*y)^(2*k)) +
        ((2*y)^k * (k : Real)^(2*k)) * (B * 2^(2*k)) := by gcongr
    _ = 2^(6*k) * (q*y^(4*k)) + 2^(3*k) * (k : Real)^(2*k) * B * y^k := by ring
    _ <= 2^(6*k) * (B*y^k) + 2^(3*k) * (k : Real)^(2*k) * B * y^k := by gcongr
    _ = _ := by unfold componentConstant; ring

theorem component_moment (kp : 0 < k) (r : Sized N s) (large : 2 <= Real.log N)
    (long : Real.log N <= s.h) (room : s.Y^(4*k+2) <= N) (mm : m = 8*s.h)
    (v : ZMod m -> Real) (unit : forall j, abs (v j) <= 1) :
    (range (blocks N s.h)).sum (fun t =>
      ((extras s).sum fun e => wave s.q s.h v e t)^(2*k)) <=
      componentConstant k * blocks N s.h * s.Y^k := by
  have qp : 0 < s.q := r.dy.elim fun i eq => by rw [eq]; positivity
  have hp := r.hp
  have hy := r.lower
  have y1 : 1 <= s.Y := by linarith
  have yp : 0 < s.Y := by linarith
  have qy : (s.q : Real) <= s.Y := by linarith [r.small]
  have b (e : Nat) (he : Membership.mem (extras s) e) := extra_bounds yp he
  have pr (e : Nat) (he : Membership.mem (extras s) e) := (b e he).2.2
  have em (e : Nat) (he : Membership.mem (extras s) e) : m < e := by
    rw [mm]
    have lt : (8 : Real)*s.h < e := by linarith only [hy, (b e he).1, y1]
    exact_mod_cast lt
  have cop (e : Nat) (he : Membership.mem (extras s) e) : e.Coprime s.q := by
    have lt : s.q < e := Nat.cast_lt.mp (qy.trans_lt (b e he).1)
    exact (pr e he).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt qp lt)
  have h := wave_centered qp hp (by omega : s.h <= m) pr em cop v unit
  have size : s.h <= N := by have := r.short; nlinarith
  refine (centered_moment kp h (fun e he => (b e he).2.1) _).trans ?_
  exact moment_cost y1 (Nat.cast_nonneg _) qy (Nat.cast_pos.mpr hp)
    (by linarith) (Nat.cast_nonneg _) (room.trans (block_bounds hp size).1)
    (Nat.cast_nonneg _) (extras_card yp)

theorem component_eq (q h t : Nat) (E : Finset Nat) (v : ZMod m -> Real) :
    univ.sum (fun j => v j * mask q (h*t+j.val) (E.sum fun e => spike e (h*t+j.val))) =
      E.sum (fun e => wave q h v e t) := by
  unfold wave
  rw [sum_comm (s := E)]
  apply sum_congr rfl
  intro j _
  by_cases hit : Dvd.dvd q (h*t+j.val) <;> simp [mask, hit, mul_sum]

theorem norm_pow (z : Complex) (k : Nat) :
    Norm.norm z ^ (2*k) <= 2^(k-1) * (z.re^(2*k) + z.im^(2*k)) := by
  rw [pow_mul, Complex.sq_norm, Complex.normSq_apply, <- sq, <- sq, pow_mul, pow_mul]
  exact add_pow_le (sq_nonneg _) (sq_nonneg _) k

/-- Bound at a fixed frequency, before taking the maximum. -/
theorem frequency_moment (kp : 0 < k) (r : Sized N s) (large : 2 <= Real.log N)
    (long : Real.log N <= s.h) (room : s.Y^(4*k+2) <= N) (mm : m = 8*s.h)
    (a : ZMod m) :
    (range (blocks N s.h)).sum (fun t =>
      Norm.norm (dft (kernel s.q s.h (extras s) t) a)^(2*k)) <=
      frequencyConstant k * blocks N s.h * s.Y^k := by
  let w := fun j => stdAddChar (-(j*a))
  have re (j : ZMod m) : abs (w j).re <= 1 :=
    (Complex.abs_re_le_norm _).trans (AddChar.norm_apply _ _).le
  have im (j : ZMod m) : abs (w j).im <= 1 :=
    (Complex.abs_im_le_norm _).trans (AddChar.norm_apply _ _).le
  let z := fun t => dft (kernel s.q s.h (extras s) t) a
  have re_eq (t : Nat) : (z t).re =
      (extras s).sum (fun e => wave s.q s.h (fun j => (w j).re) e t) := by
    simp only [z, dft_apply, smul_eq_mul, kernel, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact component_eq s.q s.h t (extras s) (fun j => (w j).re)
  have im_eq (t : Nat) : (z t).im =
      (extras s).sum (fun e => wave s.q s.h (fun j => (w j).im) e t) := by
    simp only [z, dft_apply, smul_eq_mul, kernel, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    exact component_eq s.q s.h t (extras s) (fun j => (w j).im)
  apply (sum_le_sum (fun t _ => norm_pow (z t) k)).trans
  simp only [<- mul_sum, sum_add_distrib, re_eq, im_eq]
  have realPart := component_moment kp r large long room mm _ re
  have imagPart := component_moment kp r large long room mm _ im
  refine (mul_le_mul_of_nonneg_left (add_le_add realPart imagPart)
    (by positivity : (0 : Real) <= 2^(k-1))).trans ?_
  unfold frequencyConstant
  exact le_of_eq (by ring)

/-- Use Holder over the blocks and bound each maximum to the k-th
    power by the sum of the corresponding powers over frequencies. -/
theorem peak_power {B : Nat} {K : Real} (kp : 1 <= k)
    (F : Nat -> ZMod m -> Real) (nn : forall t a, 0 <= F t a)
    (bound : forall a, (range B).sum (fun t => (F t a)^k) <= K) :
    ((range B).sum (fun t => univ.sup' univ_nonempty (F t)))^k <=
      (B : Real)^(k-1) * (m*K) := by
  let peak := fun t => univ.sup' univ_nonempty (F t)
  have pos (t : Nat) : 0 <= peak t := (nn t 0).trans (le_sup' (F t) (mem_univ _))
  have holder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (range B)
    (f := peak) (p := (k : Real)) (by exact_mod_cast kp) (fun t _ => pos t)
  have cast : (k : Real) - 1 = ((k-1 : Nat) : Real) := by
    rw [Nat.cast_sub kp, Nat.cast_one]
  simp only [card_range, cast, Real.rpow_natCast] at holder
  apply holder.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ <= (range B).sum (fun t => univ.sum (fun a => (F t a)^k)) := by
      apply sum_le_sum
      intro t _
      refine (exists_mem_eq_sup' univ_nonempty (F t)).elim fun a ha => ?_
      unfold peak
      rw [ha.2]
      exact single_le_sum (f := fun b => (F t b)^k) (fun b _ => pow_nonneg (nn t b) k) ha.1
    _ <= _ := by
      rw [sum_comm]
      simpa only [card_univ, ZMod.card, nsmul_eq_mul] using
        sum_le_card_nsmul univ _ _ (fun a _ => bound a)

theorem peak_bound {B h : Nat} {C y P : Real} (kp : 1 <= k) (cp : 0 < C)
    (yp : 0 <= y) (pp : 0 <= P)
    (bound : P^k <= (B : Real)^(k-1) * (8*h * (C*B*y^k))) :
    P <= (8*C)^(1/(k : Real)) * B * y * (h : Real)^(1/(k : Real)) := by
  have kn : Ne k 0 := by omega
  have bk : (B : Real)^(k-1) * B = (B : Real)^k := by
    rw [<- pow_succ, Nat.sub_add_cancel kp]
  have pow : P^k <= ((8*C)^(1/(k : Real)) * B * y * (h : Real)^(1/(k : Real)))^k := by
    apply bound.trans
    rw [mul_pow, mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) kn,
      Real.rpow_inv_natCast_pow (by positivity) kn, <- bk]
    exact le_of_eq (by ring)
  have root := Real.rpow_le_rpow (pow_nonneg pp k) pow
    (by positivity : (0 : Real) <= Inv.inv (k : Real))
  rw [Real.pow_rpow_inv_natCast pp kn,
    Real.pow_rpow_inv_natCast (by positivity) kn] at root
  exact root

end Moment

open Moment

theorem higher_moment : HigherMoment := by
  intro k hk
  have cp := frequencyConstant_pos k
  refine Exists.intro ((8*frequencyConstant k)^(1/(k : Real))) (And.intro (by positivity) ?_)
  intro N s r large long room m _ mm
  have yp : 0 <= s.Y := by linarith [r.lower, show (0 : Real) <= s.h by positivity]
  let F := fun t (a : ZMod m) => Norm.norm (dft (kernel s.q s.h (extras s) t) a)^2
  have nn (t : Nat) (a : ZMod m) : 0 <= F t a := sq_nonneg _
  have pp : 0 <= peakSum N s m := by
    unfold peakSum
    exact sum_nonneg fun t _ => (nn t 0).trans (le_sup' (F t) (mem_univ _))
  apply peak_bound (by omega) cp yp pp
  have fixed (a : ZMod m) : (range (blocks N s.h)).sum (fun t => (F t a)^k) <=
      frequencyConstant k * blocks N s.h * s.Y^k := by
    simp only [F, <- pow_mul]
    exact frequency_moment (by omega) r large long room mm a
  have all := peak_power (by omega : 1 <= k) F nn fixed
  rw [show (m : Real) = 8*s.h by exact_mod_cast mm] at all
  exact all

end Young.PrimeOrders.Primes
