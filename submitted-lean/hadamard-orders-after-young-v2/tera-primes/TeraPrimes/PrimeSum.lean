import TeraPrimes.Arithmetic
import GrhRoot
import Main

/-! The von Mangoldt half of arXiv:2610.03707v2, Proposition 6.8.
The GRH estimate applies separately at the two endpoints, even on
very short progressions. -/

open Finset Review.Lemma1 Teravainen ArithmeticFunction Real
noncomputable section
namespace TeraPrimes

def psi (q a t : Nat) := ((range (t + 1)).filter fun k => k % q = a % q).sum
  fun k => vonMangoldt k

theorem grh_progressions :
    exists C : Real, 0 < C /\ forall r a t : Nat, 0 < r -> a.Coprime r -> 2 <= t ->
      |psi r a t - (t : Real) / r.totient| <= C * sqrt t * log (2 * (r : Real) * t) ^ 2 :=
  GoldbachProgression.progressionBound_of_smoothedTwistedBound
    (Goldbach.uniform_smoothed_dirichlet_estimate LFunction_eq_zero_re)

theorem sum_nat_slice (y z r a : Nat) (f : Nat -> Real) :
    (slice y z r a).sum (fun n => f n.toNat) =
      ((Ioc y z).filter fun k => k % r = a % r).sum f := by
  refine sum_bij' (fun n _ => n.toNat) (fun k _ => (k : Int)) ?_ ?_ ?_ ?_ ?_
  next =>
    intro n hn
    simp only [slice, mem_filter, interval, mem_Ioc] at hn
    exact mem_filter.mpr (And.intro (mem_Ioc.mpr (by omega)) hn.2)
  next =>
    intro k hk
    simp only [mem_filter, mem_Ioc] at hk
    simp only [slice, mem_filter, interval, mem_Ioc, Int.toNat_natCast]
    exact And.intro (by omega) hk.2
  next =>
    intro n hn
    simp only [slice, mem_filter, interval, mem_Ioc] at hn
    omega
  next => exact fun k _ => Int.toNat_natCast _
  next => exact fun _ _ => rfl

theorem sum_von_slice {y z : Nat} (hyz : y <= z) (r a : Nat) :
    (slice y z r a).sum (fun n => vonMangoldt n.toNat) = psi r a z - psi r a y := by
  rw [sum_nat_slice, psi, psi]
  let t := fun b => (range (b + 1)).filter fun k => k % r = a % r
  have h : t y SUB t z := by
    intro k hk
    simp only [t, mem_filter, mem_range] at hk
    exact mem_filter.mpr (And.intro (mem_range.mpr (by omega)) hk.2)
  have eq : (Ioc y z).filter (fun k => k % r = a % r) = SDiff.sdiff (t z) (t y) := by
    ext k
    simp only [t, mem_filter, mem_range, mem_sdiff, mem_Ioc]
    omega
  rw [eq, eq_sub_iff_add_eq]
  exact sum_sdiff h

theorem prime_power_bound {z p : Nat} (hp : p.Prime) (hz : 0 < z) (s : Finset Nat)
    (hs : forall n, n IN s -> n <= z /\ Dvd.dvd p n) :
    s.sum (fun n => vonMangoldt n) <= log (z : Real) := by
  let d := p ^ Nat.log p z
  have hd : 0 < d := pow_pos hp.pos _
  have sub : s.filter (fun n => Ne (vonMangoldt n) 0) SUB d.divisors := by
    intro n hn
    cases mem_filter.mp hn with | intro hn hv =>
    cases hs n hn with | intro ht hdv =>
    cases (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hv) with | intro l h =>
    cases h with | intro k h =>
    cases h with | intro hl h =>
    have eq := h.2
    subst n
    have he := (hl.dvd_iff_eq hp.ne_one).mp (hp.dvd_of_dvd_pow hdv)
    subst l
    exact Nat.mem_divisors.mpr (And.intro (pow_dvd_pow p
      ((Nat.le_log_iff_pow_le hp.one_lt hz.ne').mpr ht)) hd.ne')
  have h := sum_le_sum_of_subset_of_nonneg (f := fun n => vonMangoldt n)
    sub (fun _ _ _ => vonMangoldt_nonneg)
  rw [sum_filter_of_ne (fun _ _ h => h), vonMangoldt_sum] at h
  exact h.trans (log_le_log (by exact_mod_cast hd) (by exact_mod_cast Nat.pow_log_le_self p hz.ne'))

theorem nonunit_bound {y z r a : Nat} {w : Real} (hz : 0 < z) (hr : 0 < r)
    (hrw : (r : Real) <= w) (ha : Not (a.Coprime r)) :
    |(slice y z r a).sum (delta w)| <= log (z : Real) := by
  cases Nat.exists_prime_and_dvd ha with | intro p h =>
  cases h with | intro hp hd =>
  have hf : p IN r.primeFactors := Nat.mem_primeFactors.mpr
    (And.intro hp (And.intro (Nat.dvd_gcd_iff.mp hd).2 hr.ne'))
  have hpn (n : Nat) (hn : n % r = a % r) : Dvd.dvd p n :=
    (Nat.dvd_gcd_iff.mp (show Dvd.dvd p (n.gcd r) by rwa [(show Nat.ModEq r n a from hn).gcd_eq])).1
  have eq : (slice y z r a).sum (delta w) =
      (slice y z r a).sum (fun n => vonMangoldt n.toNat) := by
    refine sum_congr rfl fun n hn => ?_
    have hv : Not (forall l, l IN primes w -> Not (bad l n)) :=
      fun h => h p (prime_subset hrw hf) (hpn _ (mem_filter.mp hn).2)
    simp [delta, model_eq, hv]
  rw [eq, sum_nat_slice, abs_of_nonneg (sum_nonneg (fun _ _ => vonMangoldt_nonneg))]
  exact prime_power_bound hp hz _ fun n hn =>
    And.intro (mem_Ioc.mp (mem_filter.mp hn).1).2 (hpn _ (mem_filter.mp hn).2)

theorem prime_sum :
    exists C : Real, 0 < C /\ forall X : Real, 6 <= X ->
    forall y z r a : Nat, 2 <= y -> y <= z -> (z : Real) <= 3 * X ->
    0 < r -> (r : Real) <= X -> a.Coprime r ->
    |(slice y z r a).sum (fun n => vonMangoldt n.toNat) -
       ((interval y z).card : Real) / r.totient| <= C * sqrt X * log X ^ 2 := by
  cases grh_progressions with | intro C h =>
  cases h with | intro hc h =>
  refine Exists.intro (36 * C) (And.intro (by positivity) ?_)
  intro X hx y z r a hy hyz hz hr hrx ha
  have xp : 0 < X := by linarith
  have x1 : 1 <= X := by linarith
  have r1 : (1 : Real) <= r := by exact_mod_cast hr
  have point (t : Nat) (ht : 2 <= t) (htz : t <= z) :
      |psi r a t - (t : Real) / r.totient| <= 18 * C * sqrt X * log X ^ 2 := by
    have t2 : (2 : Real) <= t := by exact_mod_cast ht
    have tx := (show (t : Real) <= z by exact_mod_cast htz).trans hz
    have hl : 1 <= 2 * (r : Real) * t := by nlinarith
    have lg : log (2 * (r : Real) * t) <= 3 * log X := by
      rw [show (3 : Real) * log X = log (X ^ 3) by rw [log_pow]; norm_num]
      apply log_le_log (by positivity)
      calc
        _ <= 2 * X * (3 * X) := by gcongr
        _ <= X ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg X)]
    have hs : sqrt t <= 2 * sqrt X := by
      rw [sqrt_le_iff]
      exact And.intro (by positivity) (by rw [mul_pow, sq_sqrt xp.le]; linarith)
    refine (h r a t hr ha ht).trans ?_
    calc
      _ <= C * (2 * sqrt X) * (3 * log X) ^ 2 := by
        have := log_nonneg hl
        gcongr
      _ = _ := by ring
  rw [sum_von_slice hyz, interval, Int.card_Ioc, show ((z : Int) - y).toNat = z - y by omega,
    Nat.cast_sub hyz]
  have b := abs_le.mp (point y hy hyz)
  have c := abs_le.mp (point z (hy.trans hyz) le_rfl)
  rw [sub_div, abs_le]
  constructor <;> linarith

end TeraPrimes
