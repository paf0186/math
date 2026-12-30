import TeraPrimes.Arithmetic

/-! A pure sieve for the two uses of the Cramer weight in T Section 6. -/

open Finset Real Review.Lemma1 Teravainen Young.FM Young.FM.Bonf
noncomputable section
namespace TeraPrimes

theorem count_crt (y z a r : Nat) (hr : 0 < r) {B : Finset Nat}
    (hb : forall p, p IN B -> p.Prime) (hco : r.Coprime (dprod B)) :
    |(cnt (slice y z r a) bad B : Real) -
      ((interval y z).card : Real) / r * B.prod density| <= 1 := by
  let c := Nat.chineseRemainder hco a 0
  have hprod : B.prod density = 1 / (dprod B : Real) := by
    unfold density dprod
    simp only [Nat.cast_prod, id_eq, one_div, prod_inv_distrib]
  have he : ((slice y z r a).filter (fun n => forall p, p IN B -> bad p n)) =
      slice y z (r * dprod B) c.val := by
    ext n
    simp only [slice, mem_filter, all_bad hb, and_assoc]
    refine and_congr_right fun _ => ?_
    change Nat.ModEq r n.toNat a /\ Dvd.dvd (dprod B) n.toNat <->
      Nat.ModEq (r * dprod B) n.toNat c.val
    rw [<- Nat.modEq_zero_iff_dvd, <- Nat.modEq_and_modEq_iff_modEq_mul hco]
    exact and_congr (Iff.intro (fun h => h.trans c.property.1.symm)
      (fun h => h.trans c.property.1)) (Iff.intro (fun h => h.trans c.property.2.symm)
      (fun h => h.trans c.property.2))
  rw [cnt, he, hprod, mul_one_div, <- div_mul_eq_div_div]
  simpa only [Nat.cast_mul] using
    slice_count y z (r * dprod B) c.val (Nat.mul_pos hr (dprod_pos hb))

theorem avoid {w : Real} {r a : Nat} (ha : a.Coprime r) (y z : Nat) :
    (slice y z r a).sum (model w) =
    coefficient w * (((slice y z r a).filter fun n =>
      forall p, p IN sift w r -> Not (bad p n)).card : Real) := by
  rw [<- sum_boole, Finset.mul_sum]
  apply sum_congr rfl
  intro n hn
  have hc : n.toNat.Coprime r := by
    have hm : Nat.ModEq r n.toNat a := (mem_filter.mp hn).2
    exact (show n.toNat.gcd r = 1 from hm.gcd_eq.trans ha)
  have iff : (forall p, p IN primes w -> Not (bad p n)) <->
      forall p, p IN sift w r -> Not (bad p n) := by
    refine Iff.intro (fun h p hp => h p (sift_mem hp)) ?_
    intro h p hp hd
    by_cases hm : p IN r.primeFactors
    next =>
      have hpr := (Nat.mem_primeFactors.mp hm).2.1
      exact (prime_mem hp).not_dvd_one (show Dvd.dvd p 1 by
        rw [<- (show n.toNat.gcd r = 1 from hc)]
        exact Nat.dvd_gcd hd hpr)
    exact h p (mem_sdiff.mpr (And.intro hp hm)) hd
  rw [model_eq]
  simp only [iff]

def depth (w : Real) := Nat.floor (20 * log w)
def tail (P : Finset Nat) (K : Nat) :=
  (P.sum density) ^ (K + 1) / ((K + 1).factorial : Real) * exp (P.sum density)
def cost (P : Finset Nat) (K : Nat) :=
  (range (K + 2)).sum fun j => (powersetCard j P).sum fun _ => (1 : Real)

theorem model_estimate {w : Real} {a r : Nat} (hr : 0 < r) (hrw : (r : Real) <= w)
    (ha : a.Coprime r) (y z K : Nat) :
    |(slice y z r a).sum (model w) - ((interval y z).card : Real) / r.totient| <=
      coefficient w * (2 * (((interval y z).card : Real) / r) * tail (sift w r) K +
        cost (sift w r) K) := by
  rw [avoid ha, <- sift_main hr hrw, <- mul_sub, abs_mul, abs_of_nonneg (coeff_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (coeff_nonneg _)
  apply sieve_main _ _ _ _ _ (by positivity) density (fun p _ => by unfold density; positivity)
    (fun _ => 1)
  intro j _ B hB
  have hs := (mem_powersetCard.mp hB).1
  exact count_crt _ _ _ _ hr (fun p hp => prime_mem (sift_mem (hs hp))) (sift_coprime hr hs)

theorem density_sum {w : Real} (hw : 3 <= w) {P : Finset Nat} (hP : P SUB primes w) :
    P.sum density <= 1 + log w := by
  have sub : P SUB Icc 1 (Nat.floor w) := by
    intro p hp
    have h := mem_filter.mp (hP hp)
    exact mem_Icc.mpr (And.intro h.2.one_lt.le (Nat.le_of_lt_succ (mem_range.mp h.1)))
  have h := sum_le_sum_of_subset_of_nonneg (f := density) sub
    (fun _ _ _ => by unfold density; positivity)
  have he : (Icc 1 (Nat.floor w)).sum density = (harmonic (Nat.floor w) : Real) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [he] at h
  refine h.trans ((harmonic_le_one_add_log _).trans ?_)
  have hl : (1 : Real) <= Nat.floor w := by
    exact_mod_cast Nat.le_floor (show ((1 : Nat) : Real) <= w by norm_num; linarith)
  gcongr
  exact Nat.floor_le (by linarith)

theorem tail_bound {w : Real} (hw : 3 <= w) {P : Finset Nat} (hP : P SUB primes w) :
    tail P (depth w) <= 1 / w ^ 12 := by
  let s := P.sum density
  let m := depth w + 1
  have wp : 0 < w := by linarith
  have he : exp 1 <= 3 := by linarith [Real.exp_one_lt_d9]
  have hl : 1 <= log w := (Real.le_log_iff_exp_le wp).mpr (he.trans hw)
  have hs : 0 <= s := sum_nonneg fun _ _ => by unfold density; positivity
  have hs' : s <= 1 + log w := density_sum hw hP
  have hm : 20 * log w <= (m : Real) := by
    simp only [m, depth, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h := Real.pow_div_factorial_le_exp (s * exp 1) (by positivity) m
  rw [mul_pow, <- Real.exp_natCast_mul, mul_one, mul_div_right_comm] at h
  change s ^ m / (m.factorial : Real) * exp s <= _
  rw [<- exp_log wp, <- Real.exp_natCast_mul, one_div, <- Real.exp_neg]
  calc
    _ = (s ^ m / (m.factorial : Real) * exp m) * exp (s - m) := by
      rw [mul_assoc, <- exp_add, add_sub_cancel]
    _ <= exp (s * exp 1) * exp (s - m) := mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ <= _ := by
      rw [<- exp_add, exp_le_exp]
      push_cast
      linarith [mul_le_mul_of_nonneg_left he hs]

theorem primes_card {w : Real} (hw : 3 <= w) {P : Finset Nat} (hP : P SUB primes w) :
    (P.card : Real) <= w := by
  have sub : P SUB Icc 1 (Nat.floor w) := by
    intro p hp
    exact mem_Icc.mpr (And.intro (prime_mem (hP hp)).one_lt.le
      (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hP hp)).1)))
  have h := card_le_card sub
  rw [Nat.card_Icc] at h
  refine le_trans ?_ (Nat.floor_le (by linarith : 0 <= w))
  exact_mod_cast (show P.card <= Nat.floor w by omega)

theorem cost_bound {w : Real} (hw : 3 <= w) {P : Finset Nat} (hP : P SUB primes w)
    (K : Nat) : cost P K <= w ^ (2 * (K + 1)) := by
  have h1 : 1 <= w := by linarith
  have h : (K : Real) + 2 <= w ^ (K + 1) := by
    have he : exp 1 <= w := by linarith [Real.exp_one_lt_d9]
    refine le_trans ?_ (show (exp 1) ^ (K + 1) <= w ^ (K + 1) by gcongr)
    rw [<- exp_natCast_mul, mul_one]
    push_cast
    linarith [Real.add_one_le_exp ((K : Real) + 1)]
  calc
    cost P K <= (range (K + 2)).sum fun _ => w ^ (K + 1) := by
      refine sum_le_sum fun j hj => ?_
      simp only [sum_const, nsmul_eq_mul, mul_one, card_powersetCard]
      have hj' : j <= K + 1 := Nat.le_of_lt_succ (mem_range.mp hj)
      refine le_trans (show (P.card.choose j : Real) <= (P.card : Real) ^ j by
        exact_mod_cast Nat.choose_le_pow P.card j) ?_
      have hc := primes_card hw hP
      calc
        _ <= w ^ j := by gcongr
        _ <= w ^ (K + 1) := by gcongr
    _ <= _ := by
      rw [sum_const, card_range, nsmul_eq_mul, two_mul, pow_add w (K + 1) (K + 1)]
      push_cast
      gcongr

end TeraPrimes
