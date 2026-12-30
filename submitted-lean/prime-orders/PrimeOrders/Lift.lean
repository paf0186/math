import Eight.Packets
import WithBV.PrimesClosed
import Young.Three.Top

/- Farrell 2612.09452, Section 4.2, with the width at weight 2n
   supplied by Young 2612.10047, Section 8. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders
open Young.Results Young.PrimesReview

def Width (X n : Nat) : Prop :=
  Exists fun d : Nat => And (Odd d) (And (R (2*n) (4*d))
    ((d : Real) <= 25 * Real.exp (Real.log X ^ (9/10 : Real)) ^ 2))

def exceptional (X : Nat) : Finset Nat :=
  (Icc X (2*X)).filter fun n => And (Odd n) (Not (Width X n))

def Rare : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
    ((exceptional X).card : Real) <= e*X) atTop

def fitsAt (n r k : Nat) : Prop :=
  Exists fun d : Nat => And (Odd d) (And (R (2*n) (4*d)) (d*2^k <= r))

theorem increasing : Increases fitsAt := by
  intro n r s k hrs fit
  exact fit.elim fun d hd => Exists.intro d
    (And.intro hd.1 (And.intro hd.2.1 (hd.2.2.trans hrs)))

theorem rareFailures (rare : Rare) : RareFailures fitsAt := by
  intro C e ep
  filter_upwards [rare e ep, eventually_ge_atTop 1] with X hX X1 x Xx _ J fit
  let k := Tuples.scale C x
  refine le_trans ?_ hX
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  have mem := mem_filter.mp hn
  have hb := (mem_filter.mp mem.2).2
  refine mem_filter.mpr (And.intro mem.1 (And.intro hb.1 ?_))
  intro width
  apply hb.2
  refine width.elim fun d hd => Exists.intro d (And.intro hd.1 (And.intro hd.2.1 ?_))
  have X1' : (1 : Real) <= X := by exact_mod_cast X1
  have lX : Real.log X <= Real.log x := Real.log_le_log (by linarith) (by exact_mod_cast Xx)
  have r9 := Real.rpow_le_rpow (Real.log_nonneg X1') lX (by norm_num : (0 : Real) <= 9/10)
  have dd : (d : Real) <= 25 * Real.exp (Real.log x ^ (9/10 : Real)) ^ 2 := by
    apply hd.2.2.trans
    gcongr
  have bnd := mul_le_mul_of_nonneg_right dd (by positivity : (0 : Real) <= 2^k)
  have le : (d : Real)*2^k <= (2 : Real)^J := by
    change 200 * Real.exp (Real.log x ^ (9/10 : Real)) ^ 2 * 2^k <= 8 * (2 : Real)^J at fit
    linarith only [bnd, fit]
  exact_mod_cast le

def Predecessor (p : Nat) : Prop :=
  Exists fun j : Nat => Exists fun m : Nat =>
    And (Odd m) (And (p-1 = 2^(j+1)*m) (H (8*m)))

theorem construct {x p r k : Nat} (w : WidthsThrough (8*x) k)
    (prime : p.Prime) (px : p <= x) (aux : Auxiliary x k r)
    (use : usableFor fitsAt p r k) : Predecessor p := by
  refine use.elim fun j hj => hj.elim fun n hn => ?_
  have on := hn.1
  have eq := hn.2.1
  refine hn.2.2.elim fun d hd => ?_
  have pr := aux.1
  have odd := aux.2.1
  have rx := aux.2.2.1
  have res := aux.2.2.2
  have rp := pr.two_le
  have pp := prime.two_le
  have np := on.pos
  have mul := Nat.le_mul_of_pos_left n pr.pos
  have le := Nat.le_mul_of_pos_left (r*n) (by positivity : 0 < 2^(j+1))
  refine (w n np (by omega)).elim fun i hi => ?_
  have hr := auxiliaryPrime pr odd (w.hadamard (v := r-1) (by omega) (by omega) res)
  have fit := (Nat.mul_le_mul_left d
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi.1)).trans hd.2.2
  exact Exists.intro j (Exists.intro (r*n) (And.intro (odd.mul on)
    (And.intro eq (Eight.order8 hi.2 hd.2.1 hd.1 fit hr))))

theorem primeOrder {p b : Nat} (prime : p.Prime) (use : Predecessor p)
    (b3 : b <= 3) (div : Dvd.dvd (2^b) (p-1)) : H (4*(2^(3-b))^2*p) := by
  refine use.elim fun j hj => hj.elim fun m hm => ?_
  have eq := hm.2.1
  have mp := hm.1.pos
  have two : 2 <= 2^(j+1) := by exact Nat.le_self_pow (by omega) 2
  have po : Odd p := prime.odd_of_ne_two (by
    have := Nat.le_mul_of_pos_right (2^(j+1)) mp
    omega)
  rw [eq] at div
  have cop := (Nat.coprime_two_left.mpr hm.1).pow_left b
  have high : b <= j+1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_dvd (by positivity) (cop.dvd_of_dvd_mul_right div))
  apply primeFill prime po (by positivity) (sylvester _)
  rw [eq, <- mul_assoc, <- pow_add, show 3-b+(j+1) = j+1-b+3 by omega, pow_add, mul_assoc]
  exact (sylvester _).mul hm.2.2

end Young.PrimeOrders
