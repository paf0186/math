import Eight.PrimeMargins
import Mathlib.NumberTheory.PrimesCongruentOne

/- The test in Young 2612.10047, Section 8, on integral cofactor blocks. -/
namespace Young.Eight.Primes
open PrimeOrders Finset

theorem extra_bounds {N k e : Nat} (sz : Sized N (scale N k))
    (he : Membership.mem (extras (scale N k)) e) :
    e.Prime /\ 2 < e /\ (scale N k).Y < e /\ (e : Real) <= 2*(scale N k).Y := by
  have h := mem_filter.mp he
  have i := mem_Ioc.mp h.1
  have hp := sz.hp
  have yp := lt_of_lt_of_le (by positivity : (0 : Real) < 10 * (scale N k).h) sz.lower
  have lo := (Nat.floor_lt yp.le).mp i.1
  have hi := (Nat.cast_le.mpr i.2).trans (Nat.floor_le (by positivity))
  have el : (2 : Real) < e := by
    have h1 : (1 : Real) <= (scale N k).h := by exact_mod_cast hp
    linarith only [h1, sz.lower, lo]
  exact And.intro h.2 (And.intro (by exact_mod_cast el) (And.intro lo hi))

theorem witness {N k start C n : Nat}
    (big : 1024 <= Real.log N) (ss : (start : Real) <= Real.log N)
    (cc : ((1+5*C : Nat) : Real) <= Real.log N) (sz : Sized N (scale N k))
    (hn : Membership.mem (Icc N (2*N)) n) (ok : pass (scale N k) n) :
    Exists fun e => Exists fun p =>
      (((1+5*C)*(B k)^2*(D k*e)^14 * 2^k : Nat) : Real) <= Real.log N ^ 4000 /\
      forall x r : Nat, 4*N <= x -> r <= x -> r.Prime -> Dvd.dvd (M k) (r-1) ->
        Odd (r*n) -> (1+5*C)*(B k)^2*(D k*e)^14 * 2^k <= r ->
        Test x k start C (r*n) r n e p (scale N k).h := by
  refine ok.elim fun p hp => hp.2.elim fun e he => ?_
  let h := (scale N k).h
  have w := mem_filter.mp hp.1
  have i := mem_Ioc.mp w.1
  have extra := extra_bounds sz he.1
  have ec := extra.2.2.2.trans (mul_le_mul_of_nonneg_left (scale_y k big) (by norm_num))
  have small : (M k : Real) <= Real.log N := sz.small
  refine Exists.intro e (Exists.intro p (And.intro (width_cost big small cc ec) ?_))
  intro x r xl rl pr res odd fits
  have pos : 0 < h := sz.hp
  have short : 100*h^2 <= N := sz.short
  have len : 100*h <= N := by nlinarith only [short, pos]
  have b := mem_Icc.mp hn
  have off : base h n + (4*h+1) = h*(n/h) :=
    (geometry pos len hn (show 0 < h from pos)).2.2
  change base h n < p /\ p <= base h n+h at i
  have rem := Nat.div_add_mod n h
  have lo : p <= 2*n-1 := by omega
  have rr := room (k := k) (e := e) pos short big extra.2.2.1.le
  have min := minimum big ss small
  change Test x k start C (r*n) r n e p h
  exact { factor := rfl
          odd := odd
          primeR := pr
          limitR := rl
          residue := res
          primeE := extra.1
          bigE := extra.2.1
          primeP := w.2.1
          lower := by omega
          upper := by omega
          divisor := divides lo w.2.2 extra.1 extra.2.1 he.2
          block := pos
          far := by omega
          limit := by omega
          enough := min.1
          minimum := min.2
          room := rr.1
          logRoom := rr.2
          fits := fits }

theorem dimensions {N k start C n : Nat}
    (big : 1024 <= Real.log N) (ss : (start : Real) <= Real.log N)
    (cc : ((1+5*C : Nat) : Real) <= Real.log N) (sz : Sized N (scale N k))
    (hn : Membership.mem (Icc N (2*N)) n) (odd : Odd n) (ok : pass (scale N k) n) :
    Exists fun e => Exists fun u => Exists fun Q =>
      Dimensions (4*N) k start n e u Q /\
      (((1+5*C)*(B k)^2*(D k*e)^14 * 2^k : Nat) : Real) <= Real.log N ^ 4000 := by
  refine (witness big ss cc sz hn ok).elim fun e we => we.elim fun p wp => ?_
  -- The auxiliary prime only supplies the outer factor of Test.
  have mp := lt_of_lt_of_le (modulus_bounds k).1 (modulus_bounds k).2.1
  let b := (1+5*C)*(B k)^2*(D k*e)^14 * 2^k
  refine (Nat.exists_prime_gt_modEq_one (b+2) mp.ne').elim fun r hr => ?_
  have pr := hr.1
  have gt := hr.2.1
  have res := (Nat.modEq_iff_dvd' pr.one_le).mp hr.2.2.symm
  have t := wp.2 (4*N+r) r (by omega) (by omega) pr res
    ((pr.odd_of_ne_two (by omega)).mul odd) (by change b <= r; omega)
  refine t.dimensions.elim fun Q d => ?_
  have small := (mem_Icc.mp hn).2
  exact Exists.intro e (Exists.intro (n-1-p) (Exists.intro Q
    (And.intro { d with limit := by omega } wp.1)))

end Young.Eight.Primes
