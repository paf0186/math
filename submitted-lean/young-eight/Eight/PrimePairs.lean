import Eight.PrimeWitness
import Eight.PrimeInterval

/- Young 2612.10047, Section 11. A failed multiple gives a distinct
failed cofactor for each fixed divisor. -/
namespace Young.Eight.Primes
open PrimeOrders Finset
open scoped Classical

theorem passes {X N k start C n r : Nat}
    (big : 1024 <= Real.log N) (ss : (start : Real) <= Real.log N)
    (cc : ((1+5*C : Nat) : Real) <= Real.log N) (sz : Sized N (scale N k))
    (hn : Membership.mem (Icc N (2*N)) n) (ok : pass (scale N k) n)
    (nx : N <= X) (hk : 2 <= k) (pack : Packets (4*X) k)
    (pr : r.Prime) (rx : r^2 <= X) (res : Dvd.dvd (M k) (r-1))
    (large : Real.log X ^ 4000 <= r) (odd : Odd (r*n)) :
    Pass start C (r*n) := by
  refine (witness big ss cc sz hn ok).elim fun e we => we.elim fun p wp => ?_
  have np : 0 < N := by nlinarith only [sz.hp, sz.short]
  have lr := Real.log_le_log (by positivity : (0 : Real) < N) (Nat.cast_le.mpr nx)
  have l0 : 0 <= Real.log N := by linarith only [big]
  have fit := wp.1.trans ((show Real.log N ^ 4000 <= Real.log X ^ 4000 by gcongr).trans large)
  have limit : r <= 4*X := by nlinarith only [rx, pr.pos]
  have t := wp.2 (4*X) r (by omega) limit pr res odd (Nat.cast_le.mp fit)
  refine Exists.intro 0 (Exists.intro (r*n) (And.intro (by simp) ?_))
  exact Exists.intro (4*X) (Exists.intro k (Exists.intro r (Exists.intro n
    (Exists.intro e (Exists.intro p (Exists.intro (scale N k).h
      (And.intro hk (And.intro pack t))))))))

theorem injection {X k start C r : Nat}
    (big : 1024 <= Real.log (lower X r))
    (ss : (start : Real) <= Real.log (lower X r))
    (cc : ((1+5*C : Nat) : Real) <= Real.log (lower X r))
    (sz : Sized (lower X r) (scale (lower X r) k))
    (hk : 2 <= k) (pack : Packets (4*X) k)
    (pr : r.Prime) (rx : r^2 <= X) (res : Dvd.dvd (M k) (r-1))
    (large : Real.log X ^ 4000 <= r) :
    ((oddBlock start C X).filter fun m => Dvd.dvd r m).card <=
      (misses (lower X r) (scale (lower X r) k)).card := by
  apply card_le_card_of_injOn (fun m => m/r)
  . intro m hm
    have h := mem_filter.mp hm
    have f := mem_filter.mp h.1
    have eq := Nat.mul_div_cancel' h.2
    have hn := interval pr.pos rx (n := m/r) (by rw [eq]; exact f.1)
    refine mem_filter.mpr (And.intro hn ?_)
    intro ok
    have p := passes big ss cc sz hn ok (endpoints pr.pos rx).2.2.1 hk pack
      pr rx res large (by rw [eq]; exact f.2.1)
    rw [eq] at p
    exact f.2.2 p
  . intro m hm n hn eq
    have a := Nat.mul_div_cancel' (mem_filter.mp hm).2
    have b := Nat.mul_div_cancel' (mem_filter.mp hn).2
    exact a.symm.trans ((congrArg (r * .) eq).trans b)

theorem convert_rate {X N r F : Nat} {w A : Real}
    (rp : 0 < r) (hn : r*N <= 2*X) (lh : Real.log X / 2 <= Real.log N)
    (xp : 0 < Real.log X) (ap : 0 < A) (large : 16*A <= Real.log X * w)
    (bad : (F : Real) * Real.log N <= A * N) :
    (F : Real) <= (X * w / 4) * (1/(r : Real)) := by
  have nr : (r : Real)*N <= 2*X := by exact_mod_cast hn
  have t : (F : Real) * (Real.log X / 2) <= A * N :=
    (mul_le_mul_of_nonneg_left lh (Nat.cast_nonneg F)).trans bad
  have p : (0 : Real) < r := by positivity
  field_simp
  apply le_of_mul_le_mul_right _ xp
  linarith only [mul_le_mul_of_nonneg_left t p.le,
    mul_le_mul_of_nonneg_left nr ap.le,
    mul_le_mul_of_nonneg_left large (Nat.cast_nonneg X)]

end Young.Eight.Primes
