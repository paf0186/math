import Eight.PrimeScales

/- The numerical margins in Young 2612.10047, Section 8. -/
namespace Young.Eight.Primes
open PrimeOrders Finset

set_option maxRecDepth 8192 in
theorem width_cost {k C e : Nat} {z : Real} (big : 1024 <= z)
    (small : (M k : Real) <= z) (cc : ((1+5*C : Nat) : Real) <= z)
    (ec : (e : Real) <= 2 * z^205) :
    (((1+5*C)*(B k)^2*(D k*e)^14 * 2^k : Nat) : Real) <= z^4000 := by
  have z1 : 1 <= z := by linarith
  have z2 : 2 <= z := by linarith
  have md := modulus_bounds k
  have d := (Nat.cast_le.mpr md.2.1).trans small
  have b := (Nat.cast_le.mpr md.2.2.1).trans small
  have t := (Nat.cast_le.mpr md.2.2.2.1).trans small
  have de : ((D k*e : Nat) : Real) <= z^207 := by
    rw [Nat.cast_mul]
    calc
      _ <= z * (z * z^205) := by
        apply mul_le_mul d _ (by positivity) (by positivity)
        exact ec.trans (mul_le_mul_of_nonneg_right z2 (by positivity))
      _ = _ := by ring
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  calc
    _ <= z * z^2 * (z^207)^14 * z := by gcongr
    _ = z^2902 := by ring
    _ <= z^4000 := by gcongr; decide

theorem room {N h e k : Nat} (hp : 0 < h) (short : 100*h^2 <= N)
    (big : 1024 <= Real.log N) (lo : h * Real.log N ^ 4 <= (e : Real)) :
    100*(5*h) <= D k*e /\
    ((5*h : Nat) : Real) * Real.log (5*h : Nat) ^ 3 <= (D k*e : Nat) := by
  have z1 : 1 <= Real.log N := by linarith
  have en : e <= D k*e := Nat.le_mul_of_pos_left _ (modulus_bounds k).1
  have cost := lo.trans (Nat.cast_le.mpr en)
  constructor
  . have large : 500 <= Real.log N ^ 4 := by
      have t := show Real.log N ^ 1 <= Real.log N ^ 4 by gcongr; decide
      rw [pow_one] at t
      linarith
    have b := (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg h)).trans cost
    have c : ((100*(5*h) : Nat) : Real) <= (D k*e : Nat) := by
      push_cast at b
      push_cast
      linarith
    exact_mod_cast c
  . have lim : 5*h <= N := by nlinarith
    have u : 1 <= ((5*h : Nat) : Real) := by exact_mod_cast (show 1 <= 5*h by omega)
    have hn := Real.log_nonneg u
    have upper := Real.log_le_log (by linarith : 0 < ((5*h : Nat) : Real))
      (Nat.cast_le.mpr lim)
    calc
      _ <= ((5*h : Nat) : Real) * Real.log N ^ 3 := by gcongr
      _ <= (h : Real) * Real.log N ^ 4 := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        have m := mul_le_mul_of_nonneg_right (by linarith : 5 <= Real.log N)
          (by positivity : 0 <= h * Real.log N ^ 3)
        linarith only [m]
      _ <= _ := cost

theorem minimum {N k start : Nat} (big : 1024 <= Real.log N)
    (ss : (start : Real) <= Real.log N) (small : (M k : Real) <= Real.log N) :
    start <= 3*(scale N k).h /\ 8*g k*(G k)^2 <= 3*(scale N k).h := by
  let z := Real.log N
  have z1 : 1 <= z := by unfold z; linarith
  have lower : 256*z <= ((scale N k).h : Real) := by
    calc
      _ <= z*z := mul_le_mul_of_nonneg_right (by unfold z; linarith) (by linarith)
      _ = z^2 := (sq z).symm
      _ <= z^200 := by gcongr; decide
      _ <= _ := scale_long N k
  rw [(modulus_bounds k).2.2.2.2]
  have a : (start : Real) <= ((scale N k).h : Real) := by
    unfold z at lower
    linarith
  have b : ((256*M k : Nat) : Real) <= ((scale N k).h : Real) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    unfold z at lower
    linarith
  have := Nat.cast_le.mp a
  have := Nat.cast_le.mp b
  omega

theorem divides {k n p e : Nat} (lo : p <= 2*n-1)
    (res : Nat.ModEq (M k) p (cls (M k) n)) (ep : e.Prime) (el : 2 < e)
    (div : Dvd.dvd e (2*n-1-p)) : Dvd.dvd (M k*e) (2*n-1-p) := by
  have m := (Nat.modEq_iff_dvd' lo).mp (res.trans (Nat.mod_modEq _ _))
  have cop : Nat.Coprime (M k) e := by
    refine (dyadic k).elim fun j eq => ?_
    rw [eq]
    exact (Nat.coprime_two_left.mpr (ep.odd_of_ne_two (by omega))).pow_left j
  exact cop.mul_dvd_of_dvd_of_dvd m div

end Young.Eight.Primes
