import Eight.DyadicCount

/- Integral cofactor endpoints for Young 2612.10047, Sections 8 and 11. -/
namespace Young.Eight.Primes
open Finset

def lower (X r : Nat) := (X-1)/r + 1

theorem endpoints {X r : Nat} (rp : 0 < r) (rx : r^2 <= X) :
    X <= r * lower X r /\ r * lower X r <= 2*X /\
    lower X r <= X /\ X <= (lower X r)^2 := by
  have rle : r <= X := by nlinarith
  have lo : X <= r * lower X r := by
    unfold lower
    have := Nat.lt_mul_div_succ (X-1) rp
    omega
  have hi : r * lower X r <= 2*X := by
    unfold lower
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le (X-1) r
    omega
  have nle : lower X r <= X := by
    have := Nat.div_le_self (X-1) r
    unfold lower
    omega
  have rn : r <= lower X r := Nat.le_of_mul_le_mul_left
    (by rw [<- sq]; exact rx.trans lo) rp
  refine And.intro lo (And.intro hi (And.intro nle ?_))
  rw [sq]
  exact lo.trans (Nat.mul_le_mul_right _ rn)

theorem interval {X r n : Nat} (rp : 0 < r) (rx : r^2 <= X)
    (m : Membership.mem (Icc X (2*X)) (r*n)) :
    Membership.mem (Icc (lower X r) (2*lower X r)) n := by
  have h := mem_Icc.mp m
  refine mem_Icc.mpr (And.intro ?_ ?_)
  . unfold lower
    apply (Nat.div_lt_iff_lt_mul rp).mpr
    rw [mul_comm n]
    have xp : 0 < X := lt_of_lt_of_le (by positivity) rx
    omega
  . apply Nat.le_of_mul_le_mul_left _ rp
    apply h.2.trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (endpoints rp rx).1

theorem logs {X r : Nat} (rp : 0 < r) (rx : r^2 <= X) :
    Real.log X / 2 <= Real.log (lower X r) /\
    Real.log (lower X r) <= Real.log X := by
  have xp : 0 < X := lt_of_lt_of_le (by positivity) rx
  have np : 0 < lower X r := Nat.succ_pos _
  have h := endpoints rp rx
  have hi := Real.log_le_log (by positivity : (0 : Real) < X)
    (Nat.cast_le.mpr h.2.2.2)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hi
  exact And.intro (by linarith) (Real.log_le_log (by positivity) (Nat.cast_le.mpr h.2.2.1))

end Young.Eight.Primes
