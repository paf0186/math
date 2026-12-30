import Young.Six.Top
import Young.SixWidths
import Young.Bridge
import Young.PatternOps

/- Young 2612.10047, Section 2.1. Here k is log base two of the width. -/
namespace Young.Eight
open ButsonTowers.ShortIntervalBound

def Packets (x k : Nat) : Prop :=
  forall n : Nat, 0 < n -> n <= x -> PacketAt (k+1) n

theorem commonPackets (x : Nat) : Exists fun k : Nat =>
    And (2 <= k) (And (k+1 <= 4644945 * 11 ^ logStar (x : Real)) (Packets x k)) := by
  let j := logStar (x : Real)
  have xt : x <= tower j := by exact_mod_cast le_tower_logStar (x : Real)
  have t := A11.six_bits j
  have cost : Explicit.G (j+4) <= 4644945 * 11^j :=
    (Explicit.cost_growth j).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
  have large : 3 <= Explicit.G (j+4) := by
    rw [show j+4 = (j+3)+1 by omega, Explicit.G]
    omega
  refine Exists.intro (Explicit.G (j+4) - 1) (And.intro (by omega) (And.intro ?bound ?common))
  case bound => exact (Nat.sub_add_cancel (by omega : 1 <= Explicit.G (j+4))).le.trans cost
  intro n hn nx
  rw [Nat.sub_add_cancel (by omega : 1 <= Explicit.G (j+4))]
  exact Explicit.allExact Six.six_products (j+4) n hn
    (lt_of_le_of_lt (by omega : n <= Explicit.bits (j+4)) Nat.lt_two_pow_self)

theorem Packets.width {x k n : Nat} (P : Packets x k) (hn : 0 < n) (nx : n <= x) :
    R (2*n) (2^k) := by
  cases P n hn nx with
  | intro v h =>
    cases h with
    | intro nz h =>
      have eq : k = v := Nat.succ.inj h.1
      rw [eq]
      cases h.2 with
      | intro s col => exact certificateWidth s col

theorem Packets.predecessor {x k r : Nat} (P : Packets x k) (pr : r.Prime)
    (rx : r <= x) (res : Dvd.dvd (2 * 2^k) (r-1)) : H (4*r) := by
  have widths : WidthsThrough x k := fun _ hn nx =>
    Exists.intro k (And.intro le_rfl (P.width hn nx))
  have hr := pr.two_le
  have even := dvd_trans (dvd_mul_right 2 (2^k)) res
  have odd : Odd r := by
    rw [Nat.odd_iff]
    omega
  exact auxiliaryPrime pr odd (widths.hadamard (by omega) (by omega) res)

theorem order8 {n k d r : Nat} (dy : R (2*n) (2^k)) (other : R (2*n) (4*d))
    (odd : Odd d) (fits : d * 2^k <= r) (fill : H (4*r)) : H (8*(r*n)) := by
  have gcd : Dvd.dvd (Nat.gcd (4*d) (2^k)) 4 := by
    have cop := (Nat.coprime_two_right.mpr odd).pow_right k
    have h := Nat.gcd_dvd_left (4*d) (2^k)
    exact (cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (4*d) (2^k))).dvd_of_dvd_mul_right h
  rw [show 8*(r*n) = 2*n*(4*r) by ring]
  exact (other.fit dy (dvd_mul_of_dvd_left gcd r)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ fits)).fill fill

end Young.Eight
