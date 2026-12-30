import Primes8p.Transfer
import Eight.Arithmetic

namespace Young.Primes8p
open Eight

/-- The two widths and the half-size input suffice at one factorization. -/
theorem join {n r d k : Nat} (hr : r.Prime) (res : r % 4 = 1)
    (odd : Odd d) (short : R (2*n) (2*d)) (dyadic : R (2*n) (2^k))
    (fits : d*2^k <= r) (seed : H ((r-1)/2)) : Tiled (4*(r*n)) := by
  have divides : Dvd.dvd (Nat.gcd (2*d) (2^k)) 2 := by
    have cop := (Nat.coprime_two_right.mpr odd).pow_right k
    exact (cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (2*d) (2^k))).dvd_of_dvd_mul_right
      (Nat.gcd_dvd_left (2*d) (2^k))
  have w : R (2*n) (2*r) := short.fit dyadic (dvd_mul_of_dvd_left divides r)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ fits)
  rw [show 4*(r*n) = 2*n*(2*r) by ring]
  exact duplicate w (transfer hr res (double seed))

/-- The existence and cost part of Farrell 2612.10590v1, Lemma 2.
    We use only the resulting labelled matrix. -/
def ShortWidth : Prop :=
  Exists fun start : Nat => Exists fun C : Nat =>
    forall {x k n e u Q : Nat}, 2 <= k -> Packets x k ->
    Dimensions x k start n e u Q ->
    (Exists fun a : Nat => Exists fun b : Nat => 0 < a /\ 0 < b /\ u+1 = a^2+b^2) ->
    Exists fun d : Nat => Odd d /\ d <= C*(B k)^2*(D k*e)^12 /\ R (2*n) (2*d)

/-- An arithmetic certificate. The packet index is fixed before choosing r. -/
def Cert (start C m : Nat) : Prop :=
  Exists fun X : Nat =>
    let k := Classical.choose (commonPackets (4*X))
    Exists fun r : Nat => Exists fun n : Nat =>
    Exists fun e : Nat => Exists fun u : Nat => Exists fun Q : Nat =>
    X <= m /\ m < 2*X /\ m = r*n /\ r.Prime /\ r <= 4*X /\
    Dvd.dvd (M k) (r-1) /\ Dimensions (4*X) k start n e u Q /\
    (Exists fun a : Nat => Exists fun b : Nat => 0 < a /\ 0 < b /\ u+1 = a^2+b^2) /\
    C*(B k)^2*(D k*e)^12 * 2^k <= r

private theorem twiceB (k : Nat) : Dvd.dvd (2*(2*2^k)) (M k) := by
  have h : k+1 <= 6*B k := by
    have z : k+1 < B k := Nat.lt_two_pow_self
    omega
  have hg : Dvd.dvd (2*2^k) (g k) := by
    rw [mul_comm 2, <- pow_succ]
    exact dvd_trans (Nat.pow_dvd_pow 2 h)
      (pow_dvd_pow_of_dvd (by decide : Dvd.dvd 2 16) (6*B k))
  exact dvd_trans (Nat.mul_dvd_mul_left 2 hg)
    (dvd_trans (dvd_mul_right _ (G k)) (dvd_mul_right _ (g k)))

/-- Assemble every certificate with the same threshold and cost. -/
theorem ofWidth (width : ShortWidth) :
    Exists fun start : Nat => Exists fun C : Nat =>
      forall m : Nat, Cert start C m -> Tiled (4*m) := by
  refine width.elim fun start hs => hs.elim fun C hw =>
    Exists.intro start (Exists.intro C ?_)
  intro m cert
  refine cert.elim fun X hx => ?_
  let k := Classical.choose (commonPackets (4*X))
  have pk := Classical.choose_spec (commonPackets (4*X))
  have packets : Packets (4*X) k := pk.2.2
  refine hx.elim fun r hr => hr.elim fun n hn => hn.elim fun e he =>
    he.elim fun u hu => hu.elim fun Q data => ?_
  have eq := data.2.2.1
  have pr := data.2.2.2.1
  have limit := data.2.2.2.2.1
  have res : Dvd.dvd (M k) (r-1) := data.2.2.2.2.2.1
  have dims : Dimensions (4*X) k start n e u Q := data.2.2.2.2.2.2.1
  have sq := data.2.2.2.2.2.2.2.1
  have room := data.2.2.2.2.2.2.2.2
  have big := dims.prime.two_le
  have small := dims.limit
  have pos := pr.two_le
  have div := (twiceB k).trans res
  have four : Dvd.dvd 4 (r-1) := dvd_trans (by
    rw [<- mul_assoc]
    exact dvd_mul_right _ _) div
  have half : Dvd.dvd (2*2^k) ((r-1)/2) := by
    refine div.elim fun a ha => ?_
    rw [ha, mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact dvd_mul_right _ _
  have widths : WidthsThrough (4*X) k := fun _ np nx =>
    Exists.intro k (And.intro le_rfl (packets.width np nx))
  have seed := widths.hadamard (by omega) (by omega) half
  refine (hw pk.1 packets dims sq).elim fun d hd => ?_
  rw [eq]
  exact join pr (by omega) hd.1 hd.2.2 (packets.width (by omega) (by omega))
    ((Nat.mul_le_mul_right _ hd.2.1).trans room) seed

end Young.Primes8p
