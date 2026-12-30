import Eight.StarCopy

/- Young 2612.10047, Sections 6.1 and 6.2. -/
noncomputable section
namespace Young.Eight.Rows
open OddPart Second ButsonTowers.ShortIntervalPacket ButsonTowers.ShortIntervalBound
open Intervals Young.Eight.Rows.Star

def band {m v l : Nat} [NeZero l] [NeZero m] (s : Certificate l v) (r : Nat)
    (le : l <= m) : Band (nbr s r (m:=m)) (2*l) :=
  { K := K s r m
    fac := Factor.mk (Intervals.entries s r le) (Intervals.tr s r)
      (by rw [Nat.cast_mul, Nat.cast_ofNat]; exact Intervals.gram s r)
    support := fun i j => (Intervals.mem s r i j).symm }

theorem channels_card (m k : Nat) [NeZero m] :
    Fintype.card (Ch m (k+2)) = 4*(2*B k*m) := by
  simp [Ch, Half, Axis, ZMod.card, B, pow_succ]
  ring

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
theorem starPacket : StarPacket := by
  intro x k n e u Q w _ P h first hw _ A B' conf
  let L := D k*e
  let d := L/2
  let t := (u+1)/2
  let l := d-t
  let j := d-u
  let m := d*j
  let q := Q-1
  have room : 100*(u+1) <= L := h.room
  have hu := h.enough
  have odd := h.oddU
  rw [Nat.odd_iff] at odd
  have hl : L = 2*d := h.half.symm
  have kt : 2*t = u+1 := by unfold t; omega
  have td : t < d := by omega
  have lt : t+l = d := by unfold l; omega
  have tj : t < j := by unfold j; omega
  have hj : j <= d := Nat.sub_le _ _
  have eq : q+1 = Q := Nat.sub_add_cancel h.positive
  have ord : Q*L = n+u := h.order
  have ql : q*L+L = n+u := by rw [<- Nat.succ_mul, Nat.succ_eq_add_one, eq, ord]
  have lx : L <= x := (Nat.le_mul_of_pos_left L h.positive).trans (ord.trans_le h.limit)
  have nz : NeZero L := NeZero.mk (by omega)
  have nd : NeZero d := NeZero.mk (by omega)
  have nj : NeZero j := NeZero.mk (by omega)
  have nt : NeZero t := NeZero.mk (by omega)
  have nl : NeZero l := NeZero.mk (by omega)
  have nm : NeZero m := NeZero.mk (Nat.mul_ne_zero nd.out nj.out)
  have dv : Dvd.dvd d m := dvd_mul_right _ _
  have jv : Dvd.dvd j m := dvd_mul_left _ _
  have dm := Intervals.small dv
  have lm : 2*t < m := by omega
  cases specialPacket P (by omega : 3 <= t) (by omega) with | intro s sp =>
  cases sp with | intro sp =>
  have long := packetAt_widen (by omega : k+1 <= k+2+1)
    (P l (by omega) (by omega))
  cases packet_of long with | intro W wc =>
  let G := Intervals.graph dv hl sp td lm
  let M := nbr W t (m:=m)
  let o := off (v:=k+2) jv (rfl : 2*j = 2*j)
  have r : Start.Layout L (2*j) (L-u) :=
    Start.Layout.mk (by unfold j; omega) (by omega)
  have size : 2*B k*m <= 2*B k*L^2 := by
    apply Nat.mul_le_mul_left
    rw [pow_two]
    exact Nat.mul_le_mul (by omega : d <= L) (by omega : j <= L)
  rw [<- kt]
  refine Exists.intro (2*B k*m) (And.intro size (Exists.intro (Ch m (k+2))
    (Exists.intro inferInstance (Exists.intro G ?_))))
  have big := broad first eq hl.symm (band W t (by omega : l <= m))
    (by omega) (by omega : q*L+2*l+1 = n)
  have p : 2 <= n-u-1 := h.prime.two_le
  have little := thin conf (band s 0 (by omega : t <= m)) (by omega) (by omega)
    (by omega : n-u-1+2*t = n) (by unfold j; omega : q*L+2*j = 2*w)
  exact Star.copy G r M o (by omega) (by omega : q*L+(L-u) = n)
    (channels_card m k) big little (inj W t dv hl wc lt.le)
    (omit_self dv hl lt W) (complement dv hl lt sp.cols wc)
    (inj s 0 jv rfl sp.cols (by omega))

end Young.Eight.Rows
