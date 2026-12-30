import Eight.Arithmetic
import Eight.Skew
import OddPart.Taps

/- Young 2612.10047, Lemma 3.1. The fixed column supplies both colours. -/
namespace Young.Eight
open OddPart

variable {x k a n e u v : Nat}

theorem Packets.columns (P : Packets x k) (ha : a <= x) : Columns (2^k) a := by
  intro q _ hq
  cases P q (NeZero.pos _) (by omega) with | intro j h =>
  cases h with | intro nz h =>
  have eq : k = j := Nat.succ.inj h.1
  subst j
  cases h.2 with | intro s col =>
  exact column_of_taps s.taps (0, 0) col s.energy s.lags

theorem masks_size (k : Nat) : 3*(2*2^k+B k) = 6*B k := by
  rw [B, pow_succ]; ring

theorem Packets.skew (P : Packets x k) (pos : 0 < n) (nx : n <= x)
    (dv : Dvd.dvd (g k) n) : HasPair n (n-1) := by
  apply conference_of_masks pos nx dv
  intro a ha
  have h := (P.columns (by omega : a <= x)).split (by unfold B; positivity : 0 < B k)
    (x := 0) (y := 0) (by omega)
  rw [masks_size] at h
  exact h.map (fun s => s.m)

theorem Packets.weighted (P : Packets x k) (oe : Odd e)
    (le : D k*e <= x) (sum : D k*e = u+v) (hu : 2*g k*(G k)^2 <= u) :
    HasPair (D k*e / 2) ((v-1)/2) := by
  have he : e <= x := (Nat.le_mul_of_pos_left e
    (by unfold D G g; positivity : 0 < D k)).trans le
  cases oe with | intro a eq =>
  subst e
  have cols := P.columns (by omega : a <= x)
  have size : D k*(2*a+1) / 2 = g k*(2*a+1)*G k := by
    rw [show D k*(2*a+1) = 2*(g k*(2*a+1)*G k) by unfold D; ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [size]
  exact cols.weigh (by unfold B; positivity : 0 < B k)
    (by rw [masks_size]; rfl) rfl sum hu

end Young.Eight
