import OddPart.Taps
import ButsonTowers.ShortIntervalTheorem

/-! Adapter for the after-Young snapshot, built separately from the Mathlib-only library. -/
namespace OddPart
open ButsonTowers.ShortIntervalBound

theorem packetColumn {w q : Nat} [NeZero q] (p : PacketAt (w+1) q) :
    Nonempty (Column (2^w) q) := by
  cases p with | intro v p =>
  cases p with | intro pos p =>
  have e : w = v := Nat.succ.inj p.1
  subst v
  cases p.2 with | intro s cols =>
  exact column_of_taps s.taps (0,0) cols s.energy s.lags

theorem young31ii {w a g G u v : Nat}
    (pack : forall q, 0 < q -> 2*q <= a -> PacketAt (w+1) q)
    (hg : g = 16^(6*2^(w+1))) (hG : G = 64*g)
    (sum : 2*g*G*(2*a+1) = u+v) (hu : 2*g*G^2 <= u) :
    HasPair (g*(2*a+1)*G) ((v-1)/2) := by
  have cols : Columns (2^w) a :=
    fun q _ h => packetColumn (pack q (NeZero.pos _) h)
  exact cols.weigh (j:=2^(w+1)) (Nat.pow_pos (by decide))
    (by rw [hg, pow_succ' 2 w]; congr 1; ring) hG sum hu

end OddPart
#check OddPart.packetColumn
#check OddPart.young31ii
#print axioms OddPart.packetColumn
#print axioms OddPart.young31ii
