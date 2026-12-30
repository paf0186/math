import ReviewGreedy
import Young.ReviewGolay

/-! 2612.09452, Appendix A, item D, rows 7 and 8. -/

open ButsonTowers.ShortIntervalBound

namespace ReviewGreedy

theorem Len.packet {w n : Nat} (h : Len w n) : PacketAt w n := by
  induction h with
  | one => exact packetAt_unit
  | widen _ le ih => exact packetAt_widen le ih
  | prod _ _ ha hb =>
    exact packetAt_product (packetAt_widen (le_max_left _ _) ha)
      (packetAt_widen (le_max_right _ _) hb)
  | ins _ _ ha hb => exact packetAt_insert ha hb

theorem Pk.packet {w n : Nat} (h : Pk w 0 n) : PacketAt w n := by
  simpa using Len.packet h

end ReviewGreedy

theorem ReviewGolay.all_lengths (a b c : Nat) :
    PacketAt 1 (2^a * 10^b * 26^c) := by
  cases ReviewGolay.golay_exists a b c with
  | intro u hu =>
    cases hu with
    | intro v hv =>
      have hp : 0 < 2^a * 10^b * 26^c := by positivity
      let n := 2^a * 10^b * 26^c
      have e : n = n - 1 + 1 := (Nat.sub_add_cancel hp).symm
      have h := ReviewGolay.packetAt_golay hv.1 (n - 1) (hv.2.trans e)
      rwa [<- e] at h
