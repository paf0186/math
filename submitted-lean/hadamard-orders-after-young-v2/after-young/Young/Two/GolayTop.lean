/- Source: claude-six-products and codex-young-two, Young/Two/GolayTop.lean. -/
import Young.GolayLevels
import Young.Two.ThreeGood

/-!
# `Golay.Weak` with two.tex Section 5 discharged

`Golay.Weak` from the two golay base ranges and `TwoProducts` at the three levels;
`ThreeProducts (2^32000) cap` is `threeProducts_cap`.
-/

open ButsonTowers.ShortIntervalBound

namespace Young.Explicit.GolayLevels

theorem golay_weak_of_two (base1391 : ∀ n, 0 < n → n < 2 ^ 1391 → PacketAt 141 n)
    (base3900 : ∀ n, 0 < n → n < 2 ^ 3900 → PacketAt 277 n)
    (t1 : TwoProducts 1391 (2 ^ 22)) (t2 : TwoProducts (2 ^ 22) (2 ^ 32000))
    (t3 : TwoProducts (2 ^ 32000) Balanced.cap) : Golay.Weak :=
  golay_weak base1391 base3900 t1 t2 t3 Young.Filler.threeProducts_cap

end Young.Explicit.GolayLevels
