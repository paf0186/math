import Young.TwoDefs

open ButsonTowers.ShortIntervalBound

namespace Young.Explicit.Two

theorem insert_good_at {w r s q y P m : ℕ} (_lo : 100000 ≤ s) (eq : q = P + 2^(s/16)*m)
    (yl : 1 ≤ y) (yh : y ≤ 32) (ml : m.log2+1 ≤ s) (pp : PacketAt r (2^3*P))
    (good : GoodAt w m) : PacketAt (w+r+11) (16*q+y) := by
  obtain ⟨e,he,pm⟩ := good
  have eR : e ≤ s/16+2 := by omega
  have big := Greedy.packetAt_pow_mul (s/16+2-e) pm
  rw [← mul_assoc,← pow_add,show s/16+2-e+e = 2+s/16 by omega,pow_add,
    mul_assoc] at big
  have p8 := packetAt_insert big pp
  rw [show 2*(2^2*(2^(s/16)*m))+2^3*P = 8*q by rw [eq]; ring] at p8
  have py : PacketAt 9 y := by
    rcases Nat.lt_or_ge y 32 with lt|ge
    · exact Balanced.binary_small (k := 5) (by omega) (by omega) (by simpa using lt)
    · rw [show y = 2^5 by omega]
      exact packetAt_widen (by omega) (Greedy.packetAt_two_pow 5)
  have := packetAt_insert p8 py
  rw [show 2*(8*q)+y = 16*q+y by ring] at this
  exact this

theorem insert_good {s q y P m : ℕ} (_lo : 100000 ≤ s) (eq : q = P + 2^(s/16)*m)
    (yl : 1 ≤ y) (yh : y ≤ 32) (ml : m.log2+1 ≤ s) (pp : PacketAt 925 (2^3*P))
    (good : Good m) : PacketAt 2775 (16*q+y) := by
  exact insert_good_at (w := 1839) (r := 925) _lo eq yl yh ml pp good

end Young.Explicit.Two
