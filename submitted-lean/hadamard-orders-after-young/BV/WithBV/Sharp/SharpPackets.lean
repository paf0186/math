/- Source: codex-young-two, GolayProof, SharpPackets.lean. -/
import WithBV.Sharp.MeshData

/-! Exact Golay packet ranges used to start the two-product levels. -/

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Adaptive

def charge (a c d g : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => charge a c d g n + (a+(n+1)*d) + g + 1

theorem Plan.run {w a c d g : ℕ} (p : Plan w a c) (m : Mesh w d g)
    (n : ℕ) (hd : 0 < d := by decide) :
    Plan w (a+n*d) (charge a c d g n) := by
  induction n with
  | zero => simpa only [Nat.zero_mul, Nat.add_zero, charge] using p
  | succ n ih =>
    rw [charge]
    exact Plan.step ih m (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)

theorem initial : Golay.Packets 27 15 := by
  have p1 : Golay.Packets 1 1 := by
    intro n hn lt
    rw [show n = 1 by norm_num at lt; omega]
    exact packetAt_unit
  have p3 := direct (by decide) p1 mesh1_1_0 (by decide)
  have p7 := direct (by decide) p3 mesh3_4_1 (by decide)
  have p11 := direct (by decide) p7 mesh3_8_5 (by decide)
  exact direct (by decide) p11 mesh3_14_12 (by decide)

set_option exponentiation.threshold 4000
set_option maxRecDepth 4096

set_option maxHeartbeats 1000000 in
theorem small : Golay.Packets 1430 103 := by
  have p21 : Golay.Packets 48 21 := extend (by decide) initial
    ((Plan.start.run mesh3_8_5 1).run mesh3_13_10 1) (by decide +kernel)
  have p27 : Golay.Packets 79 27 := extend (by decide) p21
    (((Plan.start.run mesh3_4_1 1).run mesh3_13_10 1).run mesh3_14_12 1) (by decide +kernel)
  have p33 : Golay.Packets 120 33 := extend (by decide) p27
    ((Plan.start.run mesh3_13_10 1).run mesh3_14_12 2) (by decide +kernel)
  have p39 : Golay.Packets 171 39 := extend (by decide) p33
    ((((Plan.start.run mesh3_2_0 1).run mesh3_8_5 1).run mesh3_13_10 1).run mesh3_14_12 2)
    (by decide +kernel)
  have p45 : Golay.Packets 234 45 := extend (by decide) p39
    (((Plan.start.run mesh3_8_5 1).run mesh3_13_10 1).run mesh3_14_12 3) (by decide +kernel)
  have p51 : Golay.Packets 309 51 := extend (by decide) p45
    (((Plan.start.run mesh3_6_3 1).run mesh3_13_10 1).run mesh3_14_12 4) (by decide +kernel)
  have p57 : Golay.Packets 396 57 := extend (by decide) p51
    (((Plan.start.run mesh3_4_1 1).run mesh3_13_10 1).run mesh3_14_12 5) (by decide +kernel)
  have p63 : Golay.Packets 495 63 := extend (by decide) p57
    (((Plan.start.run mesh3_2_0 1).run mesh3_13_10 1).run mesh3_14_12 6) (by decide +kernel)
  have p69 : Golay.Packets 606 69 := extend (by decide) p63
    ((Plan.start.run mesh3_13_10 1).run mesh3_14_12 7) (by decide +kernel)
  have p75 : Golay.Packets 730 75 := extend (by decide) p69
    ((Plan.start.run mesh3_13_10 2).run mesh3_14_12 7) (by decide +kernel)
  have p79 : Golay.Packets 784 79 := extend (by decide) p75
    (((Plan.start.run mesh1_1_0 2).run mesh1_2_3 11).run mesh1_3_16 10) (by decide +kernel)
  have p85 : Golay.Packets 926 85 := extend (by decide) p79
    (((Plan.start.run mesh3_4_1 1).run mesh3_13_10 2).run mesh3_14_12 8) (by decide +kernel)
  have p91 : Golay.Packets 1081 91 := extend (by decide) p85
    (((Plan.start.run mesh3_2_0 1).run mesh3_13_10 1).run mesh3_14_12 10) (by decide +kernel)
  have p97 : Golay.Packets 1249 97 := extend (by decide) p91
    (((Plan.start.run mesh3_2_0 1).run mesh3_13_10 2).run mesh3_14_12 10) (by decide +kernel)
  exact extend (by decide) p97
    ((Plan.start.run mesh3_13_10 1).run mesh3_14_12 12) (by decide +kernel)


theorem base1391 : Golay.Packets 1391 103 :=
  fun n hn lt => small n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

theorem base3900 : Golay.Packets 3900 181 := by
  have p : Golay.Packets 1402 103 :=
    fun n hn lt => small n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
  have q := SmallMesh.follow SmallMesh.rest (by decide : 2 ≤ 1402) p SmallMesh.rest_ok
  rw [SmallMesh.rest_size] at q
  exact fun n hn lt => q n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))

end Young.Explicit.Adaptive
