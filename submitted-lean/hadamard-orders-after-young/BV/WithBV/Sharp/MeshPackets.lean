/- Source: young/mesh-2313, MeshPackets.lean. -/
import WithBV.Sharp.SmallMesh
import Young.Two.Top

/-!
# Exact packets from the two-product estimates

We use the level steps of Young.GolayLevels with the costs from SmallMesh.
For the residue input it is enough to use the least positive representative.
-/
open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.MeshPackets
open GolayLevels

set_option exponentiation.threshold 32000

theorem middle (h : Young.Window.BMOR12) : FewW (GoodW 551 6) (2 ^ 32000) := by
  have b : Golay.Packets 1391 137 := fun n hn lt =>
    SmallMesh.small n hn (lt.trans_le (Nat.pow_le_pow_right (by decide) (by decide)))
  have f0 : FewW (GoodW 137 0) 1391 := few_of_all (base_good le_rfl b)
  have f1 : FewW (GoodW 275 3) (2 ^ 22) :=
    level_step (by decide) (by decide) (Filler.twoProducts_first h) f0
      (base_good le_rfl b) (base_good (by decide) SmallMesh.strong3900)
  have eq : min (2 ^ 22) 3900 = 3900 := by decide
  exact level_step (by decide) (by decide) Filler.twoProducts_middle f1
    (by rw [eq]; exact base_good (by decide) SmallMesh.strong3900)
    (base_good (by decide) SmallMesh.strong3900)

theorem weak (h : Young.Window.BMOR12) : Balanced.WeakCost 1655 := by
  have m32 : min (2 ^ 32000) 3900 = 3900 :=
    Nat.min_eq_right ((show 3900 ≤ 2 ^ 12 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have hb : ∀ m, 0 < m → m < 2 ^ min (2 ^ 32000) 3900 → GoodW 551 6 m := by
    rw [m32]; exact base_good (by decide) SmallMesh.strong3900
  intro n hn lim
  have nl : n.log2 + 1 ≤ Balanced.cap := (Nat.log2_lt hn.ne').mpr lim
  by_cases sm : n.log2 + 1 ≤ 3900
  · exact base_good (D := 9) (by decide : 215 ≤ 1655) SmallMesh.strong3900
      n hn ((Nat.log2_lt hn.ne').mp sm)
  exact three_good (w := 551) (D := 6) (by decide) (by decide) hn (by omega)
    (Filler.threeProducts_cap (GoodW 551 6) (middle h) hb n hn (by omega) nl)

theorem residues {w : ℕ} (hw : 1 ≤ w) (weakCost : Balanced.WeakCost w) :
    Balanced.RepsAt w := by
  intro q R oq hp hi
  have eq : q % 2^R ≡ q [MOD 2^R] := Nat.mod_modEq _ _
  have odd : Odd (q % 2^R) := by
    rw [Nat.odd_iff]
    exact Eq.trans (eq.of_dvd (dvd_pow_self 2 (by omega))) (Nat.odd_iff.mp oq)
  have lim := Nat.mod_lt q (by positivity : 0 < 2^R)
  have bits := (Nat.log2_lt odd.pos.ne').mpr lim
  obtain ⟨e,he,p⟩ := weakCost _ odd.pos (lim.trans_le (Nat.pow_le_pow_right (by decide) hi))
  have r : Balanced.Rep q R 5 w e :=
    ⟨_,odd,eq,lim.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),p⟩
  exact r.raise hw (by omega)

theorem packets (h : Young.Window.BMOR12) : Golay.Packets Balanced.cap 3323 :=
  Balanced.finishAt (u := 1655) (w := 1659) (by decide) (weak h)
    (Balanced.shortAt (by decide : 377 ≤ 1655) (residues (by decide) (weak h)))

end Young.Explicit.MeshPackets
