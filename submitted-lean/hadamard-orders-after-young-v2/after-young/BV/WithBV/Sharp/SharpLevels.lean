/- Source: codex-young-two, GolayProof, SharpLevels.lean. -/
import WithBV.Sharp.SharpPackets
import WithBV.Sharp.PublishedTheta
import WithBV.Sharp.MeshResidues

/-! The level argument of MeshPackets and MeshResidues with the new base costs. -/

open Young.Explicit Young.Explicit.GolayLevels ReviewCutoff
open ButsonTowers.ShortIntervalBound
namespace Young.Published

set_option exponentiation.threshold 32000

theorem middle (bmor : BMORTheorem12) : FewW (GoodW 415 6) (2 ^ 32000) := by
  have f0 : FewW (GoodW 103 0) 1391 := few_of_all (base_good le_rfl Adaptive.base1391)
  have f1 : FewW (GoodW 207 3) (2 ^ 22) :=
    level_step (by decide) (by decide) (twoProducts_first bmor) f0
      (base_good le_rfl Adaptive.base1391) (base_good (by decide) Adaptive.base3900)
  have eq : min (2 ^ 22) 3900 = 3900 := by decide
  exact level_step (by decide) (by decide) Filler.twoProducts_middle f1
    (by rw [eq]; exact base_good (by decide) Adaptive.base3900)
    (base_good (by decide) Adaptive.base3900)

theorem initialGood : ∀ m, 0 < m → m < 2 ^ min (2 ^ 32000) 3900 → GoodW 415 6 m := by
  have eq : min (2 ^ 32000) 3900 = 3900 :=
    Nat.min_eq_right ((show 3900 ≤ 2 ^ 12 by norm_num).trans
      (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  rw [eq]
  exact base_good (by decide) Adaptive.base3900

theorem few (bmor : BMORTheorem12) : Two.FewAt 831 := by
  have f : FewW (GoodW 831 9) Balanced.cap :=
    level_step (by decide) (by decide) Filler.twoProducts_cap (middle bmor)
      initialGood (base_good (by decide) Adaptive.base3900)
  exact f

theorem weak (bmor : BMORTheorem12) : Balanced.WeakCost 1247 := by
  intro n hn lim
  have nl : n.log2 + 1 ≤ Balanced.cap := (Nat.log2_lt hn.ne').mpr lim
  by_cases sm : n.log2 + 1 ≤ 3900
  · exact base_good (D := 9) (by decide : 181 ≤ 1247) Adaptive.base3900
      n hn ((Nat.log2_lt hn.ne').mp sm)
  exact three_good (w := 415) (D := 6) (by decide) (by decide) hn (by omega)
    (Filler.threeProducts_cap (GoodW 415 6) (middle bmor) initialGood n hn (by omega) nl)

theorem short (bmor : BMORTheorem12) : Balanced.ShortAt 835 :=
  Balanced.shortAt (by decide : 377 ≤ 831) (MeshResidues.reps (by decide) (few bmor))

theorem packets (bmor : BMORTheorem12) : Golay.Packets Balanced.cap 2091 :=
  Balanced.finishAt (u := 1247) (w := 835) (by decide) (weak bmor) (short bmor)

end Young.Published
