module

public import Levels.Completion.Counterexample.Data
public import Levels.Completion.Pattern

/-! Every sign choice for the order 32 example has a short odd vector. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample

def truth (c : Cube) : Nat :=
  Pattern.cells c.care c.bits 16 ||| Pattern.cells c.care (c.bits ^^^ c.care) 16

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem truthChecked : Pattern.table truth cubes = 2^(2^16)-1 := by decide +kernel

attribute [local irreducible] Pattern.table

theorem shortOdd_all (s : I -> Bool) : ShortOdd V U s := by
  let sb (j : Nat) : Bool := if hj : j < 16 then s (Fin.mk j hj) else false
  have hs (i : I) : sb i = s i := by simp [sb, i.isLt]
  cases Pattern.covers (n := 16) (f := truth) (xs := cubes) truthChecked sb with
  | intro c h =>
    have hc : c.Check V U := of_decide_eq_true (List.all_eq_true.mp cubesChecked _ h.1)
    have ht := h.2
    rw [truth, Nat.testBit_or, Bool.or_eq_true] at ht
    rcases ht with ht | ht
    . exact Cube.sound hc fun i hi =>
        (hs i).symm.trans (Pattern.inside sb c.care c.bits 16 ht i i.isLt hi)
    apply shortOdd_not
    apply Cube.sound hc
    intro i hi
    have e := Pattern.inside sb c.care (c.bits ^^^ c.care) 16 ht i i.isLt hi
    rw [hs i, Nat.testBit_xor, hi] at e
    cases hb : c.bits.testBit i <;> simp [hb] at e <;> simp [e]

end NearMiss.Levels.Completion.Counterexample
