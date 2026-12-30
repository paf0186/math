/- Source: claude-review-primes, Young/PrimesBVBridge.lean. -/
import WithBV.PrimesAssembly
import WithBV.ProgressionCount

/-!
# `BVPi` from the Bombieri-Vinogradov statement proved by kimihiro64

`Young.Analytic.BVStatement` (claude-lean-analytic, copied verbatim from
~/young-work/lean-analytic/lean/Young/Analytic/ProgressionCount.lean) is the
statement that `Young.Analytic.bv` proves from kimihiro64/bombieri-vinogradov.
-/

open Finset
namespace Young.PrimesReview
open scoped Classical

theorem ncard_class_one (x q : ℕ) :
    ({p : ℕ | p.Prime ∧ (p : ZMod q) = ((1 : (ZMod q)ˣ) : ZMod q) ∧ (p : ℝ) ≤ (x:ℝ)}.ncard : ℝ) =
      (piAP x q 1 : ℝ) := by
  unfold piAP
  rw [← Set.ncard_coe_finset]
  congr 2
  ext p
  simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_Icc, Units.val_one, Nat.cast_le]
  rw [show ((1:ZMod q)) = ((1:ℕ) : ZMod q) by simp, ZMod.natCast_eq_natCast_iff]
  constructor
  · rintro ⟨pr, md, le⟩; exact ⟨⟨pr.one_lt.le, le⟩, pr, md⟩
  · rintro ⟨⟨_, le⟩, pr, md⟩; exact ⟨pr, md, le⟩

theorem bvPi_of_bv (h : Young.Analytic.BVStatement) : BVPi := by
  obtain ⟨c, _, hc⟩ := h (1/4) (by norm_num) 2 (by norm_num)
  refine ⟨c, fun x hx => ?_⟩
  have hs := hc (x:ℝ) (by exact_mod_cast hx)
  rw [show ((2:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hs
  refine le_trans (sum_le_sum fun q hq => ?_) hs
  have q1 : 1 ≤ q := (mem_Icc.mp hq).1
  haveI : NeZero q := ⟨by omega⟩
  have e2 : ((Nat.primeCounting ⌊(x:ℝ)⌋₊ : ℕ) : ℝ) = (((Icc 1 x).filter Nat.Prime).card : ℝ) := by
    rw [Nat.floor_natCast, ← primesTo_card]; rfl
  refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove (1 : (ZMod q)ˣ))
  rw [ncard_class_one, e2]

end Young.PrimesReview
