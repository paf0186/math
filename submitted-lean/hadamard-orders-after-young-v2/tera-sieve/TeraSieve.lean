import TeraSieve.Estimate

/-! The interface for the untwisted case of arXiv:2610.03707v2, Lemma 6.2,
equation (6.7). The sharper estimates are `Sieve.untwisted` and
`Sieve.equal_cutoffs`. -/

open Real
noncomputable section
namespace Teravainen
open Sieve

private lemma error_le {k : Nat} {w X : Real} (hX : start k (size k) <= X)
    (hw : 0 < w) (hwc : w <= cutoff X) :
    exp (-(log X ^ (4/5 : Real))) <= 1 / w := by
  have h1 : 1 <= X := by linarith [(start_three k (size k)).trans hX]
  have hL := (threshold_one _ _).trans (ge_threshold hX)
  rw [<- error_pow h1, exp_neg, <- one_div]
  refine one_div_le_one_div_of_le hw (hwc.trans ?_)
  change exp (rootLog X) <= _
  apply exp_le_exp.mpr
  calc
    _ = rootLog X ^ 1 := by ring
    _ <= _ := by gcongr; norm_num

theorem mixedModels : MixedModels := by
  intro k _ e he
  let C := sieveCost k + eulerCost k * exp (cost k)
  have hC : 0 < C := add_pos_of_pos_of_nonneg (sieveCost_pos k)
    (mul_nonneg (eulerCost_nonneg k) (exp_pos _).le)
  refine Exists.intro C (And.intro hC (Exists.intro (start k (size k))
    (And.intro (start_three _ _) ?_)))
  intro X x N w z hX hx _ hN _ hw hwz hzc
  have hx' : 0 <= x := by
    have h : (0 : Real) <= x := by linarith [(start_three k (size k)).trans hX]
    exact_mod_cast h
  have hw' : 0 < w := by linarith
  have hc : common k w <= exp (cost k) := (le_abs_self _).trans (common_bound k w)
  have hb : sieveCost k * exp (-(log X ^ (4/5 : Real))) + eulerCost k * (common k w / w)
      <= C / w := by
    have ha := error_le hX hw' (hwz.trans hzc)
    refine (add_le_add (mul_le_mul_of_nonneg_left ha (sieveCost_pos k).le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hw'.le)
        (eulerCost_nonneg k))).trans ?_
    exact le_of_eq (by unfold C; ring)
  refine Exists.intro ((region k x N).card * common k w) ?_
  intro choice
  let t := fun v => if choice v then z else w
  have lo (v : Vertex k) : w <= t v := by unfold t; split <;> linarith
  have hi (v : Vertex k) : t v <= z := by unfold t; split <;> linarith
  exact (untwisted hX hx' he hN (by linarith : 1 <= w) hwz hzc lo hi).trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))

end Teravainen
