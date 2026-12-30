import Masks.DistanceRows
import Masks.Basis
import Mathlib.Data.Nat.Choose.Bounds

/-! Counting supports of trades with few affected rows and columns. -/

namespace Masks

open Finset
open scoped Classical

noncomputable section

variable {n s d : Nat}

private def sides (n s : Nat) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard s

def smallSupports (n s d : Nat) : Finset (Mask n) :=
  ((sides n s).product (sides n s)).biUnion fun p => supports p.1 p.2 d

theorem card_of_mem_smallSupports {T : Mask n} (hT : Membership.mem (smallSupports n s d) T) :
    T.card = d := by
  cases mem_biUnion.mp hT
  rename_i p hp
  exact (support_spec hp.2).2

theorem mem_smallSupports {H Y : Mat n} (hH : H.IsHadamard) (hY : Y.IsHadamard)
    {R C : Finset (Fin n)} (hs : s <= n) (hr : R.card <= s) (hc : C.card <= s)
    (hRC : cells (delta H Y) <= R.product C) :
    Membership.mem (smallSupports n s (cells (delta H Y)).card) (cells (delta H Y)) := by
  have hs' : s <= (univ : Finset (Fin n)).card := by simpa
  cases exists_subsuperset_card_eq (subset_univ R) hr hs'
  rename_i A hA
  cases exists_subsuperset_card_eq (subset_univ C) hc hs'
  rename_i B hB
  have hsub := hRC.trans (product_subset_product hA.1 hB.1)
  apply mem_biUnion.mpr
  refine Exists.intro (A, B) (And.intro
    (mem_product.mpr (And.intro (mem_powersetCard.mpr hA.2) (mem_powersetCard.mpr hB.2))) ?_)
  exact mem_filter.mpr (And.intro (mem_powerset.mpr hsub) (Exists.intro (delta H Y)
    (And.intro (And.intro rfl (And.intro hsub
      (Exists.intro H (Exists.intro Y (And.intro hH (And.intro hY rfl)))))) rfl)))

private theorem card_smallSupports_le (hn : 0 < n) :
    (smallSupports n s d).card <= n ^ (2 * s) * (2 * n ^ 2 + 1) ^ (2 * (s * d / n)) := by
  refine card_biUnion_le.trans ?_
  let K := (2 * n ^ 2 + 1) ^ (2 * (s * d / n))
  let P := (sides n s).product (sides n s)
  have hp : (sides n s).card <= n ^ s := by
    simpa [sides, card_powersetCard] using Nat.choose_le_pow n s
  have hsum : P.sum (fun p => (supports p.1 p.2 d).card) <= P.sum (fun _p => K) := by
    apply sum_le_sum
    intro p hp
    have h := mem_product.mp hp
    exact count_supports sparseRows hn (mem_powersetCard.mp h.1).2 (mem_powersetCard.mp h.2).2 d
  have hP : P.card = (sides n s).card * (sides n s).card :=
    card_product _ _
  refine hsum.trans ?_
  rw [sum_const, smul_eq_mul, hP, two_mul, pow_add]
  exact Nat.mul_le_mul_right K (Nat.mul_le_mul hp hp)

/-- Proposition 3 of the masks entry, summed over both padded sides. -/
theorem smallSupports_le_pow (hn : 2 <= n) (hd : n <= d)
    (hsl : 64 * (s : Real) * Real.log n <= n) :
    (smallSupports n s d).card <= 2 ^ d := by
  apply (card_smallSupports_le (by omega)).trans
  let A : Real := 2 * (n : Real)^2 + 1
  let t := s * d / n
  have hn' : (2 : Real) <= n := by exact_mod_cast hn
  have hn0 : (0 : Real) < n := by linarith
  have hd' : (n : Real) <= d := by exact_mod_cast hd
  have hlogn : 0 <= Real.log (n : Real) := Real.log_nonneg (by linarith)
  have hloga : Real.log A <= 4 * Real.log (n : Real) := by
    have h2 : (4 : Real) <= (n : Real)^2 := by nlinarith
    have hA : A <= (n : Real)^4 := by
      unfold A
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (n : Real))]
    simpa [Real.log_pow] using Real.log_le_log (show 0 < A by dsimp [A]; positivity) hA
  have hlog2 : (1 : Real) / 2 <= Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : Real) < 2 by norm_num)
    norm_num at h
    exact h
  have htn : (t : Real) * n <= (s : Real) * d := by
    exact_mod_cast Nat.div_mul_le_self (s * d) n
  have htlog : 64 * (t : Real) * Real.log n <= d := by
    apply le_of_mul_le_mul_right _ hn0
    nlinarith only [mul_le_mul_of_nonneg_right htn hlogn,
      mul_le_mul_of_nonneg_left hsl (show 0 <= (d : Real) by positivity)]
  have hel : (2 * (s : Real)) * Real.log n + (2 * (t : Real)) * Real.log A <=
      (d : Real) * Real.log 2 := by
    nlinarith only [hsl, hd', htlog,
      mul_le_mul_of_nonneg_left hloga (show 0 <= (t : Real) by positivity),
      mul_le_mul_of_nonneg_left hlog2 (show 0 <= (d : Real) by positivity)]
  have hp : (n : Real) ^ (2 * s) * A ^ (2 * t) <= (2 : Real)^d := by
    apply (Real.log_le_log_iff (by dsimp [A]; positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by dsimp [A]; positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    exact hel
  unfold A t at hp
  exact_mod_cast hp

end

end Masks
