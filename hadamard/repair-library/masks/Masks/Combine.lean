import Masks.Degree
import Masks.BandSum
import Mathlib.Tactic.GCongr

namespace Masks.Degree
open Finset
noncomputable section

variable {n : Nat}

theorem packed_swap {M : Mask n} (h : Packed (swap M)) : Packed M := by
  cases h
  rename_i l hl
  cases hl
  rename_i a ha
  cases ha
  rename_i b hb
  have he : l * b * a = n := by rw [mul_right_comm, hb.2.2.2.1]
  refine Exists.intro l (Exists.intro b (Exists.intro a (And.intro hb.1
    (And.intro hb.2.2.1 (And.intro hb.2.1 (And.intro he ?_))))))
  cases hb.2.2.2.2
  rename_i f hf
  cases hf
  rename_i g hg
  refine Exists.intro g (Exists.intro f (And.intro hg.2.1 (And.intro hg.1 ?_)))
  intro i x y
  exact (mem_swap M).mp (hg.2.2 i y x)

/-- A uniform estimate for subgraphs in one orientation of one band. -/
def BandBound (n : Nat) : Prop :=
  forall (M : Mask n), Not (Packed M) -> forall R : Nat, maskScale n <= R ->
    R <= 2 * n -> forall (E : Mask n) (I J : Finset (Fin n)),
    E <= M -> E <= I.product J -> I.card <= R -> J.card <= R ->
    (forall i, R * degree E i <= 2 * M.card) ->
    (E.card : Real) <= bandCoefficient n R * M.card + bandRemainder n R

theorem combine (h : BandBound n) (M : Mask n) (hnp : Not (Packed M))
    (r J : Nat) (hr : maskScale n <= r) (hJ : n <= bandRadius r J)
    (hu : bandRadius r J <= 2 * n) :
    (M.card : Real) <= r^2 +
      2 * ((range J).sum (fun j => bandCoefficient n (bandRadius r (j+1))) * M.card +
        (range J).sum (fun j => bandRemainder n (bandRadius r (j+1)))) := by
  have aux (S : Mask n) (hs : Not (Packed S)) (j : Nat) (hj : j < J) :
      ((strip S (bandRadius r j)).card : Real) <=
        bandCoefficient n (bandRadius r (j+1)) * S.card +
          bandRemainder n (bandRadius r (j+1)) := by
    have lo : r <= bandRadius r (j+1) := Nat.le_mul_of_pos_left _ (by positivity)
    have hi : bandRadius r (j+1) <= 2 * n := le_trans
      (Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) hj)) hu
    have lt := hr.trans (Nat.cast_le.mpr lo)
    have he : bandRadius r (j+1) = 2 * bandRadius r j := by
      unfold bandRadius
      rw [pow_succ]
      ring
    rw [he] at lt hi
    rw [he]
    refine h S hs _ lt hi _ _ _ (strip_le S _) ?_ (high_card S _)
      (high_card (swap S) _) (strip_degree S _)
    exact le_trans (filter_subset _ _) (box_subset _ _)
  have hc := (Nat.cast_le.mpr (cover M r J hJ) : (M.card : Real) <= _)
  push_cast at hc
  apply le_trans hc
  apply add_le_add_right
  rw [sum_mul, <- sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro j hj
  have a := aux M hnp j (mem_range.mp hj)
  have b := aux (swap M) (fun h => hnp (packed_swap h)) j (mem_range.mp hj)
  rw [swap_card] at b
  linarith

theorem packing_of_band_bound {N : Nat}
    (h : forall n, N <= n -> 1 < n -> PowTwo n -> BandBound n) :
    exists (C : Real) (N : Nat), 0 < C /\ forall n : Nat, N <= n -> PowTwo n ->
      forall M : Mask n, C * (n : Real)^2 / (Real.log n)^2 < M.card -> Packed M := by
  cases bandSummation
  rename_i B hb
  cases hb.2
  rename_i N' hN
  refine Exists.intro (2*B) (Exists.intro (max N N') (And.intro (by linarith [hb.1]) ?_))
  intro n hn ht M hm
  by_contra hp
  have hf := hN n (le_trans (le_max_right _ _) hn)
  cases hf.2
  rename_i r hr
  cases hr
  rename_i J hj
  have hc := combine (h n (le_trans (le_max_left _ _) hn) hf.1 ht)
    M hp r J hj.1 hj.2.1 hj.2.2.1
  have hx := mul_le_mul_of_nonneg_right hj.2.2.2.1 (Nat.cast_nonneg M.card : (0 : Real) <= M.card)
  have he : 2 * B * (n : Real)^2 / Real.log n ^ 2 = 2 * B * maskScale n ^ 2 := by
    rw [maskScale, div_pow, mul_div_assoc]
  rw [he] at hm
  linarith [hj.2.2.2.2]

end
end Masks.Degree
