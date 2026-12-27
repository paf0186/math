import WithBV.PrimesClosed
import WithBV.Intermediate

/-!
The prime transfer works with arithmetic witnesses alone. At cofactor
scale X, the transfer needs the residue at the exponent chosen for x.
The restriction x <= X^3 keeps that exponent in the uniform range.
-/

open Filter Finset Real
open scoped Classical

namespace Review.Almost
open Young.Tuples Young.PrimesReview

theorem scale_on_cofactors (C : ℕ) : ∀ᶠ X : ℕ in atTop,
    ∀ x : ℕ, X ≤ x → x ≤ X^3 → (2 : ℝ) ^ scale C x ≤ log (log (X : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ev_scale C)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 1, ev_loglog_ge 2]
    with X hX X1 hl x Xx x3
  have X1' : (1 : ℝ) < X := by exact_mod_cast X1
  have x1 : (1 : ℝ) < x := by exact_mod_cast X1.trans_le Xx
  have lx : log (x : ℝ) ≤ 3 * log (X : ℝ) := by
    have l := log_le_log (by linarith : (0 : ℝ) < x) (by exact_mod_cast x3 : (x : ℝ) ≤ (X : ℝ)^3)
    rw [log_pow] at l
    norm_num at l
    exact l
  have ll := log_le_log (log_pos x1) lx
  rw [log_mul (by norm_num) (log_pos X1').ne'] at ll
  have aux : (2 : ℝ) ^ scale C x * 128 ≤ 2 ^ (8 * scale C x) + 128 := by
    exact_mod_cast (two_pow_aux (scale C x)).1
  linarith [hN x (hX.trans Xx), log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem tupleAt_mono : Increases TupleAt := by
  rintro n r s k hrs ⟨t, hn, valid, wt⟩
  exact ⟨t, hn, valid, wt.trans (Nat.mul_le_mul_left _ hrs)⟩

theorem IntermediateWidth.rareFailures (iw : IntermediateWidth) : RareFailures TupleAt := by
  intro C ε ep
  filter_upwards [iw ε ep, scale_on_cofactors C, eventually_ge_atTop 1]
    with X hx hs X1 x Xx x3 J fit
  refine le_trans ?_ (hx _ (hs x Xx x3))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, hb⟩ := mem_filter.mp hn
  obtain ⟨_, on, no⟩ := mem_filter.mp hb
  refine mem_filter.mpr ⟨hn, on, ?_⟩
  rintro ⟨t, hv, valid, wt⟩
  apply no
  refine ⟨t, hv, valid, ?_⟩
  have wb : (t.width : ℝ) ≤ 200 * Y x ^ 2 := by
    apply wt.trans
    have m := Y_mono X1 Xx
    have := Y_pos X
    gcongr
  have w : (t.width : ℝ) * 2 ^ scale C x ≤ 8 * (2 : ℝ)^J :=
    (mul_le_mul_of_nonneg_right wb (by positivity)).trans fit
  exact_mod_cast w

theorem IntermediateWidth.shiftedTuples (iw : IntermediateWidth) : ShiftedTuples :=
  transfer (ok := TupleAt) @tupleAt_mono youngLemma51 youngLemma52
    Young.Analytic.siegelWalfisz_li (bvPi_of_bv Young.Analytic.bv) iw.rareFailures

end Review.Almost
