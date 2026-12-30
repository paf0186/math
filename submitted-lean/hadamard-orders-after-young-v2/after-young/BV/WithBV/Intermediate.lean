import WithBV.PrimesInputs
import WithBV.Review.Almost.AuxSum
import WithBV.SiegelWalfiszAP

/-!
The intermediate assertion of almost.tex controls triples in every
large dyadic interval. The two transfers use different parts of it.
The prime transfer uses the actual matrix width and its 2-adic valuation.
The odd-order transfer uses the residue condition and the auxiliary sum.
-/

open Filter Finset Real ButsonTowers.ShortIntervalLengths
open scoped Classical

namespace Review.Almost

theorem scale_le_loglog (C : ℕ) : ∀ᶠ X : ℕ in atTop,
    (2 : ℝ) ^ Young.Tuples.scale C X ≤ log (log (X : ℝ)) := by
  filter_upwards [ev_scale C, ev_loglog_ge 2] with X h hl
  have aux : (2 : ℝ) ^ Young.Tuples.scale C X * 128 ≤
      2 ^ (8 * Young.Tuples.scale C X) + 128 := by
    exact_mod_cast (two_pow_aux (Young.Tuples.scale C X)).1
  linarith

theorem IntermediateWidth.almostTuples (iw : IntermediateWidth) :
    Young.Tuples.AlmostTuples :=
  Review.Almost.almostTuples iw (auxReciprocal Young.Analytic.siegelWalfiszAP)

theorem IntermediateWidth.almostWidth {κ n₀ : ℕ} (iw : IntermediateWidth)
    (smooth : ThreeLogSmooth κ n₀) : Young.PrimesReview.AlmostWidth := by
  obtain ⟨C, w⟩ := Young.Tuples.widths_scale smooth
  intro ε hε
  filter_upwards [iw ε hε, scale_le_loglog C] with X hx hscale
  refine le_trans ?_ (hx _ hscale)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hn, on, no⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hn, on, ?_⟩
  rintro ⟨t, rfl, valid, wt⟩
  have nx := (mem_Icc.mp hn).2
  exact no ⟨t.width, Young.Tuples.width_of_valid (w X) (by omega) valid,
    dvd_mul_right 8 _, valid.widthVal, wt⟩

end Review.Almost

namespace Young.PrimesReview
open _root_.Review.Almost

/-- The width assertion of almost.tex also suffices when no prime triple is supplied. -/
theorem AlmostWidth.almostCounts {κ n₀ : ℕ} (aw : AlmostWidth)
    (smooth : ThreeLogSmooth κ n₀) : Results.AlmostCounts := by
  obtain ⟨C, w⟩ := Tuples.widths_scale smooth
  have hc := auxiliary_count
    (fun n _ X => ∃ b, R (8*n) b ∧ 8 ∣ b ∧ ¬16 ∣ b ∧ (b : ℝ) ≤ 200 * Y X ^ 2)
    (fun n p k => ∃ b, R (8*n) b ∧ ¬16 ∣ b ∧ b*2^k ≤ 8*p)
    (by
      intro η hη
      filter_upwards [aw η hη] with X hx
      exact fun _ _ => hx)
    (by
      rintro n k X p ⟨b, hb, _, val, wt⟩ fit
      refine ⟨b, hb, val, ?_⟩
      exact_mod_cast (mul_le_mul_of_nonneg_right wt (by positivity : (0 : ℝ) ≤ 2^k)).trans fit)
    (auxReciprocal Analytic.siegelWalfiszAP) C
  intro ε hε
  filter_upwards [hc ε hε] with x hx
  obtain ⟨P, large, good⟩ := hx
  exact ⟨Tuples.scale C x, P, w x, large, good⟩

end Young.PrimesReview
