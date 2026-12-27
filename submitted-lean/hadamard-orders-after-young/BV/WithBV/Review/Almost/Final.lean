/- Source: claude-young-review, Review/Almost/Final.lean. -/
import WithBV.Review.Almost.Assembly
import WithBV.Review.Almost.ModelOf

/-!
# `AlmostTuples` with (model) discharged

The remaining hypotheses are Young's Lemmas 5.1 and 5.2, Siegel-Walfisz,
the prime number theorem for `theta`, Lemma 1 of almost.tex (from
Teravainen's Theorem 1.1) and (short) (from Khale's Theorem 1.1, the
zero-free region and Siegel's theorem).
-/

namespace Review.Almost

theorem almostTuples_of_short (y51 : Review.Published.YoungLemma51Two)
    (y52 : Review.Published.YoungLemma52One) (sw : Review.Published.SiegelWalfiszAP)
    (pnt : Review.Published.ThetaPNT) (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    Young.Tuples.AlmostTuples :=
  almostTuples_of_published y51 y52 sw (forms18_of_fromTwo l1) (model_of sh sw pnt)

/-- The H(64m) headline from the same inputs and `ThreeLogSmooth`. -/
theorem six_doublings_of_short {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (y51 : Review.Published.YoungLemma51Two) (y52 : Review.Published.YoungLemma52One)
    (sw : Review.Published.SiegelWalfiszAP) (pnt : Review.Published.ThetaPNT)
    (l1 : Lemma1AlmostFromTwo) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Young.Headlines.six_doublings smooth (almostTuples_of_short y51 y52 sw pnt l1 sh)

end Review.Almost
