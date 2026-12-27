/- Source: claude-young-review, Review/Almost/Assembly.lean. -/
import WithBV.Review.Almost.Top
import WithBV.Review.Almost.QPair
import WithBV.Review.Almost.Fourth
import Young.Headlines
import WithBV.Review.Almost.AuxSum
import WithBV.Review.Almost.Holder1
import WithBV.Review.Almost.Forms18Of

/-!
# `AlmostTuples` from the remaining inputs

Published: Young's Lemma 5.1 (`YoungLemma51Two`), Siegel-Walfisz
(`SiegelWalfiszAP`, proved in ~/young-work/lean-analytic), which gives
`AuxReciprocal` (`auxReciprocal`).
Young's Lemma 5.2 (`YoungLemma52One`) gives `Holder1` (`holder1`).
Still hypotheses: `Forms18` (Lemma 1 of almost.tex, from Teravainen's
Theorem 1.1) and `Model` (Sections 4 and 5: Khale, Siegel, Siegel-Walfisz).
-/

namespace Review.Almost

theorem almostTuples_of (y51 : Review.Published.YoungLemma51Two) (h1 : Holder1)
    (h18 : Forms18) (mod : Model) (aux : AuxReciprocal) : Young.Tuples.AlmostTuples :=
  almostTuples (intermediateWidth (replace_of (qpair y51) h1 (fourth_of h18)) mod) aux

/-- H(64m) for all but `o(x)` odd `m`, from the same inputs and
`ThreeLogSmooth` (young-lean's packet input). -/
theorem six_doublings_of {κ n₀ : ℕ} (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (y51 : Review.Published.YoungLemma51Two) (h1 : Holder1) (h18 : Forms18) (mod : Model)
    (aux : AuxReciprocal) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Young.Headlines.six_doublings smooth (almostTuples_of y51 h1 h18 mod aux)

/-- With `AuxReciprocal` discharged by Siegel-Walfisz. -/
theorem almostTuples_of_sw (y51 : Review.Published.YoungLemma51Two)
    (sw : Review.Published.SiegelWalfiszAP) (h1 : Holder1) (h18 : Forms18) (mod : Model) :
    Young.Tuples.AlmostTuples :=
  almostTuples_of y51 h1 h18 mod (auxReciprocal sw)

/-- `AlmostTuples` from published theorems (Young's Lemmas 5.1 and 5.2,
Siegel-Walfisz) and the two remaining deductions `Forms18` and `Model`. -/
theorem almostTuples_of_published (y51 : Review.Published.YoungLemma51Two)
    (y52 : Review.Published.YoungLemma52One) (sw : Review.Published.SiegelWalfiszAP)
    (h18 : Forms18) (mod : Model) : Young.Tuples.AlmostTuples :=
  almostTuples_of_sw y51 sw (holder1 y52) h18 mod

/-- The H(64m) headline from the same inputs and `ThreeLogSmooth`. -/
theorem six_doublings_of_published {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (y51 : Review.Published.YoungLemma51Two) (y52 : Review.Published.YoungLemma52One)
    (sw : Review.Published.SiegelWalfiszAP) (h18 : Forms18) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Young.Headlines.six_doublings smooth (almostTuples_of_published y51 y52 sw h18 mod)

/-- `AlmostTuples` with `Forms18` reduced to Lemma 1 of almost.tex. -/
theorem almostTuples_of_lemma1 (y51 : Review.Published.YoungLemma51Two)
    (y52 : Review.Published.YoungLemma52One) (sw : Review.Published.SiegelWalfiszAP)
    (l1 : Lemma1Almost) (mod : Model) : Young.Tuples.AlmostTuples :=
  almostTuples_of_published y51 y52 sw (forms18_of l1) mod

end Review.Almost
