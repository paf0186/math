/- Source: claude-lean-analytic, ReviewSW.lean, and claude-young-review,
   Review/Almost/Assembly.lean. We reuse WithBV.SiegelWalfiszAP. -/
import WithBV.Review.Lemma51
import Young.Three.Top
import WithBV.Review.Almost.Assembly
import WithBV.SiegelWalfiszAP

namespace Review.Combined
open Almost Published

theorem siegelWalfiszAP : SiegelWalfiszAP := Young.Analytic.siegelWalfiszAP

theorem intermediateWidth_of_lemma1 (y51 : YoungLemma51Two)
    (y52 : YoungLemma52One) (l1 : Lemma1Almost) (mod : Model) : IntermediateWidth :=
  intermediateWidth
    (replace_of (qpair y51) (holder1 y52) (fourth_of (forms18_of l1))) mod

theorem almostTuples_of_lemma1 (y51 : YoungLemma51Two)
    (y52 : YoungLemma52One) (l1 : Lemma1Almost) (mod : Model) : Young.Tuples.AlmostTuples :=
  Almost.almostTuples_of_lemma1 y51 y52 siegelWalfiszAP l1 mod

theorem six_doublings {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (y51 : YoungLemma51Two) (y52 : YoungLemma52One)
    (h18 : Forms18) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Almost.six_doublings_of_published smooth y51 y52 siegelWalfiszAP h18 mod

end Review.Combined

namespace Review.Combined
open Almost Published

theorem intermediateWidth (y52 : YoungLemma52One)
    (l1 : Lemma1Almost) (mod : Model) : IntermediateWidth :=
  intermediateWidth_of_lemma1 Young.Sieve.youngLemma51Two y52 l1 mod

theorem almostTuples (y52 : YoungLemma52One)
    (l1 : Lemma1Almost) (mod : Model) : Young.Tuples.AlmostTuples :=
  almostTuples_of_lemma1 Young.Sieve.youngLemma51Two y52 l1 mod

theorem six_doublings_of_lemma1 (y52 : YoungLemma52One)
    (l1 : Lemma1Almost) (mod : Model) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Young.Headlines.six_doublings Young.Six.threeLogSmooth150 (almostTuples y52 l1 mod)

end Review.Combined
