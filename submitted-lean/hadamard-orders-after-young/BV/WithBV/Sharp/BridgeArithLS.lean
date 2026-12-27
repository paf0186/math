/- Source: claude-review-cutoff, BridgeArithLS.lean. -/
import WithBV.ArithSieve2
import WithBV.Sharp.ReviewSecond

/-! `ReviewSieve.ArithLS` from claude-lean-analytic's `Young.Sieve2.arith_large_sieve'`
(~/young-work/lean-analytic/lean/Young/Analytic/ArithSieve2.lean), checked against
that project's built oleans; same toolchain and Mathlib revision. -/

theorem ReviewSieve.arithLS_proved : ReviewSieve.ArithLS := by
  intro A M N Q hA hQ _ ω hω
  have h := Young.Sieve2.arith_large_sieve' A M hA hQ ω hω
  have e : ∀ q, ReviewSieve.hfac ω q = Young.Sieve2.hfac ω q := fun _ => rfl
  simpa [e] using h


/-- The explicit second moment in Appendices B and C. -/
theorem ReviewMoments.momentHyp : ReviewMoments.MomentHyp :=
  ReviewSecond.momentHyp_of_arithLS ReviewSieve.arithLS_proved
