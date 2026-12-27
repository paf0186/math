import WithBV.Review.Almost.Harmonic
import WithBV.Review.Almost.CRTCount
import WithBV.Review.Almost.ModelSum
import WithBV.PNTAP
import WithBV.SiegelWalfiszAP

open Real Finset
namespace Review.Combined
open Almost

theorem thetaPNT : Published.ThetaPNT := Young.Analytic.thetaPNT_all

theorem harmonic_class :
    ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ d L0 : ℕ, 1 ≤ d → 1 ≤ L0 → ((2 * d : ℕ) : ℝ) ≤ log (14 * Y) →
      Nat.Coprime (2 * L0 - 1) (2 * d) →
      0.007 / d.totient ≤ ∑ L ∈ (Lwin Y).filter (fun L => L % d = L0 % d), lam (2 * L - 1) / L :=
  Almost.harmonic_class Young.Analytic.siegelWalfiszAP thetaPNT

end Review.Combined
