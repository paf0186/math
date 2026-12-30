/- Sources: claude-review-base, Final2.lean, and codex-young-cutoff,
   SixDensityCombined.lean. -/
import WithBV.Final
import WithBV.Circle.LinMain
import Young.Six.Top
import Young.SixWidths

namespace Young

/-- Young's Appendix A route using five smooth squares. -/
theorem Analytic.young_density_final2 (ds : AppendixA.DrappeauShaoSquares) : PositiveDensity :=
  Analytic.young_density_DS ds Linear.linearForms

/-- Positive lower density of odd parts and real Hadamard orders. -/
theorem positiveDensity_six : PositiveDensity :=
  A11.density_six_of_relative Six.six_products Linear.linearForms
    (Analytic.dyadicRelative 3) Sieve.weightedSieves

end Young
