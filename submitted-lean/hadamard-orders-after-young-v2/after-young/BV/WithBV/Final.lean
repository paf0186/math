/- Source: claude-review-base, Final.lean. -/
import Young.A11
import Young.WS.Final
import WithBV.Dyadic
import Young.DrappeauShao

/-! Young 2612.08633, Theorem 1.1, along the paper's Appendix A route, with
Siegel-Walfisz (via kimihiro64/bombieri-vinogradov, ported by
claude-lean-analytic and codex-young-lean) and the Section 5-6 sieve
(`Young.Sieve.weightedSieves`) discharged. The remaining inputs are
Drappeau-Shao (`FiveLogSmooth`) and the Green-Tao count (`LinearForms`). -/

namespace Young.Analytic

theorem young_density_final {κ n₀ : ℕ} (hκ : 1 ≤ κ)
    (five : AppendixA.FiveLogSmooth κ n₀) (linear : LinearForms) : PositiveDensity :=
  A11.density_of_relative hκ five linear (dyadicRelative 3) Sieve.weightedSieves

/-- Theorem 1.1 from the stated Drappeau-Shao theorem (k = 2, s = 5) and the
Green-Tao complexity-one count. -/
theorem young_density_DS (ds : AppendixA.DrappeauShaoSquares) (linear : LinearForms) :
    PositiveDensity := by
  obtain ⟨κ, n₀, hκ, five⟩ := AppendixA.fiveLogSmooth_of_drappeauShao ds
  exact young_density_final hκ five linear

end Young.Analytic
