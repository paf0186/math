/- Source: claude-lean-analytic, Young/Analytic/Siegel.lean. -/
/-
Siegel's theorem, from kimihiro64/bombieri-vinogradov (Apache-2.0), which
follows Strombergsson's Theorems 16.1 and 16.2.
-/
import BombieriVinogradov.Proof.SiegelWalfisz.Siegel.LowerBound.Main
import BombieriVinogradov.Proof.SiegelWalfisz.Siegel.ZeroExclusion.Main

namespace Young.Analytic

/-- `L(1, χ) ≥ c(ε) q^(-ε)` for primitive real nonprincipal `χ` mod `q ≥ 3`. -/
theorem siegelLower :
    ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ q →
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → c * (q : ℝ) ^ (-ε) ≤ (χ.LFunction 1).re :=
  BombieriVinogradov.SiegelWalfisz.siegelLowerBound

/-- No real zero of `L(s, χ)` in `(1 - c(ε) q^(-ε), ∞)` for real nonprincipal `χ` mod `q`. -/
theorem siegelZeroFree :
    ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ^ 2 = 1 → χ ≠ 1 → ∀ t : ℝ, 1 - c * (q : ℝ) ^ (-ε) < t → χ.LFunction t ≠ 0 :=
  BombieriVinogradov.SiegelWalfisz.siegelZeroExclusion_nonprincipal

end Young.Analytic
