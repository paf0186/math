/-
Bridge to kimihiro64/bombieri-vinogradov (Apache-2.0), commit
7a174830, built against the same Lean 4.33.1 and Mathlib
0df444a as this library. The theorems used here are proved there; the
statements below restate them with Mathlib objects only.
-/
import WithBV.ProgressionCount
import Young.Headlines
import BombieriVinogradov.Assembly.PrimeCountingConversion.Main
import BombieriVinogradov.Assembly.SiegelWalfisz.Main
import BombieriVinogradov.Proof.LargeSieve.CharacterReduction

open Filter Finset
open scoped Classical

namespace Young.Analytic

theorem bv : BVStatement :=
  BombieriVinogradov.PrimeCountingConversion.weighted_to_prime_counting

theorem progressionCount : Results.ProgressionCount := progressionCount_of_bv bv

/-- Siegel-Walfisz for nonprincipal characters of modulus at most `(log x)^A`. -/
theorem siegelWalfisz :
    ∃ a > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ {x : ℕ}, 2 ≤ x →
        (N : ℝ) ≤ Real.log x ^ A →
          ‖∑ n ∈ Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ n‖ ≤
            C * (x * Real.exp (-(a * Real.sqrt (Real.log x)))) := by
  obtain ⟨a, ha, h⟩ := BombieriVinogradov.SiegelWalfisz.siegel_walfisz
  refine ⟨a, ha, fun A hA => ?_⟩
  obtain ⟨C, hC, hb⟩ := h A hA
  exact ⟨C, hC, fun χ hχ x hx hN => hb χ hχ hx hN⟩

/-- The multiplicative large sieve over primitive characters, constant 36. -/
theorem characterLargeSieve (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter
            DirichletCharacter.IsPrimitive,
          ‖∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : ZMod q)‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  exact BombieriVinogradov.LargeSieve.characterLargeSieveNat M N Q a hQ

/-- `Headlines.primes_one_mod_64_of_shiftedTuples` with ProgressionCount discharged. -/
theorem primes_one_mod_64 {κ n₀ : ℕ} (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (counts : Tuples.ShiftedTuples) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      (((Results.progression x).filter fun p => ¬H (4*p)).card:ℝ) ≤
        ε*(Results.progression x).card :=
  Headlines.primes_one_mod_64_of_shiftedTuples smooth counts progressionCount

end Young.Analytic
