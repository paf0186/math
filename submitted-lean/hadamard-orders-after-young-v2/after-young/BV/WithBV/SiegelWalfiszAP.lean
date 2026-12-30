/- Source: claude-lean-analytic, SiegelWalfiszAP.lean. -/
/-
Siegel-Walfisz in residue classes, from the character form and the
orthogonality step of kimihiro64/bombieri-vinogradov (Apache-2.0).
-/
import WithBV.BV
import BombieriVinogradov.Proof.WeightedBombieriVinogradov.CharacterReduction.Pointwise

open Finset
open scoped Classical

namespace Young.Analytic

/-- `ψ(x; N, a)`, the von Mangoldt sum over `n ≤ x` with `n ≡ a mod N`. -/
noncomputable def psiAP (x N : ℕ) (a : ZMod N) : ℝ :=
  ∑ n ∈ Icc 1 x, if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0

noncomputable def psi (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, ArithmeticFunction.vonMangoldt n

/-- For reduced `a` and `N ≤ (log x)^A`,
`|ψ(x;N,a) - ψ(x)/φ(N)| ≤ C x exp(-a' sqrt(log x)) + log N log x / log 2`. -/
theorem siegelWalfiszAP :
    ∃ c > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) {x : ℕ}, 2 ≤ x → (N : ℝ) ≤ Real.log x ^ A →
        |psiAP x N a - psi x / N.totient| ≤
          C * (x * Real.exp (-(c * Real.sqrt (Real.log x)))) +
            Real.log N * Real.log x / Real.log 2 := by
  obtain ⟨c, hc, sw⟩ := siegelWalfisz
  refine ⟨c, hc, fun A hA => ?_⟩
  obtain ⟨C, hC, h⟩ := sw A hA
  refine ⟨C, hC, fun {N} _ a {x} hx hN => ?_⟩
  have base := BombieriVinogradov.WeightedBombieriVinogradov.abs_psiProgression_sub_psiGlobal_div_totient_le
    (N := N) a (by omega : 0 < x)
  have tp : (0 : ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have t1 : (1 : ℝ) ≤ N.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  set B := C * (x * Real.exp (-(c * Real.sqrt (Real.log x))))
  have each : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ N)).erase 1,
      ‖BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N χ‖ ≤ B := by
    intro χ hχ
    exact h χ (ne_of_mem_erase hχ) hx hN
  have sum : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ N)).erase 1,
      ‖BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N χ‖ ≤ N.totient * B := by
    refine (sum_le_card_nsmul _ _ B each).trans ?_
    rw [nsmul_eq_mul]
    have card : ((univ : Finset (DirichletCharacter ℂ N)).erase 1).card ≤ N.totient := by
      refine (card_erase_le).trans (le_of_eq ?_)
      rw [card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have B0 : 0 ≤ B := by positivity
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) B0
  have logN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  have logx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have first : (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ N)).erase 1,
      ‖BombieriVinogradov.VaughanMeanValue.psiCharacterSum x N χ‖) / N.totient ≤ B := by
    rw [div_le_iff₀ tp]; linarith
  have second : Real.log N * Real.log x / (N.totient * Real.log 2) ≤
      Real.log N * Real.log x / Real.log 2 := by
    apply div_le_div_of_nonneg_left (by positivity) l2
    nlinarith
  exact base.trans (add_le_add first second)

end Young.Analytic
