/- Source: claude-lean-analytic, Young/Explicit3/Helfgott.lean. -/
/-
Helfgott, "Minor arcs for Goldbach's problem", arXiv:1205.5252v4, Main Theorem,
stated as a hypothesis. Equations (1.1)-(1.4) of the paper; checked against the
raw text of the PDF (pages 2-3).
-/
import WithBV.Circle.VinogradovExpSum
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace Young.Explicit3

noncomputable section

/-- (1.4): `η₂(t) = 4 max(log 2 - |log 2t|, 0)`. -/
def eta2 (t : ℝ) : ℝ := 4 * max (Real.log 2 - |Real.log (2 * t)|) 0

/-- (1.1): `S_η(α, x) = ∑_n Λ(n) e(αn) η(n/x)`. Since `η₂(t) = 0` for `t ≥ 1`,
the terms with `n > x` vanish and the sum is finite. -/
def Seta (α x : ℝ) : ℂ :=
  ∑ n ∈ range (⌊x⌋₊ + 1), (Λ n : ℂ) * RHDirect.Vinogradov.e (α * n) * (eta2 (n / x) : ℂ)

/-- (1.3): `R_{x,t}`. -/
def Rx (x t : ℝ) : ℝ :=
  0.27125 * Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * x ^ ((1 : ℝ) / 3) / (2.004 * t))))
    + 0.41415

/-- (1.3): `L_{x,δ,q}`. -/
def Lx (x δ : ℝ) (q : ℕ) : ℝ :=
  min ((Real.log (δ ^ ((7 : ℝ) / 4) * (q : ℝ) ^ ((13 : ℝ) / 4)) + 80 / 9) / ((q.totient : ℝ) / q))
      ((5 / 6) * Real.log x + 50 / 9)
    + Real.log ((q : ℝ) ^ ((80 : ℝ) / 9) * δ ^ ((16 : ℝ) / 9)) + 111 / 5

/-- Helfgott's Main Theorem: for `x ≥ 2.16·10^20`, `2α = a/q + δ/x`, `q ≤ Q`,
`gcd(a, q) = 1`, `|δ/x| ≤ 1/(qQ)` with `Q = (3/4) x^(2/3)` and `δ₀ = max(2, |δ|/4)`:
(1.2) if `q ≤ x^(1/3)/6`, and the second bound if `q > x^(1/3)/6`. -/
def HelfgottMain : Prop :=
  ∀ x : ℝ, 2.16 * 10 ^ 20 ≤ x → ∀ (α δ : ℝ) (a : ℤ) (q : ℕ), 1 ≤ q →
    (q : ℝ) ≤ (3 / 4) * x ^ ((2 : ℝ) / 3) → Int.gcd a q = 1 →
    2 * α = a / q + δ / x → |δ / x| ≤ 1 / (q * ((3 / 4) * x ^ ((2 : ℝ) / 3))) →
    ((q : ℝ) ≤ x ^ ((1 : ℝ) / 3) / 6 →
      ‖Seta α x‖ ≤
        (Rx x (max 2 (|δ| / 4) * q) * Real.log (max 2 (|δ| / 4) * q) + 0.5) /
            Real.sqrt (max 2 (|δ| / 4) * q.totient) * x
          + 2.5 * x / Real.sqrt (max 2 (|δ| / 4) * q)
          + 2 * x / (max 2 (|δ| / 4) * q) * Lx x (max 2 (|δ| / 4)) q
          + 3.2 * x ^ ((5 : ℝ) / 6)) ∧
    (x ^ ((1 : ℝ) / 3) / 6 < q →
      ‖Seta α x‖ ≤ 0.2727 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2)
        + 1218 * x ^ ((2 : ℝ) / 3) * Real.log x)

end

end Young.Explicit3
