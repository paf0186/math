/- Source: claude-review-primes, Young/PrimesInputs.lean. -/
import Young.TupleCounts
import Young.Reciprocals

/-!
# External inputs for the prime-target count (primes.tex)

The natural-number sieve bounds are proved in WithBV.PrimesSieve.
WithBV.PrimesBVBridge derives BVPi from the library's prime-counting
form of Bombieri-Vinogradov. WithBV.Intermediate gives the matrix
widths from the uniform count of valid triples.
-/

open Finset Filter
namespace Young.PrimesReview
open scoped Classical

/-- Young's weight `G(k) = ∏_{p ∣ k} (1 + 4/p)` (Section 5 of 2612.08633). -/
noncomputable def G (k : ℤ) : ℝ := ∏ p ∈ k.natAbs.primeFactors, (1 + 4/(p:ℝ))

/-- Young, Lemma 5.1, case `j = 2`, restricted to naturals: in an interval of
`M ≥ 2` naturals, the number of `n` at which two nonproportional linear
polynomials with positive slopes take prime values larger than `M^(1/100)` is
`≪ M/(log M)^2 · G(a₁a₂(a₁b₂ - a₂b₁))`, with an absolute constant. -/
def YoungLemma51 : Prop :=
  ∃ C : ℝ, ∀ M s a₁ b₁ a₂ b₂ : ℕ, 2 ≤ M → 0 < a₁ → 0 < a₂ →
    (a₁:ℤ)*b₂ - a₂*b₁ ≠ 0 →
    (((Ico s (s+M)).filter fun n =>
        (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
        (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂).card : ℝ)
      ≤ C * M / Real.log M ^ 2 * G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁))

/-- Young, Lemma 5.2, case `j = 1`, `J = 1`, restricted to naturals: for fixed
`C, c₀ > 0` there are `K`, an exponent `e` and a threshold `Y₀` such that for
`Y ≥ Y₀`, a modulus `0 < m ≤ Y^(1/5)`, a class `c`, a polynomial `a x + b`
with `a > 0`, and any `z ≤ CY`, the sum of `G(x - z)` over `x ≤ CY`, `x ≠ z`,
`x ≡ c (mod m)` with `a x + b` prime and at least `c₀ Y`, is
`≤ K Y/(m log Y) G(a) G(m)^e`; the unweighted count (including `x = z`)
obeys the same bound. -/
def YoungLemma52 : Prop :=
  ∀ C c₀ : ℝ, 0 < C → 0 < c₀ → ∃ K : ℝ, ∃ e : ℕ, ∃ Y₀ : ℝ,
    ∀ (Y : ℝ) (m c a b z : ℕ), Y₀ ≤ Y → 0 < m → (m:ℝ) ≤ Y^(1/5:ℝ) → 0 < a →
      (z:ℝ) ≤ C*Y →
      (∑ x ∈ ((Icc 0 ⌊C*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            c₀*Y ≤ a*x+b ∧ x ≠ z), G ((x:ℤ) - z))
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e ∧
      ((((Icc 0 ⌊C*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            c₀*Y ≤ a*x+b).card : ℝ)
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e)

/-- The offset logarithmic integral `Li(x) = ∫_2^x dt/log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2:ℝ)..x, 1 / Real.log t

/-- `π(x; q, a)`: primes `p ≤ x` with `p ≡ a (mod q)`. -/
noncomputable def piAP (x q a : ℕ) : ℕ :=
  ((Icc 1 x).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card

/-- Bombieri-Vinogradov at the single point `y = x`: for every `A > 0` there
are `B, K` with
`∑_{q ≤ √x/(log x)^B} |π(x;q,a_q) - Li(x)/φ(q)| ≤ K x/(log x)^A`
for every choice of reduced classes `a_q`. The usual statement takes the
maximum over `y ≤ x` and over `a`, and uses `li`; `li - Li` is constant, and
`∑_{q ≤ Q} 1/φ(q) ≪ log x`, so this is a special case. -/
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B K : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ a : ℕ → ℕ,
    (∀ q, (a q).Coprime q) →
    ∑ q ∈ Icc 1 ⌊√(x:ℝ) / Real.log x ^ B⌋₊,
        |(piAP x q (a q) : ℝ) - Li x / (Nat.totient q : ℝ)|
      ≤ K * x / Real.log x ^ A

/-- Bombieri-Vinogradov at level `x^(1/4)` with main term `π(x)/φ(q)`, class one,
saving `(log x)^2`: a special case of the usual statement (any level below
`1/2`, any saving, maximum over reduced classes). -/
def BVPi : Prop :=
  ∃ K : ℝ, ∀ x : ℕ, 3 ≤ x →
    ∑ q ∈ Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊,
        |(piAP x q 1 : ℝ) - (((Icc 1 x).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)|
      ≤ K * x / Real.log x ^ 2

/-- Theorem 1 of almost.tex (the intermediate width statement), with `X`
restricted to naturals: for every `ε > 0` and all large `X`, all but `εX` odd
`n ∈ [X, 2X]` have `R(8n, b)` for some `b` with `ν₂(b) = 3` and
`b ≤ 200 Y²`, `Y = exp((log X)^(9/10))`. -/
def AlmostWidth : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    (((Icc X (2*X)).filter fun n => Odd n ∧
        ¬ ∃ b, R (8*n) b ∧ 8 ∣ b ∧ ¬ 16 ∣ b ∧
          (b:ℝ) ≤ 200 * Real.exp (Real.log X ^ (9/10:ℝ)) ^ 2).card : ℝ) ≤ ε * X

end Young.PrimesReview
