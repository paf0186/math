/- Source: claude-young-review, Review/Lemma1/Tera.lean. -/
import WithBV.Review.Lemma1.Transfer

/-!
# Teravainen's Theorem 1.1, stated as a Prop

arXiv:2610.03707v2, "Quantitative Gowers uniformity of the primes in
intervals of length X^{5/8+eps}", Theorem 1.1 and the definitions before
it on page 1 (quoted in ~/young-review/LEMMA1.md section 1.1).

* `cramer w n`: `Lambda_w(n) = P(w)/phi(P(w)) 1_{(n, P(w)) = 1}`, with
  `P(w) = prod_{p <= w} p = primorial (floor w)`.
* `SiegelZero c0 w`: a level `w` Siegel zero, a real zero `beta >= 1 - c0/log w`
  of `L(s, chi)` for a primitive real character `chi` modulo `q <= w`.
* `siegelModel c0 w n`: `Lambda~_w(n) = Lambda_w(n)(1 - chi(n) n^(beta-1))`
  when a level `w` Siegel zero exists, `Lambda_w(n)` otherwise. The paper
  notes that by Landau-Page there is at most one such pair; the Lean
  definition picks one when one exists, which is the same thing.
* `gZ k f` (Transfer.lean): the integer Gowers sum, whose `2^k`-th root is
  `||f||_{U^k(Z)}`; `normI k X H f` is the normalized interval norm on
  `(X, X+H]`.

`TeravainenThm11` fixes the absolute constant `c0` first, then says: for
every integer `k >= 2` and `eps > 0` there are `c = c(k, eps) > 0` and an
implied constant `C` such that `2 <= X^{5/8+eps} <= H <= X` and
`2 <= w <= exp((log X)^{1/10})` give
`||Lambda - Lambda~_w||_{U^k(X,X+H]} <= C (w^{-a_k} + exp(-(log X)^c))`,
`a_k = 2^{-k-2}`.
-/

open Finset Real ComplexConjugate

namespace Review.Lemma1

/-- `P(w) = prod_{p <= w} p`. -/
noncomputable def Pw (w : ℝ) : ℕ := primorial ⌊w⌋₊

/-- The Cramer model `Lambda_w`. -/
noncomputable def cramer (w : ℝ) (n : ℕ) : ℝ :=
  if Nat.Coprime n (Pw w) then (Pw w : ℝ) / ((Pw w).totient : ℝ) else 0

/-- A level `w` Siegel zero (Teravainen, page 1). -/
structure SiegelZero (c0 w : ℝ) where
  q : ℕ
  nz : NeZero q
  χ : DirichletCharacter ℂ q
  prim : χ.IsPrimitive
  real : χ ^ 2 = 1
  qw : (q : ℝ) ≤ w
  β : ℝ
  hβ : 1 - c0 / Real.log w ≤ β
  zero : χ.LFunction (β : ℂ) = 0

open Classical in
/-- The Siegel model `Lambda~_w`. -/
noncomputable def siegelModel (c0 w : ℝ) (n : ℕ) : ℂ :=
  if h : Nonempty (SiegelZero c0 w) then
    (cramer w n : ℂ) * (1 - h.some.χ (n : ZMod h.some.q) * (n : ℂ) ^ ((h.some.β : ℂ) - 1))
  else (cramer w n : ℂ)

/-- `Lambda - Lambda~_w` on the integers (zero at `n <= 0`). -/
noncomputable def diffT (c0 w : ℝ) (n : ℤ) : ℂ :=
  if 0 < n then (ArithmeticFunction.vonMangoldt n.toNat : ℂ) - siegelModel c0 w n.toNat else 0

/-- The indicator of `(X, X + H]`. -/
noncomputable def ind (X H : ℝ) (n : ℤ) : ℂ := if X < n ∧ (n : ℝ) ≤ X + H then 1 else 0

/-- The normalized interval Gowers norm `||f||_{U^k(X, X+H]}`. -/
noncomputable def normI (k : ℕ) (X H : ℝ) (f : ℤ → ℂ) : ℝ :=
  (gZ k (fun n => f n * ind X H n)).re ^ (1 / 2 ^ k : ℝ) /
    (gZ k (ind X H)).re ^ (1 / 2 ^ k : ℝ)

/-- Teravainen, Theorem 1.1 (arXiv:2610.03707v2). -/
def TeravainenThm11 : Prop :=
  ∃ c0 > (0 : ℝ), ∀ k : ℕ, 2 ≤ k → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ X H w : ℝ, 2 ≤ X ^ (5 / 8 + ε) → X ^ (5 / 8 + ε) ≤ H → H ≤ X →
      2 ≤ w → w ≤ Real.exp (Real.log X ^ (1 / 10 : ℝ)) →
      normI k X H (diffT c0 w) ≤ C * (w ^ (-((2 : ℝ) ^ (-(k : ℝ) - 2))) +
        Real.exp (-(Real.log X ^ c)))

/-- Siegel's theorem as proved in Lean by claude-lean-analytic
(`Young.Analytic.siegelZeroFree`, from kimihiro64/bombieri-vinogradov): no
real zero of `L(s, chi)` in `(1 - c(eps) q^(-eps), oo)` for real
nonprincipal `chi` modulo `q`. Stated here verbatim; discharged in the
combined BV tree. -/
def SiegelZeroFree : Prop :=
  ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ^ 2 = 1 → χ ≠ 1 → ∀ t : ℝ, 1 - c * (q : ℝ) ^ (-ε) < t → χ.LFunction t ≠ 0

end Review.Lemma1
