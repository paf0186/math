/- Source: claude-young-review, Review/Published.lean. -/
import WithBV.Review.Elementary
import Mathlib.NumberTheory.Chebyshev

/-!
# Published theorems used as hypotheses

Each `Prop` restates a published result; the source and any difference
from print are noted. Nothing here is proved.
-/

open Finset

namespace Review.Published

/-- Young, hexagon 2612.08633v1, Lemma 5.1, case `j = 2`: in an interval of
`M >= 2` consecutive integers, the number of `x` at which both
`a1 x + b1` and `a2 x + b2` (`a_i > 0`, nonproportional) are primes larger
than `M^(1/100)` is `<< M/(log M)^2 G(K)`, `K = a1 a2 (a1 b2 - a2 b1)`.
Print says "interval of length M"; this is the case of `M` consecutive
integers, which the printed statement covers. -/
def YoungLemma51Two : Prop :=
  ∃ C > (0 : ℝ), ∀ (a1 b1 a2 b2 s : ℤ) (M : ℕ), 0 < a1 → 0 < a2 →
    a1 * b2 - a2 * b1 ≠ 0 → 2 ≤ M →
    (((Ico s (s + M)).filter fun x =>
        (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 ∧
        (a2 * x + b2).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a2 * x + b2).card : ℝ) ≤
      C * ((M : ℝ) / Real.log M ^ 2) * Review.Elementary.G (a1 * a2 * (a1 * b2 - a2 * b1)).natAbs

/-- Young, Lemma 5.1, case `j = 1` (`K = a1`). -/
def YoungLemma51One : Prop :=
  ∃ C > (0 : ℝ), ∀ (a1 b1 s : ℤ) (M : ℕ), 0 < a1 → 2 ≤ M →
    (((Ico s (s + M)).filter fun x =>
        (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1).card : ℝ) ≤
      C * ((M : ℝ) / Real.log M) * Review.Elementary.G a1.natAbs

open Classical in
/-- Young, Lemma 5.2, case `j = 1`: fix `C, c0 > 0` and `J >= 0`. Let `x`
run over integers `|x| <= C Y` in one residue class modulo `m <= Y^(1/5)`
at which `a1 x + b1` (`a1 > 0`) is a prime at least `c0 Y`. For any integer
`|z| <= C Y`, `sum_{x != z} G(x - z)^J << Y/(m log Y) G(a1) G(m)^(O_J(1))`,
the constants depending on `J, C, c0`. Stated for natural `J` and `Y >= 2`. -/
def YoungLemma52One : Prop :=
  ∀ Cc c0 : ℝ, 0 < Cc → 0 < c0 → ∀ J : ℕ, ∃ K > (0 : ℝ), ∃ e : ℕ, ∀ Yv : ℝ, 2 ≤ Yv →
    ∀ (a1 b1 : ℤ), 0 < a1 → ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Yv ^ (1 / 5 : ℝ) → ∀ r z : ℤ,
      |(z : ℝ)| ≤ Cc * Yv →
      ∑ x ∈ (Icc ⌈-(Cc * Yv)⌉ ⌊Cc * Yv⌋).filter (fun x => x ≡ r [ZMOD m] ∧ x ≠ z ∧
          (a1 * x + b1).natAbs.Prime ∧ c0 * Yv ≤ a1 * x + b1),
        Review.Elementary.G (x - z).natAbs ^ J ≤
      K * (Yv / (m * Real.log Yv)) * Review.Elementary.G a1.natAbs * Review.Elementary.G m ^ e

open Classical in
/-- `psi(x; N, a)`, as in claude-lean-analytic's `Young.Analytic.psiAP`. -/
noncomputable def psiAP (x N : ℕ) (a : ZMod N) : ℝ :=
  ∑ n ∈ Icc 1 x, if a = (n : ZMod N) then ArithmeticFunction.vonMangoldt n else 0

/-- `psi(x)` over `1 <= n <= x`. -/
noncomputable def psiN (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, ArithmeticFunction.vonMangoldt n

/-- Siegel-Walfisz in residue classes, in exactly the form proved as
`Young.Analytic.siegelWalfiszAP` in ~/young-work/lean-analytic (from
kimihiro64/bombieri-vinogradov, standard axioms only). It is a hypothesis
here only because that project's dependencies are not built in this copy. -/
def SiegelWalfiszAP : Prop :=
  ∃ c > (0 : ℝ), ∀ A > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) {x : ℕ}, 2 ≤ x → (N : ℝ) ≤ Real.log x ^ A →
      |psiAP x N a - psiN x / N.totient| ≤
        C * (x * Real.exp (-(c * Real.sqrt (Real.log x)))) +
          Real.log N * Real.log x / Real.log 2

/-- The prime number theorem for `theta` with error `t/(log t)^A`, in exactly
the form proved as `Young.Analytic.thetaPNT_all` in ~/young-work/lean-analytic. -/
def ThetaPNT : Prop :=
  ∀ A : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ t ≥ (2 : ℝ), |Chebyshev.theta t - t| ≤ E * t / Real.log t ^ A

end Review.Published
