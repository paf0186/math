/- Source: claude-young-review, Review/Almost/ShortDef.lean. -/
import WithBV.Review.Almost.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The short-interval estimate (short) of almost.tex Section 4

`Short` is equation (short) of almost.tex, exactly as stated there: for a
fixed interval `I` in `[7, 7.1]`, a fixed smooth `b >= 0` supported in
`(1/10, 1/3)` and equal to one on `[0.13, 0.30]`, a fixed smooth compactly
supported `phi`, every `A`, uniformly in moduli `d <= (log X)^2`, reduced
classes `r` and coefficients `0 <= a_L <= (log X)^2` supported on `L/Y in I`,
the error `E(t) = S(t) - t/(T phi(d)) (sum_L a_L/L) int phi(s) e^(s/T) ds`
(`T = Q`) has `int_X^(2X) |E(t)|^2 dt/t << Y^2 (log X)^(-A)`.
It is the draft's deduction from Khale's Theorem 1.1, the classical
zero-free region, Siegel's theorem and the mean value theorem; not formalized.

Also the concrete cutoff `b` and kernels `phi_m` used in Section 5.
-/

open Finset Real MeasureTheory

namespace Review.Almost

open Classical in
/-- `S(t) = sum_{L, q = r mod d} a_L lambda(q) b(q/Q) phi(Q log(Lq/t))`. -/
noncomputable def Skern (b φ : ℝ → ℝ) (X d r : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
    a L * lam q * b (q / Q X) * φ (Q X * log (L * q / t))

/-- The main term `t/(Q phi(d)) (sum_L a_L/L) int phi(s) e^(s/Q) ds`. -/
noncomputable def Mkern (φ : ℝ → ℝ) (X d : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t / (Q X * d.totient) * (∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), a L / L) *
    ∫ s, φ s * exp (s / Q X)

/-- Equation (short) of almost.tex. -/
def Short : Prop :=
  ∀ α β : ℝ, 7 ≤ α → α < β → β ≤ 7.1 →
  ∀ b : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ y, 0 ≤ b y) → Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3) →
    (∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, b y = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
  ∀ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ X : ℕ in Filter.atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ log X ^ 2 → ∀ r : ℕ, Nat.Coprime r d →
    ∀ a : ℕ → ℝ, (∀ L, 0 ≤ a L) → (∀ L, a L ≤ log X ^ 2) →
      (∀ L, a L ≠ 0 → α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X) →
      ∫ t in Set.Icc (X : ℝ) (2 * X), (Skern b φ X d r a t - Mkern φ X d a t) ^ 2 / t ≤
        C * Y X ^ 2 * log X ^ (-A)

/-- The cutoff `b`: a smooth bump equal to one on `[0.13, 0.30]`,
supported in `(0.115, 0.315)`. -/
noncomputable def bBump : ContDiffBump (0.215 : ℝ) := ⟨0.085, 0.1, by norm_num, by norm_num⟩

/-- The kernel `phi_m`, centered at `-5.1/(1 + (m + 1/2)/50)`, radius `0.01`. -/
noncomputable def kBump (m : ℕ) : ContDiffBump (-(5.1 / (1 + (m + 1 / 2) / 50)) : ℝ) :=
  ⟨0.005, 0.01, by norm_num, by norm_num⟩

theorem bBump_props :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bBump : ℝ → ℝ) ∧ (∀ y, 0 ≤ (bBump : ℝ → ℝ) y) ∧
      Function.support (bBump : ℝ → ℝ) ⊆ Set.Ioo (1 / 10) (1 / 3) ∧
      (∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, (bBump : ℝ → ℝ) y = 1) ∧ (∀ y, (bBump : ℝ → ℝ) y ≤ 1) := by
  refine ⟨bBump.contDiff, fun y => bBump.nonneg, ?_, ?_, fun y => bBump.le_one⟩
  · rw [bBump.support_eq]
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    simp only [bBump] at hy
    constructor <;> linarith [hy.1, hy.2]
  · intro y hy
    apply bBump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    simp only [bBump]
    obtain ⟨h1, h2⟩ := hy
    constructor <;> linarith

theorem kBump_props (m : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (kBump m : ℝ → ℝ) ∧ HasCompactSupport (kBump m : ℝ → ℝ) ∧
      (∀ s, 0 ≤ (kBump m : ℝ → ℝ) s) ∧ (∀ s, (kBump m : ℝ → ℝ) s ≤ 1) ∧
      (∀ s, (kBump m : ℝ → ℝ) s ≠ 0 →
        |s - (-(5.1 / (1 + (m + 1 / 2) / 50)))| < 0.01) := by
  refine ⟨(kBump m).contDiff, (kBump m).hasCompactSupport, fun s => (kBump m).nonneg,
    fun s => (kBump m).le_one, fun s hs => ?_⟩
  have : s ∈ Function.support (kBump m : ℝ → ℝ) := hs
  rw [(kBump m).support_eq, Metric.mem_ball, Real.dist_eq] at this
  simpa [kBump] using this

end Review.Almost
