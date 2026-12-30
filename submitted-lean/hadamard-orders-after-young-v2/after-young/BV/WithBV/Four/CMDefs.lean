/- Source: claude-review-four, Young/Review/CMDefs.lean. -/
import WithBV.Four.Abel
import WithBV.Four.ClassMass
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The short-interval estimate (short) of four-density.tex Sec 4, and the mass `σ`

`ShortFour` is (short) as stated in four-density.tex Sec 4: for a fixed
interval `I ⊂ [7, 7.1]`, a fixed smooth `b >= 0` supported in `(1/10, 1/3)`
equal to one on `[0.13, 0.30]`, a fixed smooth compactly supported `φ`, every
`A` and `B >= 2`, uniformly in `d <= (log X)^B`, `(r, d) = 1` and
coefficients `0 <= a_L <= (log X)^2` supported on `L/Y ∈ I`, the error
`E(t) = S(t) - t/(Q φ(d)) (sum_L a_L/L) ∫ φ(s) e^(s/Q) ds` satisfies
`∫_X^{2X} E(t)^2 dt/t << Y^2 (log X)^(-A)`. It is the draft's deduction
from Khale's Theorem 1.1, the classical zero-free region with Siegel's
theorem, and the mean value theorem for Dirichlet polynomials; it is not
formalized. The statement follows claude-young-review's `Short` for
almost.tex, with the modulus range of four-density.tex.

`sig` is the triple mass of Sec 5:
`λ(L-1) λ(q) λ(p) b(q/Q) ∫_p^{p+1} φ(Q log(qL/t)) dt`.
-/

open Finset Filter Real MeasureTheory
namespace Young.Review
open scoped Classical

/-- `S(t) = sum_{L, q = r mod d} a_L λ(q) b(q/Q) φ(Q log(Lq/t))`. -/
noncomputable def Sk (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1),
    ∑ q ∈ (range (⌊X / Yof X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
      a L * lam q * b (q / (X / Yof X)) * φ (X / Yof X * log (L * q / t))

/-- The main term `t/(Q φ(d)) (sum_L a_L/L) ∫ φ(s) e^(s/Q) ds`. -/
noncomputable def Mk (φ : ℝ → ℝ) (X : ℝ) (d : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t / (X / Yof X * d.totient) * (∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1), a L / L) *
    ∫ s, φ s * exp (s / (X / Yof X))

/-- (short) of four-density.tex Sec 4. -/
def ShortFour : Prop :=
  ∀ α β : ℝ, 7 ≤ α → α < β → β ≤ 7.1 →
  ∀ b : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ y, 0 ≤ b y) →
    Function.support b ⊆ Set.Ioo (1/10) (1/3) → (∀ y ∈ Set.Icc (0.13:ℝ) 0.30, b y = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
  ∀ A B : ℕ, 2 ≤ B → ∃ C > (0:ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ log X ^ B → ∀ r : ℕ, Nat.Coprime r d →
    ∀ a : ℕ → ℝ, (∀ L, 0 ≤ a L) → (∀ L, a L ≤ log X ^ 2) →
      (∀ L, a L ≠ 0 → α * Yof X ≤ L ∧ (L:ℝ) ≤ β * Yof X) →
      ∫ t in Set.Icc X (2 * X), (Sk b φ X d r a t - Mk φ X d a t) ^ 2 / t ≤
        C * Yof X ^ 2 / log X ^ A

/-- The cutoff `b`: one on `[0.13, 0.30]`, supported in `(0.115, 0.315)`. -/
noncomputable def bB : ContDiffBump (0.215 : ℝ) := ⟨0.085, 0.1, by norm_num, by norm_num⟩

/-- The kernel `φ`, supported in `(-3.23, -3.13)`. -/
noncomputable def pB : ContDiffBump (-3.18 : ℝ) := ⟨0.01, 0.05, by norm_num, by norm_num⟩

theorem bB_props :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bB : ℝ → ℝ) ∧ (∀ y, 0 ≤ (bB : ℝ → ℝ) y) ∧
      Function.support (bB : ℝ → ℝ) ⊆ Set.Ioo (1 / 10) (1 / 3) ∧
      (∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, (bB : ℝ → ℝ) y = 1) ∧ (∀ y, (bB : ℝ → ℝ) y ≤ 1) := by
  refine ⟨bB.contDiff, fun y => bB.nonneg, ?_, ?_, fun y => bB.le_one⟩
  · rw [bB.support_eq]
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    simp only [bB] at hy
    constructor <;> linarith [hy.1, hy.2]
  · intro y hy
    apply bB.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    simp only [bB]
    obtain ⟨h1, h2⟩ := hy
    constructor <;> linarith

theorem bB_supp {y : ℝ} (h : (bB : ℝ → ℝ) y ≠ 0) : 0.115 < y ∧ y < 0.315 := by
  have : y ∈ Function.support (bB : ℝ → ℝ) := h
  rw [bB.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
  simp only [bB] at this
  constructor <;> linarith [this.1, this.2]

theorem pB_props :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pB : ℝ → ℝ) ∧ HasCompactSupport (pB : ℝ → ℝ) ∧
      (∀ s, 0 ≤ (pB : ℝ → ℝ) s) ∧ (∀ s, (pB : ℝ → ℝ) s ≤ 1) :=
  ⟨pB.contDiff, pB.hasCompactSupport, fun s => pB.nonneg, fun s => pB.le_one⟩

theorem pB_supp {s : ℝ} (h : (pB : ℝ → ℝ) s ≠ 0) : -3.23 < s ∧ s < -3.13 := by
  have : s ∈ Function.support (pB : ℝ → ℝ) := h
  rw [pB.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at this
  simp only [pB] at this
  constructor <;> linarith [this.1, this.2]

/-- `b(q/Q) φ(Q log(Lq/s))`. -/
noncomputable def kern (X : ℝ) (L q : ℕ) (s : ℝ) : ℝ :=
  (bB : ℝ → ℝ) (q / (X / Yof X)) * (pB : ℝ → ℝ) (X / Yof X * log (L * q / s))

theorem kern_nonneg (X : ℝ) (L q : ℕ) (s : ℝ) : 0 ≤ kern X L q s :=
  mul_nonneg (bB.nonneg) (pB.nonneg)

theorem kern_le_one (X : ℝ) (L q : ℕ) (s : ℝ) : kern X L q s ≤ 1 := by
  unfold kern
  calc _ ≤ (1:ℝ) * 1 := mul_le_mul bB.le_one pB.le_one pB.nonneg zero_le_one
    _ = 1 := one_mul 1

theorem kern_cont (X : ℝ) (L q : ℕ) : ContinuousOn (kern X L q) (Set.Ioi 0) := by
  unfold kern
  refine continuousOn_const.mul (pB.continuous.comp_continuousOn
    (continuousOn_const.mul ?_))
  change ContinuousOn (fun s : ℝ => Real.log ((L : ℝ) * q / s)) (Set.Ioi 0)
  by_cases h : (L:ℝ) * q = 0
  · simp only [h, zero_div, log_zero]
    exact continuousOn_const
  · refine Real.continuousOn_log.comp (continuousOn_const.div continuousOn_id
      (fun s hs => (ne_of_gt hs))) ?_
    intro s hs
    exact div_ne_zero h (ne_of_gt hs)

/-- The triple mass `σ`. -/
noncomputable def sig (X : ℝ) (t : ℕ × ℕ × ℕ) : ℝ :=
  lam (pval t) * (lam (t.1-1) * lam t.2.2) *
    ∫ s in (pval t : ℝ)..(pval t + 1), kern X t.1 t.2.2 s

theorem int_kern_bounds (X : ℝ) (L q p : ℕ) :
    0 ≤ ∫ s in (p : ℝ)..(p + 1), kern X L q s ∧ ∫ s in (p : ℝ)..(p + 1), kern X L q s ≤ 1 := by
  constructor
  · exact intervalIntegral.integral_nonneg (by linarith) fun s _ => kern_nonneg X L q s
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (p:ℝ)) (b := p + 1)
      (C := 1) (f := kern X L q) (fun s _ => by
        rw [Real.norm_of_nonneg (kern_nonneg X L q s)]; exact kern_le_one X L q s)
    rw [show |(p:ℝ) + 1 - p| = 1 by norm_num, mul_one] at this
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at this)

theorem sig_bounds (X : ℝ) (t : ℕ × ℕ × ℕ) :
    0 ≤ sig X t ∧ sig X t ≤ lam (pval t) * (lam (t.1-1) * lam t.2.2) := by
  obtain ⟨i0, i1⟩ := int_kern_bounds X t.1 t.2.2 (pval t)
  have w : 0 ≤ lam (pval t) * (lam (t.1-1) * lam t.2.2) :=
    mul_nonneg (lam_nonneg _) (mul_nonneg (lam_nonneg _) (lam_nonneg _))
  unfold sig
  exact ⟨mul_nonneg w i0, by nlinarith⟩

end Young.Review
