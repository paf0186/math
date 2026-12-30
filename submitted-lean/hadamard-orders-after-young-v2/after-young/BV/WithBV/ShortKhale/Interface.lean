/- Source: claude-short-khale, WithBV/ShortKhale/Interface.lean. -/
import WithBV.Review.Almost.ShortDef
import WithBV.ShortKhale.Strip

/-!
# `Review.Almost.Short` from Khale's Theorem 1.1: the two remaining steps

`deduction.tex` proves (short) in three steps.

* Lemma 3, the zero-free strip: `ShortKhale.zeroFreeStrip`, proved from
  `KhaleRegion12`.
* Lemma 4, the pointwise bound `|B(xi) - B_0(xi)| <= exp(-(log X)^0.28)` for
  `|xi| <= X^2`, from the strip by Mellin inversion and a contour shift:
  `VKOfStrip` below.
* Sections 5 and 6, the mean square (short) from the pointwise bound by
  Plancherel, the mean value theorem and a high moment of `P`: `ShortOfVK`.

Neither `VKOfStrip` nor `ShortOfVK` involves any arithmetic hypothesis
beyond its premise: each is an implication between explicit statements.
-/

open Real Complex Finset Filter MeasureTheory

namespace ShortKhale

open Review.Almost

/-- The cutoff conditions on `b` in (short). -/
def AdmB (b : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b ∧ (∀ y, 0 ≤ b y) ∧
    Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3) ∧ ∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, b y = 1

open Classical in
/-- `B(xi) = sum_{q = r mod d} lambda(q) b(q/Q) q^(-1-i xi)`, over the same range as
`Review.Almost.Skern`. -/
noncomputable def Bsum (b : ℝ → ℝ) (X d r : ℕ) (ξ : ℝ) : ℂ :=
  ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
    ((lam q * b (q / Q X) : ℝ) : ℂ) * (q : ℂ) ^ (-(1 + ξ * I))

/-- `B_0(xi) = phi(d)^(-1) int_0^infty b(y/Q) y^(-1-i xi) dy`. -/
noncomputable def B0 (b : ℝ → ℝ) (X d : ℕ) (ξ : ℝ) : ℂ :=
  ((d.totient : ℂ))⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ((b (y / Q X) : ℝ) : ℂ) * (y : ℂ) ^ (-(1 + ξ * I))

/-- deduction.tex Lemma 4 for one cutoff `b`. -/
def VKBound (b : ℝ → ℝ) : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ 2 → ∀ r : ℕ, Nat.Coprime r d →
    ∀ ξ : ℝ, |ξ| ≤ (X : ℝ) ^ 2 →
      ‖Bsum b X d r ξ - B0 b X d ξ‖ ≤ Real.exp (-(Real.log X ^ (0.28 : ℝ)))

/-- The conclusion of `zeroFreeStrip`. -/
def ZeroFreeStrip : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 →
    ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
      1 - 2 * Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → |w.im| ≤ 3 * X ^ 3 → w ≠ 1 →
      χ.LFunction w ≠ 0

theorem zeroFreeStrip' (hK : KhaleRegion12) : ZeroFreeStrip := zeroFreeStrip hK

/-- deduction.tex Lemma 4: the strip gives the pointwise bound. -/
def VKOfStrip : Prop := ZeroFreeStrip → ∀ b, AdmB b → VKBound b

/-- deduction.tex Sections 5 and 6: the pointwise bound gives (short). -/
def ShortOfVK : Prop := (∀ b, AdmB b → VKBound b) → Short

/-- `Short` from Khale's Theorem 1.1 and the two analytic steps. -/
theorem short_of_khale (hK : KhaleThm11) (hV : VKOfStrip) (hM : ShortOfVK) : Short :=
  hM (hV (zeroFreeStrip' hK.1))

end ShortKhale
