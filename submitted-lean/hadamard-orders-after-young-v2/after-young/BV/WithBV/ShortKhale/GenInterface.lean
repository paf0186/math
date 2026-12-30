/- Source: claude-short-khale, WithBV/ShortKhale/GenInterface.lean. -/
import WithBV.ShortKhale.Final

/-!
# (short) at real scale `X` and moduli `(log X)^B`: interface

The same chain as `Interface.lean`, with `X` real and the modulus range `d <= (log X)^B`
for a fixed natural `B`. `AdmB`, `KhaleThm11` and the lemmas that do not involve `X`
are reused from `ShortKhale`.
-/

open Real Complex Finset Filter MeasureTheory

namespace ShortKhale.Gen

open Review.Almost (lam)

/-- `Y = exp((log X)^(9/10))` at real `X`. -/
noncomputable def Y (X : ℝ) : ℝ := Real.exp (Real.log X ^ (9 / 10 : ℝ))

/-- `Q = X / Y`. -/
noncomputable def Q (X : ℝ) : ℝ := X / Y X

open Classical in
/-- `S(t)` at real `X`. -/
noncomputable def Skern (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
    a L * lam q * b (q / Q X) * φ (Q X * Real.log (L * q / t))

/-- The main term at real `X`. -/
noncomputable def Mkern (φ : ℝ → ℝ) (X : ℝ) (d : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t / (Q X * d.totient) * (∑ L ∈ range (⌊7.1 * Y X⌋₊ + 1), a L / L) *
    ∫ s, φ s * Real.exp (s / Q X)

/-- (short) at real `X`, moduli `d <= (log X)^B`. -/
def ShortB (B : ℕ) : Prop :=
  ∀ α β : ℝ, 7 ≤ α → α < β → β ≤ 7.1 →
  ∀ b : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ y, 0 ≤ b y) →
    Function.support b ⊆ Set.Ioo (1 / 10) (1 / 3) → (∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, b y = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
  ∀ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B → ∀ r : ℕ, Nat.Coprime r d →
    ∀ a : ℕ → ℝ, (∀ L, 0 ≤ a L) → (∀ L, a L ≤ Real.log X ^ 2) →
      (∀ L, a L ≠ 0 → α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X) →
      ∫ t in Set.Icc X (2 * X), (Skern b φ X d r a t - Mkern φ X d a t) ^ 2 / t ≤
        C * Y X ^ 2 * Real.log X ^ (-A)

open Classical in
/-- `B(xi)` at real `X`. -/
noncomputable def Bsum (b : ℝ → ℝ) (X : ℝ) (d r : ℕ) (ξ : ℝ) : ℂ :=
  ∑ q ∈ (range (⌊Q X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
    ((lam q * b (q / Q X) : ℝ) : ℂ) * (q : ℂ) ^ (-(1 + ξ * I))

/-- `B_0(xi)` at real `X`. -/
noncomputable def B0 (b : ℝ → ℝ) (X : ℝ) (d : ℕ) (ξ : ℝ) : ℂ :=
  ((d.totient : ℂ))⁻¹ * ∫ y in Set.Ioi (0 : ℝ), ((b (y / Q X) : ℝ) : ℂ) * (y : ℂ) ^ (-(1 + ξ * I))

/-- deduction.tex Lemma 4, moduli `(log X)^B`. -/
def VKBound (B : ℕ) (b : ℝ → ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.log X ^ B → ∀ r : ℕ, Nat.Coprime r d →
    ∀ ξ : ℝ, |ξ| ≤ X ^ 2 →
      ‖Bsum b X d r ξ - B0 b X d ξ‖ ≤ Real.exp (-(Real.log X ^ (0.28 : ℝ)))

/-- The zero-free strip for moduli `(log X)^B`. -/
def ZeroFreeStrip (B : ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ B →
    ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
      1 - 2 * Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → |w.im| ≤ 3 * X ^ 3 → w ≠ 1 →
      χ.LFunction w ≠ 0

/-- deduction.tex Sections 5 and 6 at real `X`, moduli `(log X)^B`. -/
def ShortOfVK (B : ℕ) : Prop := (∀ b, AdmB b → VKBound B b) → ShortB B

end ShortKhale.Gen
