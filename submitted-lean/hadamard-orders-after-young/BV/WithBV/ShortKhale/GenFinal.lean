/- Source: claude-short-khale, WithBV/ShortKhale/GenFinal.lean. -/
import WithBV.ShortKhale.GenMeanShort

/-!
# (short) at real `X`, moduli `(log X)^B`, from Khale's Theorem 1.1

`ShortKhale.Gen.shortB_of_khale`: `ShortB B` for every `B >= 1`.

`ShortKhale.YR` holds verbatim copies of claude-review-four's `Young.Review.lam`, `Yof`,
`Sk`, `Mk` and `ShortGen` (review-four/lean2/Young/Review/{FourMoments,CMDefs,ShortGen}.lean),
so `ShortKhale.YR.shortGen_of_khale` becomes `KhaleThm11 -> Young.Review.ShortGen`
by renaming the namespace.
-/

open Finset Filter Real MeasureTheory

namespace ShortKhale.Gen

theorem shortB_of_khale (hK : KhaleThm11) (B : ℕ) (hB : 1 ≤ B) : ShortB B :=
  shortOfVK B (vkBound_of_khale hK B hB)

end ShortKhale.Gen

namespace ShortKhale.YR

open scoped Classical

noncomputable def lam (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

noncomputable def Yof (X : ℝ) : ℝ := Real.exp (Real.log X ^ (9/10:ℝ))

/-- `S(t) = sum_{L, q = r mod d} a_L λ(q) b(q/Q) φ(Q log(Lq/t))`. -/
noncomputable def Sk (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1),
    ∑ q ∈ (range (⌊X / Yof X / 3⌋₊ + 1)).filter (fun q => q % d = r % d),
      a L * lam q * b (q / (X / Yof X)) * φ (X / Yof X * log (L * q / t))

/-- The main term `t/(Q φ(d)) (sum_L a_L/L) ∫ φ(s) e^(s/Q) ds`. -/
noncomputable def Mk (φ : ℝ → ℝ) (X : ℝ) (d : ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  t / (X / Yof X * d.totient) * (∑ L ∈ range (⌊7.1 * Yof X⌋₊ + 1), a L / L) *
    ∫ s, φ s * exp (s / (X / Yof X))

/-- (short) at real `X`, moduli `(log X)^B`, every `A > 0`. -/
def ShortGen : Prop :=
  ∀ α β : ℝ, 7 ≤ α → α < β → β ≤ 7.1 →
  ∀ b : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b → (∀ y, 0 ≤ b y) →
    Function.support b ⊆ Set.Ioo (1/10) (1/3) → (∀ y ∈ Set.Icc (0.13:ℝ) 0.30, b y = 1) →
  ∀ φ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
  ∀ A > (0:ℝ), ∀ B : ℕ, 2 ≤ B → ∃ C > (0:ℝ), ∀ᶠ X : ℝ in atTop,
    ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ log X ^ B → ∀ r : ℕ, Nat.Coprime r d →
    ∀ a : ℕ → ℝ, (∀ L, 0 ≤ a L) → (∀ L, a L ≤ log X ^ 2) →
      (∀ L, a L ≠ 0 → α * Yof X ≤ L ∧ (L:ℝ) ≤ β * Yof X) →
      ∫ t in Set.Icc X (2 * X), (Sk b φ X d r a t - Mk φ X d a t) ^ 2 / t ≤
        C * Yof X ^ 2 * log X ^ (-A)

theorem lam_eq (m : ℕ) : lam m = Review.Almost.lam m := by
  unfold lam Review.Almost.lam
  by_cases h : m.Prime <;> simp [h]

theorem Sk_eq (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Sk b φ X d r a t = Gen.Skern b φ X d r a t := by
  unfold Sk Gen.Skern
  simp only [lam_eq]
  rfl

theorem Mk_eq (φ : ℝ → ℝ) (X : ℝ) (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Mk φ X d a t = Gen.Mkern φ X d a t := rfl

/-- (short) for both drafts, from Khale's Theorem 1.1. -/
theorem shortGen_of_khale (hK : KhaleThm11) : ShortGen := by
  intro α β h1 h2 h3 b hb1 hb2 hb3 hb4 φ hφ1 hφ2 A hA B hB
  obtain ⟨C, C0, ev⟩ := Gen.shortB_of_khale hK B (by omega) α β h1 h2 h3 b hb1 hb2 hb3 hb4
    φ hφ1 hφ2 A hA
  refine ⟨C, C0, ?_⟩
  filter_upwards [ev] with X hX d d1 dB r hr a a0 a1 a2
  simp only [Sk_eq, Mk_eq]
  exact hX d d1 dB r hr a a0 a1 a2

end ShortKhale.YR
