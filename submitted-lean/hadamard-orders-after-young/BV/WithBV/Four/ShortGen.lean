/- Source: claude-review-four, Young/Review/ShortGen.lean. -/
import WithBV.Four.CMDefs
import WithBV.Review.Almost.ShortDef

/-!
# One statement of (short) for almost.tex and four-density.tex

`ShortGen` is (short) at real scale `X`, for moduli `d <= (log X)^B` with any
fixed `B >= 2`, and every real `A > 0`. It is what four-density.tex Sec 4
states (`B_* >= 2` arbitrary). It gives almost.tex's `Review.Almost.Short`
(claude-young-review; moduli `(log X)^2`, natural `X`) by `short_of_gen`, and
four-density's `ShortFour` by `shortFour_of_gen`.

`ShortFour` does not follow from `Review.Almost.Short` as stated: the class
masses of four-density Sec 5 need moduli `8 prod T` with `prod T` up to
`z^(O(K))`, `z = (log X)^12`, far beyond `(log X)^2`, and they are taken at
real scale `X` (the scale `x/(4P)` of the final count), where the kernels
`b(q/Q)`, `φ(Q log(Lq/t))` with `Q = X/Y(X)` are not those of any natural
scale.
-/

open Finset Filter Real MeasureTheory
namespace Young.Review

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

theorem shortFour_of_gen (h : ShortGen) : ShortFour := by
  intro α β h1 h2 h3 b hb1 hb2 hb3 hb4 φ hφ1 hφ2 A B hB
  obtain ⟨C, C0, ev⟩ := h α β h1 h2 h3 b hb1 hb2 hb3 hb4 φ hφ1 hφ2 ((A:ℝ) + 1) (by positivity) B hB
  refine ⟨C, C0, ?_⟩
  filter_upwards [ev, tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hX hl
    d d1 dB r hr a a0 a1 a2
  refine (hX d d1 dB r hr a a0 a1 a2).trans ?_
  have l0 : 0 < log X := by linarith
  have e : log X ^ (-((A:ℝ) + 1)) = 1 / log X ^ (A + 1) := by
    rw [rpow_neg l0.le, show ((A:ℝ) + 1) = ((A + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast,
      one_div]
  rw [e]
  have hA : log X ^ A ≤ log X ^ (A + 1) := pow_le_pow_right₀ hl (by omega)
  have p0 : 0 < log X ^ A := by positivity
  calc C * Yof X ^ 2 * (1 / log X ^ (A + 1)) ≤ C * Yof X ^ 2 * (1 / log X ^ A) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le p0 hA) (by positivity)
    _ = C * Yof X ^ 2 / log X ^ A := by ring

theorem lam_eq_almost (m : ℕ) : lam m = Review.Almost.lam m := by
  unfold lam Review.Almost.lam
  by_cases h : m.Prime <;> simp [h]

theorem Sk_eq_Skern (b φ : ℝ → ℝ) (X d r : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Review.Almost.Skern b φ X d r a t = Sk b φ (X:ℝ) d r a t := by
  unfold Review.Almost.Skern Sk
  simp only [lam_eq_almost]
  rfl

theorem Mk_eq_Mkern (φ : ℝ → ℝ) (X d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    Review.Almost.Mkern φ X d a t = Mk φ (X:ℝ) d a t := rfl

/-- almost.tex's (short) from the general statement. -/
theorem short_of_gen (h : ShortGen) : Review.Almost.Short := by
  intro α β h1 h2 h3 b hb1 hb2 hb3 hb4 φ hφ1 hφ2 A hA
  obtain ⟨C, C0, ev⟩ := h α β h1 h2 h3 b hb1 hb2 hb3 hb4 φ hφ1 hφ2 A hA 2 le_rfl
  refine ⟨C, C0, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev] with X hX d d1 dB r hr a a0 a1 a2
  have := hX d d1 (by exact_mod_cast dB) r hr a a0 a1 a2
  simp only [Sk_eq_Skern, Mk_eq_Mkern]
  exact this

end Young.Review
