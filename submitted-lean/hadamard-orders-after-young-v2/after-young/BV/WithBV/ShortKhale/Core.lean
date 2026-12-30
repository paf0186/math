/- Source: claude-short-khale, WithBV/ShortKhale/Core.lean. -/
import WithBV.ShortKhale.Char

/-!
# The analytic core of Lemma 4: interface

`LogDerivStrip`: in the zero-free strip, away from the pole, `|L'/L(w, chi)| <= (log X)^2`
for every character mod `d <= (log X)^2` (deduction.tex Lemma 4, "Bound for L'/L").

`VKCharOfLogDeriv b`: the Mellin inversion and contour shift of Lemma 4, giving
`VKChar b` from the strip and `LogDerivStrip`.
-/

open Real Complex Filter

namespace ShortKhale

/-- deduction.tex Lemma 4, the bound for `L'/L` on the shifted contour. -/
def LogDerivStrip : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ (d : ℕ) [NeZero d], (d : ℝ) ≤ Real.log X ^ 2 →
    ∀ (χ : DirichletCharacter ℂ d) (w : ℂ),
      1 - Real.log X ^ (-(7 / 10 : ℝ)) ≤ w.re → w.re ≤ 2 → |w.im| ≤ 2 * X ^ 3 →
      Real.log X ^ (-(7 / 10 : ℝ)) ≤ ‖w - 1‖ →
      ‖logDeriv χ.LFunction w‖ ≤ Real.log X ^ 2

/-- deduction.tex Lemma 4, Mellin inversion and the contour shift. -/
def VKCharOfLogDeriv (b : ℝ → ℝ) : Prop := ZeroFreeStrip → LogDerivStrip → VKChar b

theorem vkBound_of_core {b : ℝ → ℝ} (hb : AdmB b) (hS : ZeroFreeStrip) (hL : LogDerivStrip)
    (hC : VKCharOfLogDeriv b) : VKBound b :=
  vkBound_of_vkChar hb (hC hS hL)

end ShortKhale
