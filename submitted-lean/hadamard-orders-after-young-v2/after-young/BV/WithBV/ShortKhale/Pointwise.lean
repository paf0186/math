/- Source: claude-short-khale, WithBV/ShortKhale/Pointwise.lean. -/
import WithBV.ShortKhale.ContourFinal
import WithBV.ShortKhale.LogDerivStrip

/-!
# deduction.tex Lemma 4 from Khale's Theorem 1.1

`|B(xi) - B_0(xi)| <= exp(-(log X)^0.28)` for `|xi| <= X^2`, every modulus
`d <= (log X)^2` and reduced class, from `KhaleThm11` alone.
-/

namespace ShortKhale

theorem vkBound_of_khale (hK : KhaleThm11) : ∀ b, AdmB b → VKBound b :=
  fun b hb => vkBound_of_core hb (zeroFreeStrip' hK.1) (logDerivStrip_of_khale hK)
    (vkCharOfLogDeriv_all b hb)

theorem vkOfStrip_holds : VKOfStrip := fun hS b hb =>
  vkBound_of_core hb hS (logDerivStrip_of_strip hS) (vkCharOfLogDeriv_all b hb)

end ShortKhale
