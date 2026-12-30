/- Source: claude-six-products, Three/Bridge.lean. -/
import Young.Six.Bridge

namespace Young.Six

theorem products3_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.CirclePos) :
    Explicit.Products 3 :=
  Explicit.products_of_fourier (fourierPower_of_circlePos (Or.inl rfl) H)

end Young.Six
