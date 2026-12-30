/- Source: claude-short-khale, WithBV/ShortKhale/GenPointwise.lean. -/
import WithBV.ShortKhale.GenContourFinal

/-!
# deduction.tex Lemma 4 at real `X`, moduli `(log X)^B`, from Khale's Theorem 1.1
-/

namespace ShortKhale.Gen

theorem vkBound_of_khale (hK : KhaleThm11) (B : ℕ) (hB : 1 ≤ B) : ∀ b, AdmB b → VKBound B b :=
  fun b hb =>
    have hS := zeroFreeStripB hK.1 B hB
    vkBound_of_vkChar hb (vkCharOfLogDeriv_all B b hb hS (logDerivStrip_of_stripB B hB hS))

end ShortKhale.Gen
