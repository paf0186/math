/- Source: claude-review-base, Young/FM/PwDef.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Expand

/-! The weighted pattern sums `Pw` and the transfer hypothesis, kept apart
from the model count so the transfer proof can import them alone. -/

open Finset Filter Real

namespace Young.FM
open Young.Review

noncomputable def Aww (w : ℕ → ℝ) (L v : ℕ) : ℝ := w (2*v-1) * w (2*L-2*v-1)

noncomputable def selw (w : ℕ → ℝ) (z : ℝ) (S : Finset (Fin 4 × Bool)) (L L' : ℕ)
    (q : Fin 4 → ℕ × ℕ) (k : Fin 4 × Bool) : ℝ :=
  let LL := if k.2 then L' else L
  let v := if k.2 then (q k.1).2 else (q k.1).1
  if k ∈ S then Bw z LL v else Aww w LL v

/-- The pattern sum with weight `w` on the forms carrying `λ` in `P`. -/
noncomputable def Pw (w : ℕ → ℝ) (z Y : ℝ) (S : Finset (Fin 4 × Bool)) : ℝ :=
  ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y, w (L-1) * w (L'-1) *
    ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y), ind h q * ∏ k, selw w z S L L' q k

lemma P_eq_Pw (z Y : ℝ) (S : Finset (Fin 4 × Bool)) : P z Y S = Pw lam z Y S := rfl

def TransferHyp : Prop :=
  ∃ c0 : ℕ, 14 ≤ c0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ S ∈ (univ : Finset (Fin 4 × Bool)).powerset,
      |P (log X ^ 12) (Yof X) S - Pw (Cz (log X ^ c0)) (log X ^ 12) (Yof X) S| ≤
        C * Yof X ^ 7 / log X ^ 13

end Young.FM
