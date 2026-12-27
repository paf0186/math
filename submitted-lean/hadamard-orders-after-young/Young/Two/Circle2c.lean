/- Source: claude-six-products and codex-young-two, Young/Two/Circle2c.lean. -/
import Young.Two.Circle2b

/-!
# two.tex Section 3: the comparison on `C`

`Σ ∫_C |U^2 - (I/d)^2| ≤ Σ ∫_C |U_full^2 - (I/d)^2| + Σ ∫_C |U - U_full| |U + U_full|`.
The first is pointwise from (4); the second is at most `(A B)^(1/2)` with
`A = Σ ∫_C |U - U_full|^2` from (10) and `B = Σ ∫_C |U + U_full|^2`.
-/

open Real Finset MeasureTheory

set_option exponentiation.threshold 2000

namespace Young.Filler

/-- If `X ≤ (λA + B/λ)/2` for every `λ > 0`, then `X^2 ≤ AB` (for `X ≥ 0`). -/
theorem sq_le_of_amgm {X A B : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → X ≤ (l * A + B / l) / 2) : X ^ 2 ≤ A * B := by
  rcases hA.eq_or_lt with hA0 | hApos
  · rcases hX.eq_or_lt with hX0 | hXp
    · rw [← hX0]; simp; rw [← hA0]; simp
    exfalso
    have h1 := h ((B + 1) / X) (by positivity)
    rw [← hA0, mul_zero, zero_add, div_div_eq_mul_div] at h1
    have h2 : B * X / (B + 1) ≤ X := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · rcases hX.eq_or_lt with hX0 | hXp
    · rw [← hX0]; simp; rw [← hB0]; simp
    exfalso
    have h1 := h (X / A) (by positivity)
    rw [← hB0, zero_div, add_zero, div_mul_cancel₀ _ hApos.ne'] at h1
    linarith
  · set a := Real.sqrt A
    set c := Real.sqrt B
    have hsA : a * a = A := Real.mul_self_sqrt hA
    have hsB : c * c = B := Real.mul_self_sqrt hB
    have ha : 0 < a := Real.sqrt_pos.mpr hApos
    have hc : 0 < c := Real.sqrt_pos.mpr hBpos
    have h1 := h (c / a) (by positivity)
    have e1 : c / a * A = a * c := by
      rw [← hsA]; field_simp
    have e2 : B / (c / a) = a * c := by
      rw [← hsB]; field_simp
    rw [e1, e2] at h1
    have : X ≤ a * c := by linarith
    calc X ^ 2 ≤ (a * c) ^ 2 := pow_le_pow_left₀ hX this 2
      _ = A * B := by rw [← hsA, ← hsB]; ring

theorem norm_sq_sub_sq (x y : ℂ) : ‖x ^ 2 - y ^ 2‖ = ‖x - y‖ * ‖x + y‖ := by
  rw [show x ^ 2 - y ^ 2 = (x - y) * (x + y) by ring, norm_mul]

end Young.Filler
