/- Source: claude-short-khale, WithBV/ShortKhale/GenContourShift.lean. -/
import WithBV.ShortKhale.GenContourPole

/-!
# The rectangle: Cauchy's theorem and the residue at `p = -i xi`

On the rectangle with corners `-eta - iH` and `1 + iH`, the contour integral of
`gInt` is `2 pi i` times `bhat(p) Q^p` for the principal character and `0` otherwise.
-/

open Real Complex Filter MeasureTheory Set Topology Asymptotics

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma rect_mem {η H : ℝ} (hη : 0 < η) (hH : 0 < H) (s : ℂ) :
    s ∈ Rectangle (-η - H * I) (1 + H * I) ↔ -η ≤ s.re ∧ s.re ≤ 1 ∧ -H ≤ s.im ∧ s.im ≤ H := by
  rw [mem_Rect (by simp; linarith) (by simp; linarith)]
  simp

lemma gInt_differentiableAt {b : ℝ → ℝ} (hb : AdmB b) (X : ℝ) (hQ : 0 < Q X) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (ξ : ℝ) {s : ℂ} (h1 : 1 + ξ * I + s ≠ 1 ∨ χ ≠ 1)
    (hL : χ.LFunction (1 + ξ * I + s) ≠ 0) : DifferentiableAt ℂ (gInt b X χ ξ) s := by
  have hQ0 : (Q X : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hF : DifferentiableAt ℂ (fun s : ℂ => Fχ χ (1 + ξ * I + s)) s :=
    (Fχ_differentiableAt χ h1 hL).comp s ((differentiableAt_const _).add differentiableAt_id)
  exact ((hb.bhat_differentiable s).mul ((differentiableAt_id).const_cpow (Or.inl hQ0))).mul hF

/-- Cauchy and the residue theorem on the rectangle. -/
lemma rect_identity {b : ℝ → ℝ} (hb : AdmB b) (X : ℝ) (hQ : 0 < Q X) {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (ξ : ℝ) {η H : ℝ} (hη : 0 < η) (hη1 : η < 1) (hH : |ξ| < H)
    (hnz : ∀ s : ℂ, -η ≤ s.re → s.re ≤ 1 → |s.im| ≤ H → (1 + ξ * I + s ≠ 1 ∨ χ ≠ 1) →
      χ.LFunction (1 + ξ * I + s) ≠ 0) :
    RectangleIntegral (gInt b X χ ξ) (-η - H * I) (1 + H * I) =
      2 * π * I * (if χ = 1 then bhat b (-(ξ : ℂ) * I) * (Q X : ℂ) ^ (-(ξ : ℂ) * I) else 0) := by
  have hH0 : 0 < H := lt_of_le_of_lt (abs_nonneg _) hH
  have hzw1 : (-η - H * I).re ≤ (1 + H * I).re := by simp; linarith
  have hzw2 : (-η - H * I).im ≤ (1 + H * I).im := by simp; linarith
  have hmem : ∀ s ∈ Rectangle (-η - H * I) (1 + H * I),
      -η ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ H := by
    intro s hs
    rw [rect_mem hη hH0] at hs
    exact ⟨hs.1, hs.2.1, abs_le.mpr ⟨hs.2.2.1, hs.2.2.2⟩⟩
  by_cases hχ : χ = 1
  · subst hχ
    rw [if_pos rfl]
    set p : ℂ := -(ξ : ℂ) * I with hp
    have hpole := gInt_pole hb X hQ d ξ
    have hnhds : Rectangle (-η - H * I) (1 + H * I) ∈ 𝓝 p := by
      rw [rectangle_mem_nhds_iff, uIoo_of_le hzw1, uIoo_of_le hzw2]
      simp only [mem_reProdIm, mem_Ioo, hp]
      simp
      exact ⟨hη, by linarith [le_abs_self ξ], by linarith [neg_abs_le ξ]⟩
    have hholo : HolomorphicOn (gInt b X (1 : DirichletCharacter ℂ d) ξ)
        (Rectangle (-η - H * I) (1 + H * I) \ {p}) := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := hmem s hs.1
      have hne : 1 + ξ * I + s ≠ 1 := by
        intro h; apply hs.2; simp only [mem_singleton_iff, hp]; linear_combination h
      exact (gInt_differentiableAt hb X hQ _ ξ (Or.inl hne)
        (hnz s h1 h2 h3 (Or.inl hne))).differentiableWithinAt
    have := ResidueTheoremOnRectangleWithSimplePole' hzw1 hzw2 hnhds hholo hpole
    rw [RectangleIntegral', smul_eq_mul] at this
    have h2π : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [← this]
    field_simp
  · rw [if_neg hχ, mul_zero]
    apply HolomorphicOn.vanishesOnRectangle (U := Rectangle (-η - H * I) (1 + H * I)) _ subset_rfl
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hmem s hs
    exact (gInt_differentiableAt hb X hQ χ ξ (Or.inr hχ)
      (hnz s h1 h2 h3 (Or.inr hχ))).differentiableWithinAt

end ShortKhale.Gen
