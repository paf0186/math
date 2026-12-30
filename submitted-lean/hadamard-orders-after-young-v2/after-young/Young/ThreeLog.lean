/- Source: claude-review-base, ThreeLog.lean. -/
import Young.DrappeauShao

/-! `ThreeLogSmooth` from three.tex Sections 1-2 (codex-young-cutoff): every
`n ≥ 2^3900` is a sum of three products of factors at most `16 t^128`,
`t < log₂ n`. This is the form before the weakening to `2^(bits j)` in
`Young.Explicit.Products`. -/

namespace Young.AppendixA
open ButsonTowers.ShortIntervalLengths

/-- Three products with factors at most `16 (log₂ n)^128` (three.tex Sec 1:
`A < (2P₀)^2 ≤ 16 t^128`, `P₀ = 2^⌈64 log₂ t⌉`, `t < ln n`). -/
def ThreeSmallProducts : Prop :=
  ∀ n : ℕ, 2^3900 ≤ n → ∃ L : List (List ℕ), L.length = 3 ∧ (L.map List.prod).sum = n ∧
    ∀ l ∈ L, ∀ a ∈ l, 0 < a ∧ a ≤ 16 * (n.log2)^128

theorem threeLogSmooth_of_products (h : ThreeSmallProducts) : ThreeLogSmooth 150 (2^3900) := by
  intro n hn
  obtain ⟨L, len, sum, ok⟩ := h n hn
  match L, len with
  | [l₁, l₂, l₃], _ =>
    refine ⟨l₁.prod, l₂.prod, l₃.prod, by simpa [add_assoc] using sum, ?_⟩
    have n0 : 0 < n := (Nat.two_pow_pos _).trans_le hn
    have big : 3900 ≤ n.log2 := (Nat.le_log2 n0.ne').mpr hn
    clear hn
    -- log₂ n ≤ ln n / ln 2 ≤ 2 ln n, and 16 (log₂ n)^128 ≤ (ln n)^150
    have lb : (n.log2 : ℝ) * Real.log 2 ≤ Real.log n := by
      have : ((2^n.log2 : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.le_log2 n0.ne').mp le_rfl
      have := Real.log_le_log (by positivity) this
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have l2 := Real.log_two_gt_d9
    have hL : (n.log2 : ℝ) / 2 ≤ Real.log n := by nlinarith [Nat.cast_nonneg (α := ℝ) n.log2]
    have bound : ((16 * n.log2^128 : ℕ) : ℝ) ≤ Real.log n ^ 150 := by
      have b3900 : (3900:ℝ) ≤ n.log2 := by exact_mod_cast big
      have step : (16:ℝ) * (n.log2:ℝ)^128 ≤ ((n.log2:ℝ)/2)^150 := by
        have L0 : (0:ℝ) ≤ n.log2 := by positivity
        have p22 : (128:ℝ)^22 ≤ (n.log2:ℝ)^22 := pow_le_pow_left₀ (by norm_num) (by linarith) 22
        have e : ((n.log2:ℝ)/2)^150 = (n.log2:ℝ)^128 * ((n.log2:ℝ)^22 / 2^150) := by ring
        rw [e]
        have c : (16:ℝ) * 2^150 ≤ 128^22 := by norm_num
        have : (16:ℝ) ≤ (n.log2:ℝ)^22 / 2^150 := by
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [mul_comm (16 : Real)]
        exact mul_le_mul_of_nonneg_left this (pow_nonneg L0 128)
      push_cast
      exact step.trans (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hL 150)
    have each : ∀ l ∈ [l₁, l₂, l₃], 0 < l.prod ∧
        ∀ p : ℕ, p.Prime → p ∣ l.prod → (p:ℝ) ≤ (Real.log n)^150 := by
      intro l hl
      refine ⟨List.prod_pos fun a ha => (ok l hl a ha).1, fun p hp hd => ?_⟩
      obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
      have h1 : p ≤ 16 * n.log2^128 := (Nat.le_of_dvd (ok l hl a ha).1 hpa).trans (ok l hl a ha).2
      have h2 : (p:ℝ) ≤ ((16 * n.log2^128 : ℕ) : ℝ) := Nat.cast_le.mpr h1
      exact h2.trans bound
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact each l₁ (by simp)
    · exact each l₂ (by simp)
    · exact each l₃ (by simp)

end Young.AppendixA
