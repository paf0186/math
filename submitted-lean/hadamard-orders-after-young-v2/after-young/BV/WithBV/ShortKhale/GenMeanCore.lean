/- Source: claude-short-khale, WithBV/ShortKhale/GenMeanCore.lean. -/
import WithBV.ShortKhale.GenMeanConcrete

/-!
# The bound for one scale `X`
-/

open Real Complex Finset MeasureTheory FourierTransform Filter

noncomputable section

namespace ShortKhale.Gen

open Review.Almost (lam)

lemma Pd_eq_filter (X : ℝ) (a : ℕ → ℝ) :
    Pd X a = dpoly ((RL X).filter fun L => a L ≠ 0) (fun L => ((a L / L : ℝ) : ℂ))
      (fun n : ℕ => Real.log n) := by
  ext ξ
  unfold Pd dpoly
  rw [sum_filter_of_ne]
  intro L _ h hL
  apply h; simp [hL]

lemma Pd_moment (X : ℝ) (a : ℕ → ℝ) (α β : ℝ) (hα : 7 ≤ α) (hY : 1 ≤ Y X)
    (ha0 : ∀ L, 0 ≤ a L) (haX : ∀ L, a L ≤ Real.log X ^ 2)
    (hsupp : ∀ L, a L ≠ 0 → α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X) (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    (hN : (β * Y X) ^ k ≤ N) (U : ℝ) (hU : 0 < U) :
    ∫ ξ in Set.Icc (-U) U, ‖Pd X a ξ‖ ^ (2 * k) ≤
      Real.exp π * (U + 2 * N) * ((Real.log X ^ 2) ^ (2 * k) / (α * Y X) ^ k *
        (1 + Real.log N) ^ (k * k)) := by
  rw [Pd_eq_filter]
  have hY0 := Y_pos X
  apply moment_bound _ (fun L => a L / L) k hk (α * Y X) (β * Y X) (Real.log X ^ 2) U N
    (by nlinarith) (fun L hL => hsupp L (mem_filter.mp hL).2)
    (fun L _ => div_nonneg (ha0 L) (Nat.cast_nonneg _))
    (fun L _ => div_le_div_of_nonneg_right (haX L) (Nat.cast_nonneg _)) (by positivity) hN hU

/-- The mean square at one scale, with every constant explicit. -/
lemma core_bound (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (α β : ℝ) (h : Std (Q X) φ b)
    (hb1 : ∀ y ∈ Set.Icc (0.13 : ℝ) 0.30, b y = 1)
    {R Φ Bb V η0 : ℝ} (hR0 : 0 < R) (hR : ∀ s, R < |s| → φ s = 0)
    (hR' : ∀ s, R < |s| → deriv φ s = 0) (hΦ : ∀ s, |φ s| ≤ Φ) (hBb : ∀ y, |b y| ≤ Bb)
    (hX : 0 < X) (h25 : 25 * R ≤ Q X) (h3 : 3 ≤ Q X) (hY : 1 ≤ Y X)
    (hα : 7 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 7.1) (hd : 1 ≤ d)
    (ha0 : ∀ L, 0 ≤ a L) (haX : ∀ L, a L ≤ Real.log X ^ 2)
    (hsupp : ∀ L, a L ≠ 0 → α * Y X ≤ L ∧ (L : ℝ) ≤ β * Y X)
    (hVK : ∀ ξ, |ξ| ≤ (X : ℝ) ^ 2 → ‖Bsum b X d r ξ - B0 b X d ξ‖ ≤ V)
    (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : (β * Y X) ^ k ≤ N) (hη : 0 < η0) :
    ∫ t in Set.Icc (X : ℝ) (2 * X), (Skern b φ X d r a t - Mkern φ X d a t) ^ 2 / t ≤
      4 * (X : ℝ) ^ 2 * (η0 ^ 2 * (2 * (10 * Bb * Real.log (Q X) / Q X * (3 * Φ) * (2 * R + 1) +
          Bb * (3 * (∫ s, |φ s|) / Q X)) ^ 2) +
        (Real.log X ^ 2) ^ 2 * V ^ 2 * (3 * (∫ s, |φ s|) / Q X) ^ 2 / η0 ^ (2 * k) *
          (Real.exp π * ((X : ℝ) ^ 2 / (2 * π) + 2 * N) * ((Real.log X ^ 2) ^ (2 * k) /
            (α * Y X) ^ k * (1 + Real.log N) ^ (k * k))) +
        (Real.log X ^ 2) ^ 2 * (10 * Bb * Real.log (Q X) + 2 * Bb) ^ 2 *
          (3 * (∫ s, |deriv φ s|) + 3 * ∫ s, |φ s|) ^ 2 / (2 * π * ((X : ℝ) ^ 2 / (2 * π)))) := by
  have hpi := Real.pi_pos
  have hT := h.hT
  have hRT : R ≤ Q X := by linarith
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hU : (0 : ℝ) < (X : ℝ) ^ 2 / (2 * π) := by positivity
  have hBb0 : 0 ≤ Bb := (abs_nonneg _).trans (hBb 0)
  have hlQ : 0 ≤ Real.log (Q X) := Real.log_nonneg (by linarith)
  have hms := ms_le_fourier b φ X d r a h hR hX (fun L hL => by
      have := (hsupp L hL).1; have hY0 := Y_pos X
      exact_mod_cast (show (0 : ℝ) < L by nlinarith))
    (fun t ht L hL v hv => b_one b hb1 X α β R hα hβ hX hR0 h25 t ht L (hsupp L hL) v hv)
  refine hms.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine J_bound b φ X d r a h ((X : ℝ) ^ 2 / (2 * π)) η0 V (Real.log X ^ 2)
    (10 * Bb * Real.log (Q X) + 2 * Bb) (3 * (∫ s, |φ s|) / Q X)
    (3 * (∫ s, |deriv φ s|) + 3 * ∫ s, |φ s|) _ _ k hU hη
    (Pd_bound X a α β hα hαβ hβ hY ha0 haX hsupp)
    (fun ξ hξ => hVK _ (by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      rw [le_div_iff₀ (by positivity)] at hξ; linarith))
    (Bdiff_bound b X d r hd h3 h.hbs hBb)
    (fourier_gt_le_l1 h hR hRT)
    (fourier_gt_le_deriv h hR hR' hRT (by linarith))
    (Fq_sq_le h hΦ hR hR0 (by linarith) (by positivity) hBb (κd_norm d hd)
      (fun q _ => cq_bound b X (by linarith) h.hbs hBb q)
      (fun q _ hq => cq_support b X hT h.hbs q hq))
    (Pd_moment X a α β hα hY ha0 haX hsupp k hk N hN _ hU)

end ShortKhale.Gen
