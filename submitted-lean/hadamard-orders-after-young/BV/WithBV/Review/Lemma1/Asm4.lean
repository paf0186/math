/- Source: claude-young-review, Review/Lemma1/Asm4.lean. -/
import WithBV.Review.Lemma1.Asm3

/-!
# Assembly, part 4: the bound for one `T_sigma`
-/

open Finset Real

namespace Review.Lemma1

open Review.Almost ArithmeticFunction

theorem stepA_total {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (z : ℕ) (Y : ℝ) (hY : 10 ≤ Y) (hYN : 15 * Y ≤ N) (σ : Fin 4 × Fin 2 → Bool) (c0 w1 c1 s1 : ℝ)
    (hw1 : 3 ≤ w1) (hz1 : z ≤ ⌊w1⌋₊) (hc1 : 0 ≤ c1)
    (hT1 : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w1) ≤ c1)
    (hsc1 : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ cramer w1 n)
    (hs10 : 0 ≤ s1) (hs1 : ∀ n : ℕ, 3 * Y ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ s1) :
    ‖Ssum Δ N (Wσ z Y σ) - Ssum Δ N (Wm z ⌊w1⌋₊ σ Y)‖ ≤
      18 * (Gerr P N Y (Real.log (15 * Y) + Ew w1 + cz z + 1) (Btf Y w1) c1 +
        (2 * N + 1) ^ 7 * ((Real.log (15 * Y) + Ew w1 + cz z + 1) ^ 17 * s1)) := by
  have hY1 : 1 ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have E1 := Ew_nonneg w1
  have cz0 := cz_nonneg z
  rw [Ssum_telescope]
  refine (norm_sum_le _ _).trans (sum18_le _ _ fun j => ?_)
  have := stepA_slot hP2 hPN Δ hΔ z Y hY hYN σ c0 w1 hw1 hz1 c1 hc1 hT1
    (Real.log (15 * Y) + Ew w1 + cz z + 1) (Btf Y w1) s1 (by linarith)
    (by unfold Btf; linarith) hs10
    (fun i n => (norm_Wσ_le hY1 σ i n).trans (by linarith))
    (fun i n => (norm_Wm_le hw1 hz1 hY1 σ i n).trans (by unfold Ew at E1 ⊢; linarith))
    j (TA_bound hY1 hw1 hsc1 j) (Dind_bound hY1 hw1 hsc1 j) (TS_bound hY2 hs10 hs1 j)
  unfold Gerr; exact this

theorem stepB_total {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (z : ℕ) (Y : ℝ) (hY : 10 ≤ Y) (hYN : 15 * Y ≤ N) (σ : Fin 4 × Fin 2 → Bool)
    (c0 w1 w2 c1 c2 s1 s2 : ℝ) (hw1 : 3 ≤ w1) (hw2 : 3 ≤ w2) (hz2 : z ≤ ⌊w2⌋₊)
    (h21 : ⌊w2⌋₊ ≤ ⌊w1⌋₊) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hT1 : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w1) ≤ c1)
    (hT2 : ∀ j, normI 17 (X0f Y j) (H0f Y j) (diffT c0 w2) ≤ c2)
    (hsc1 : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ cramer w1 n)
    (hsc2 : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w2 n - cramer w2 n‖ ≤ cramer w2 n)
    (hs10 : 0 ≤ s1) (hs20 : 0 ≤ s2)
    (hs1 : ∀ n : ℕ, 3 * Y ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ s1)
    (hs2 : ∀ n : ℕ, 3 * Y ≤ n → ‖siegelModel c0 w2 n - cramer w2 n‖ ≤ s2) :
    ‖Ssum Δ N (Wm z ⌊w1⌋₊ σ Y) - Ssum Δ N (Wm z ⌊w2⌋₊ σ Y)‖ ≤
      18 * (Gerr P N Y (Ew w1 + cz z + 1) (Btf Y w1) c2 +
          Gerr P N Y (Ew w1 + cz z + 1) (Btf Y w1) c1 +
          (2 * N + 1) ^ 7 * ((Ew w1 + cz z + 1) ^ 17 * s2) +
          (2 * N + 1) ^ 7 * ((Ew w1 + cz z + 1) ^ 17 * s1)) := by
  have hY1 : 1 ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by linarith
  have l0 : 0 ≤ Real.log (15 * Y) := Real.log_nonneg (by linarith)
  have E1 := Ew_nonneg w1
  have cz0 := cz_nonneg z
  have hz1 : z ≤ ⌊w1⌋₊ := hz2.trans h21
  have Emono : Ew w2 ≤ Ew w1 := Ew_mono h21 (by
    have : 2 ≤ ⌊w2⌋₊ := Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ w2 by linarith))
    omega)
  rw [Ssum_telescope]
  refine (norm_sum_le _ _).trans (sum18_le _ _ fun j => ?_)
  have hBt : 1 ≤ Btf Y w1 := by unfold Btf; linarith
  have := stepB_slot hP2 hPN Δ hΔ z Y hY hYN σ c0 w1 w2 hw1 hw2 hz1 hz2 c1 c2 hc1 hc2
    hT1 hT2 (Ew w1 + cz z + 1) (Btf Y w1) s1 s2 (by linarith) hBt hs10 hs20
    (fun i n => (norm_Wm_le hw1 hz1 hY1 σ i n).trans (by unfold Ew at E1 ⊢; linarith))
    (fun i n => (norm_Wm_le hw2 hz2 hY1 σ i n).trans (by unfold Ew at Emono E1 ⊢; linarith))
    j (D_bound hY1 hw1 hsc1 j)
    (fun n => (D_bound hY1 hw2 hsc2 j n).trans (by unfold Btf; linarith))
    (Dind_bound hY1 hw1 hsc1 j)
    (fun n => (Dind_bound hY1 hw2 hsc2 j n).trans (by unfold Btf; linarith))
    (TS_bound hY2 hs10 hs1 j) (TS_bound hY2 hs20 hs2 j)
  unfold Gerr; exact this

/-- The bound for one `T_sigma`. -/
theorem sigma_bound (z X : ℕ) (hz : 2 ≤ z) (σ : Fin 4 × Fin 2 → Bool) (c0 w1 w2 c1 c2 s1 s2 : ℝ)
    {P N : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (hPN : 20 * N < P)
    (hY : 10 ≤ Y X) (hX : 8 * Y X < X) (hYN : 16 * Y X ≤ N)
    (hw1 : 3 ≤ w1) (hw2 : 3 ≤ w2) (hz2 : z ≤ ⌊w2⌋₊) (h21 : ⌊w2⌋₊ ≤ ⌊w1⌋₊)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hT1 : ∀ j, normI 17 (X0f (Y X) j) (H0f (Y X) j) (diffT c0 w1) ≤ c1)
    (hT2 : ∀ j, normI 17 (X0f (Y X) j) (H0f (Y X) j) (diffT c0 w2) ≤ c2)
    (hsc1 : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ cramer w1 n)
    (hsc2 : ∀ n : ℕ, 1 ≤ n → ‖siegelModel c0 w2 n - cramer w2 n‖ ≤ cramer w2 n)
    (hs10 : 0 ≤ s1) (hs20 : 0 ≤ s2)
    (hs1 : ∀ n : ℕ, 3 * Y X ≤ n → ‖siegelModel c0 w1 n - cramer w1 n‖ ≤ s1)
    (hs2 : ∀ n : ℕ, 3 * Y X ≤ n → ‖siegelModel c0 w2 n - cramer w2 n‖ ≤ s2)
    (hQ : 8 * Y X + ((2 * Δ X * ∏ p ∈ primesIn 3 ⌊w2⌋₊, p : ℕ) : ℝ) + 1 ≤ N) :
    ‖((Tσ z X σ : ℝ) : ℂ) - M0c (Δ X) N (Y X) *
        ∏ p ∈ primesIn 3 ⌊w2⌋₊, (Ealm p (if p ≤ z then univ else Sσ σ) : ℂ)‖ ≤
      18 * (Gerr P N (Y X) (Real.log (15 * Y X) + Ew w1 + cz z + 1) (Btf (Y X) w1) c1 +
          (2 * N + 1) ^ 7 * ((Real.log (15 * Y X) + Ew w1 + cz z + 1) ^ 17 * s1)) +
      18 * (Gerr P N (Y X) (Ew w1 + cz z + 1) (Btf (Y X) w1) c2 +
          Gerr P N (Y X) (Ew w1 + cz z + 1) (Btf (Y X) w1) c1 +
          (2 * N + 1) ^ 7 * ((Ew w1 + cz z + 1) ^ 17 * s2) +
          (2 * N + 1) ^ 7 * ((Ew w1 + cz z + 1) ^ 17 * s1)) +
      Merr (Δ X) N ⌊w2⌋₊ := by
  have hΔ := Δ_pos X
  have hR2 : 2 ≤ ⌊w2⌋₊ := Nat.le_floor (by exact_mod_cast (show (2 : ℝ) ≤ w2 by linarith))
  have hYN' : 15 * Y X ≤ N := by linarith
  rw [Tσ_eq (z := z) (N1 := N) σ hY (by linarith) hX]
  have split : ∀ A B C M : ℂ, A - M = (A - B) + (B - C) + (C - M) := fun A B C M => by ring
  rw [split _ (Ssum (Δ X) N (Wm z ⌊w1⌋₊ σ (Y X))) (Ssum (Δ X) N (Wm z ⌊w2⌋₊ σ (Y X)))]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact stepA_total hP2 hPN (Δ X) hΔ z (Y X) hY hYN' σ c0 w1 c1 s1 hw1 (hz2.trans h21) hc1
      hT1 hsc1 hs10 hs1
  · exact stepB_total hP2 hPN (Δ X) hΔ z (Y X) hY hYN' σ c0 w1 w2 c1 c2 s1 s2 hw1 hw2 hz2 h21
      hc1 hc2 hT1 hT2 hsc1 hsc2 hs10 hs20 hs1 hs2
  · have h := main_term z ⌊w2⌋₊ (Δ X) _ N hz hR2 rfl (Y X) (by linarith) σ hQ
    unfold Merr
    refine le_of_eq_of_le ?_ h
    congr 2
    unfold M0c; ring

end Review.Lemma1
