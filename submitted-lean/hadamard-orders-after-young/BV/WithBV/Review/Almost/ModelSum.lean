/- Source: claude-young-review, Review/Almost/ModelSum.lean. -/
import WithBV.Review.Almost.ModelLower

/-!
# The kernel sums sit below `F_{B_z}(n)` (almost.tex Section 5)

For odd `n` in `[X, 2X]`, `t in [n, n+1)` and a kernel `phi_m` centered for
`n/X`, the sum over classes `r' < W` of the kernel sums `S_{r'}(t)` is at most
`F_{B_z}(n)`: each nonzero term is a distinct admissible triple, and its value
is at most the corresponding term of `F_{B_z}(n)` because `b, phi_m <= 1`.
-/

open Finset Real

namespace Review.Almost

theorem aN_le (X z n r' L : ℕ) : aN X z n r' L ≤ cz z ^ 2 * lam (2 * L - 1) := by
  unfold aN
  have := lam_nonneg (2 * L - 1)
  have : 0 ≤ cz z ^ 2 * lam (2 * L - 1) := by positivity
  split_ifs <;> linarith

set_option maxHeartbeats 4000000 in
theorem kernel_le_F {X z n m : ℕ} {t : ℝ} (hY : 1000 ≤ Y X)
    (hXY : 100000 * Y X ^ 2 ≤ X) (hΔ : 2 ≤ Δ X) (hn : Odd n) (hn1 : X ≤ n) (hn2 : n ≤ 2 * X)
    (ht1 : (n : ℝ) ≤ t) (ht2 : t < n + 1)
    (hc : |(n : ℝ) / X * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1| ≤ 0.051) :
    ∑ r' ∈ range (Ws z), Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t ≤
      F (Bz z) X n := by
  classical
  set NL := ⌊7.1 * Y X⌋₊ + 1
  set NQ := ⌊Q X / 3⌋₊ + 1
  set g : ℕ × ℕ × ℕ → ℝ := fun x =>
    if x.2.2 % dz X z = rc X z x.1 % dz X z then
      aN X z n x.1 x.2.1 * lam x.2.2 * (bBump : ℝ → ℝ) (x.2.2 / Q X) *
        (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t)) else 0 with hg_def
  have e1 : ∑ r' ∈ range (Ws z), Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t =
      ∑ x ∈ range (Ws z) ×ˢ range NL ×ˢ range NQ, g x := by
    rw [sum_product]
    refine sum_congr rfl fun r' _ => ?_
    unfold Skern
    rw [sum_product]
    refine sum_congr rfl fun L _ => ?_
    rw [sum_filter]
  set φm : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun x => (x.2.2, x.2.1, (n - x.2.2 * x.2.1) / 2)
  set f : ℕ × ℕ × ℕ → ℝ := fun x => lam x.1 * lam (2 * x.2.1 - 1) * Bz z x.2.1 x.2.2
  set T := (range (Ws z) ×ˢ range NL ×ˢ range NQ).filter (fun x => g x ≠ 0)
  have hT : ∀ x ∈ T, φm x ∈ (adm X).filter (fun x => x.1 * x.2.1 + 2 * x.2.2 = n) ∧
      g x ≤ f (φm x) ∧ x.1 = x.2.2 % Ws z := by
    intro x hx
    obtain ⟨hx0, hg⟩ := mem_filter.mp hx
    have r'W : x.1 < Ws z := mem_range.mp (mem_product.mp hx0).1
    by_cases hq : x.2.2 % dz X z = rc X z x.1 % dz X z
    swap
    · exact absurd (by simp only [hg_def, if_neg hq]) hg
    have hg' : aN X z n x.1 x.2.1 * lam x.2.2 * (bBump : ℝ → ℝ) (x.2.2 / Q X) *
        (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t)) ≠ 0 := by
      simpa only [hg_def, if_pos hq] using hg
    have ha : aN X z n x.1 x.2.1 ≠ 0 := fun h => hg' (by rw [h]; ring)
    have hl : lam x.2.2 ≠ 0 := fun h => hg' (by rw [h]; ring)
    have hb : (bBump : ℝ → ℝ) (x.2.2 / Q X) ≠ 0 := fun h => hg' (by rw [h]; ring)
    have hφ : (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t)) ≠ 0 :=
      fun h => hg' (by rw [h]; ring)
    obtain ⟨A1, A2, A3⟩ := term_adm hY hXY hΔ hn hn1 hn2 ht1 ht2 hc ha hl hb hφ hq
    refine ⟨mem_filter.mpr ⟨A1, A2⟩, ?_, ?_⟩
    · simp only [hg_def, if_pos hq, f, φm]
      rw [A3]
      have b0 : 0 ≤ (bBump : ℝ → ℝ) (x.2.2 / Q X) := bBump_props.2.1 _
      have b1 : (bBump : ℝ → ℝ) (x.2.2 / Q X) ≤ 1 := bBump_props.2.2.2.2 _
      have k0 := (kBump_props m).2.2.1 (Q X * log (x.2.1 * x.2.2 / t))
      have k1 := (kBump_props m).2.2.2.1 (Q X * log (x.2.1 * x.2.2 / t))
      have a0 := aN_nonneg X z n x.1 x.2.1
      have a1 := aN_le X z n x.1 x.2.1
      have l0 := lam_nonneg x.2.2
      have bk : (bBump : ℝ → ℝ) (x.2.2 / Q X) * (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t))
          ≤ 1 := by nlinarith
      calc aN X z n x.1 x.2.1 * lam x.2.2 * (bBump : ℝ → ℝ) (x.2.2 / Q X) *
            (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t))
          = (aN X z n x.1 x.2.1 * lam x.2.2) * ((bBump : ℝ → ℝ) (x.2.2 / Q X) *
            (kBump m : ℝ → ℝ) (Q X * log (x.2.1 * x.2.2 / t))) := by ring
        _ ≤ aN X z n x.1 x.2.1 * lam x.2.2 * 1 :=
          mul_le_mul_of_nonneg_left bk (mul_nonneg a0 l0)
        _ ≤ cz z ^ 2 * lam (2 * x.2.1 - 1) * lam x.2.2 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right a1 l0
        _ = _ := by ring
    · have dW : Ws z ∣ dz X z := ⟨2 * Δ X, by unfold dz; ring⟩
      rw [← Nat.mod_mod_of_dvd _ dW, hq, Nat.mod_mod_of_dvd _ dW, (rc_mod X z x.1).2,
        Nat.mod_eq_of_lt r'W]
  have inj : Set.InjOn φm T := by
    intro x hx y hy h
    have h1 : x.2.2 = y.2.2 := congrArg Prod.fst h
    have h2 : x.2.1 = y.2.1 := congrArg (fun w => w.2.1) h
    have h3 : x.1 = y.1 := by rw [(hT x hx).2.2, (hT y hy).2.2, h1]
    exact Prod.ext h3 (Prod.ext h2 h1)
  rw [e1, ← sum_filter_ne_zero]
  calc ∑ x ∈ T, g x ≤ ∑ x ∈ T, f (φm x) := sum_le_sum fun x hx => (hT x hx).2.1
    _ = ∑ x ∈ T.image φm, f x := (sum_image inj).symm
    _ ≤ F (Bz z) X n := by
      unfold F
      apply sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact (hT x hx).1
      · intro y _ _
        have := lam_nonneg y.1
        have := lam_nonneg (2 * y.2.1 - 1)
        have : 0 ≤ Bz z y.2.1 y.2.2 := mul_nonneg (Cz_nonneg _ _) (Cz_nonneg _ _)
        positivity

end Review.Almost
