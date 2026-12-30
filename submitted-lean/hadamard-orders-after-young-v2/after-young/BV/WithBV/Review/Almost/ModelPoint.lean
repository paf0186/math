/- Source: claude-young-review, Review/Almost/ModelPoint.lean. -/
import WithBV.Review.Almost.ShortUse

/-!
# Pointwise lower bound for `F_{B_z}(n)` (almost.tex Section 5)

For `t in [n, n+1)`: `F_{B_z}(n) >= 0.028 iota M prod_p f_p(n) - sum_{r'} |E_{r'}(t)|`,
where `iota <= int phi_m(s) e^(s/Q) ds`; and that integral is at least `0.005`
once `Q >= 11`.
-/

open Finset Real MeasureTheory

namespace Review.Almost

/-- `int phi_m(s) e^(s/Q) ds >= 0.005` for `Q >= 11`. -/
theorem kernel_integral (m : ℕ) (Qv : ℝ) (hQ : 11 ≤ Qv) :
    0.005 ≤ ∫ s, (kBump m : ℝ → ℝ) s * exp (s / Qv) := by
  obtain ⟨hc, hcs, h0, h1, hsupp⟩ := kBump_props m
  set φ : ℝ → ℝ := ⇑(kBump m)
  set c : ℝ := -(5.1 / (1 + (m + 1 / 2) / 50))
  have cI : -5.1 ≤ c := by
    have : (1 : ℝ) ≤ 1 + (m + 1 / 2) / 50 := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith [show (0 : ℝ) ≤ (m + 1 / 2) / 50 by positivity]
    have : (5.1 : ℝ) / (1 + (m + 1 / 2) / 50) ≤ 5.1 := div_le_self (by norm_num) this
    simp only [c]; linarith
  have φi : Integrable φ := hc.continuous.integrable_of_hasCompactSupport hcs
  have φe : Integrable (fun s => φ s * exp (s / Qv)) :=
    (hc.continuous.mul (continuous_exp.comp (continuous_id.div_const _))).integrable_of_hasCompactSupport
      (hcs.mul_right)
  -- e^(s/Q) >= 1/2 on the support
  have pt : ∀ s, φ s / 2 ≤ φ s * exp (s / Qv) := by
    intro s
    by_cases hs : φ s = 0
    · rw [hs]; simp
    · have hsc := hsupp s hs
      have := (abs_lt.mp hsc).1
      have Qp : 0 < Qv := by linarith
      have e1 : -(1 / 2 : ℝ) ≤ s / Qv := by
        rw [le_div_iff₀ Qp]; nlinarith
      have e2 : (1 / 2 : ℝ) ≤ exp (s / Qv) := by
        have := add_one_le_exp (s / Qv); linarith
      have := h0 s
      nlinarith
  -- int phi >= 0.01: phi = 1 on the closed ball of radius 0.005
  have ball : (0.01 : ℝ) ≤ ∫ s, φ s := by
    have one : ∀ s ∈ Metric.closedBall c 0.005, φ s = 1 := fun s hs =>
      (kBump m).one_of_mem_closedBall hs
    have e : ∫ s in Metric.closedBall c 0.005, φ s = 0.01 := by
      rw [setIntegral_congr_fun measurableSet_closedBall one, setIntegral_const,
        Real.volume_real_closedBall (by norm_num)]
      norm_num
    rw [← e]
    exact setIntegral_le_integral φi (ae_of_all _ h0)
  calc (0.005 : ℝ) ≤ (∫ s, φ s) / 2 := by linarith
    _ = ∫ s, φ s / 2 := (integral_div _ _).symm
    _ ≤ _ := integral_mono (φi.div_const 2) φe pt

/-- `F_{B_z}(n) >= 0.028 iota M prod_p f_p(n) - sum_{r'} |S_{r'}(t) - M_{r'}(t)|`. -/
theorem F_lower {X z n m : ℕ} {t ι : ℝ} (hz : 2 ≤ z) (hY : 1000 ≤ Y X)
    (hXY : 100000 * Y X ^ 2 ≤ X) (hΔ : 2 ≤ Δ X) (hn : Odd n) (hn1 : X ≤ n) (hn2 : n ≤ 2 * X)
    (ht1 : (n : ℝ) ≤ t) (ht2 : t < n + 1)
    (hc : |(n : ℝ) / X * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1| ≤ 0.051)
    (harm : ∀ L1 : ℕ, 1 ≤ L1 → Nat.Coprime (2 * L1 - 1) (2 * dz X z) →
      0.007 / (dz X z).totient ≤
        ∑ L ∈ (Lwin (Y X)).filter (fun L => L % dz X z = L1 % dz X z), lam (2 * L - 1) / L)
    (hι : 0 ≤ ι) (hI : ι ≤ ∫ s, (kBump m : ℝ → ℝ) s * exp (s / Q X)) :
    0.028 * ι * M X * ∏ p ∈ primesIn 3 z, fK n p -
        ∑ r' ∈ range (Ws z), |Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t -
          Mkern (kBump m) X (dz X z) (aN X z n r') t| ≤ F (Bz z) X n := by
  have Yp := Y_pos X
  have Xp : (0 : ℝ) < X := by nlinarith
  have hXt : (X : ℝ) ≤ t := by
    have : (X : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have mv := main_value X z n (kBump m) t hz hn (by omega) Xp hXt harm (hι.trans hI)
  have kl := kernel_le_F (m := m) (z := z) hY hXY hΔ hn hn1 hn2 ht1 ht2 hc
  have F0 : 0 ≤ ∏ p ∈ primesIn 3 z, fK n p := prod_nonneg fun p _ => fK_nonneg n p
  have M0 := (M_pos X).le
  have a : 0.028 * ι * M X * ∏ p ∈ primesIn 3 z, fK n p ≤
      0.028 * (∫ s, (kBump m : ℝ → ℝ) s * exp (s / Q X)) * M X * ∏ p ∈ primesIn 3 z, fK n p := by
    gcongr
  have b : ∑ r' ∈ range (Ws z), Mkern (kBump m) X (dz X z) (aN X z n r') t -
      ∑ r' ∈ range (Ws z), |Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t -
          Mkern (kBump m) X (dz X z) (aN X z n r') t| ≤
      ∑ r' ∈ range (Ws z), Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun r' _ => ?_
    have := neg_abs_le (Skern bBump (kBump m) X (dz X z) (rc X z r') (aN X z n r') t -
          Mkern (kBump m) X (dz X z) (aN X z n r') t)
    linarith
  linarith

/-- Cauchy-Schwarz: `sum |E| <= e` when `sum E^2 <= e^2/#s`. -/
theorem sum_abs_le_of_sq {s : Finset ℕ} (E : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e) (hs : 0 < s.card)
    (h : ∑ i ∈ s, E i ^ 2 ≤ e ^ 2 / s.card) : ∑ i ∈ s, |E i| ≤ e := by
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => |E i|)
  simp only [sq_abs] at cs
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs
  have : (∑ i ∈ s, |E i|) ^ 2 ≤ e ^ 2 := by
    calc _ ≤ (s.card : ℝ) * ∑ i ∈ s, E i ^ 2 := cs
      _ ≤ (s.card : ℝ) * (e ^ 2 / s.card) := mul_le_mul_of_nonneg_left h hc.le
      _ = e ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (sum_nonneg fun i _ => abs_nonneg _) he two_ne_zero).mp this

end Review.Almost
