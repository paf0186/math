/- Source: claude-young-review, Review/Lemma1/Final.lean. -/
import WithBV.Review.Lemma1.Weak
import WithBV.Review.Almost.Final

/-!
# `AlmostTuples` and the H(64m) headline from Teravainen's Theorem 1.1

`forms18_of_weak` takes `Forms18` from the `o(1)` form of Lemma 1, with
error `1/z` and the product cut at `log(Y)/100`. The end-to-end theorems
then rest on Young's Lemmas 5.1 and 5.2, Siegel-Walfisz, the prime number
theorem for `theta`, Teravainen's Theorem 1.1 as published, Siegel's
theorem and (short).
-/

open Finset Real Filter Topology

namespace Review.Lemma1

open Review.Almost

/-- `Forms18` from the `o(1)` form of Lemma 1. -/
theorem forms18_of_weak (hL1 : Lemma1Weak) : Forms18 := by
  obtain ⟨K, hK, hL⟩ := hL1
  set B0 : ℝ := 2 ^ (18 * 37) * exp 400
  have B00 : 0 ≤ B0 := by positivity
  refine ⟨1 + 1600 * K * B0, by positivity, ?_⟩
  have tY : Tendsto (fun X : ℕ => Real.log (Y X)) atTop atTop := tendsto_Lg
  filter_upwards [eventually_ge_atTop 800] with z hz
  have zR : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  filter_upwards [hL z (by omega) (1 / z) (by positivity),
    tY.eventually_ge_atTop (100 * ((z : ℝ) + 1))] with X ⟨M0, hM0, hMK, hT⟩ hlog
  set Pz := ∏ p ∈ primesIn 3 z, Ealm p univ
  refine ⟨M0 * Pz, fun σ => ?_⟩
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  set V := Y X ^ 7 / (Δ X : ℝ) ^ 6
  have V0 : 0 ≤ V := by have := Y_pos X; positivity
  set R := ⌊Real.log (Y X) / 100⌋₊
  have hzR : z ≤ R := by
    apply Nat.le_floor; rw [le_div_iff₀ (by norm_num)]; linarith
  have hs := hT σ
  rw [prod_split z R (by omega) hzR σ] at hs
  set Qσ := ∏ p ∈ primesIn (z + 1) R, Ealm p (Sσ σ)
  have hQ : |Qσ - 1| ≤ 1600 / z := by
    have ts := tail_sum z R (by omega)
    have : 800 / (z : ℝ) ≤ 1 := by rw [div_le_one zR]; exact_mod_cast (show 800 ≤ z by omega)
    have pn := prod_near_one (primesIn (z + 1) R) (fun p => Ealm p (Sσ σ)) (fun p => 400 / (p : ℝ) ^ 2)
      (fun p hp => by
        have pp := (mem_filter.mp hp).2
        have := (mem_Icc.mp (mem_filter.mp hp).1).1
        exact Ealm_near_one pp (by omega) (Sσ σ)) (ts.trans this)
    have : 2 * (800 / (z : ℝ)) = 1600 / z := by ring
    linarith
  have Pz0 : 0 ≤ Pz := prod_nonneg fun p _ => Ealm_nonneg p univ
  have PzB : Pz ≤ B0 := Pz_le z
  have mid : |M0 * Pz * Qσ - M0 * Pz| ≤ K * V * B0 * (1600 / z) := by
    rw [show M0 * Pz * Qσ - M0 * Pz = M0 * Pz * (Qσ - 1) by ring, abs_mul,
      abs_of_nonneg (by positivity)]
    have : M0 * Pz ≤ K * V * B0 := mul_le_mul hMK PzB Pz0 (by positivity)
    exact mul_le_mul this hQ (abs_nonneg _) (by positivity)
  calc |Tσ z X σ - M0 * Pz|
      ≤ |Tσ z X σ - M0 * (Pz * Qσ)| + |M0 * Pz * Qσ - M0 * Pz| := by
        have := abs_sub_le (Tσ z X σ) (M0 * (Pz * Qσ)) (M0 * Pz)
        rw [show M0 * (Pz * Qσ) = M0 * Pz * Qσ by ring] at this ⊢
        exact this
    _ ≤ 1 / z * V + K * V * B0 * (1600 / z) := add_le_add hs mid
    _ = (1 + 1600 * K * B0) / z * V := by field_simp

/-- `AlmostTuples` from published theorems, Siegel's theorem and (short). -/
theorem almostTuples_of_tera (y51 : Review.Published.YoungLemma51Two)
    (y52 : Review.Published.YoungLemma52One) (sw : Review.Published.SiegelWalfiszAP)
    (pnt : Review.Published.ThetaPNT) (tera : TeravainenThm11) (sz : SiegelZeroFree)
    (sh : Short) : Young.Tuples.AlmostTuples :=
  almostTuples_of_published y51 y52 sw (forms18_of_weak (lemma1_weak tera sz))
    (model_of sh sw pnt)

/-- The H(64m) headline from the same inputs and `ThreeLogSmooth`. -/
theorem six_doublings_of_tera {κ n₀ : ℕ}
    (smooth : ButsonTowers.ShortIntervalLengths.ThreeLogSmooth κ n₀)
    (y51 : Review.Published.YoungLemma51Two) (y52 : Review.Published.YoungLemma52One)
    (sw : Review.Published.SiegelWalfiszAP) (pnt : Review.Published.ThetaPNT)
    (tera : TeravainenThm11) (sz : SiegelZeroFree) (sh : Short) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in Filter.atTop,
      ((Young.oddMissing64 x).card : ℝ) ≤ ε * x :=
  Young.Headlines.six_doublings smooth (almostTuples_of_tera y51 y52 sw pnt tera sz sh)

end Review.Lemma1
