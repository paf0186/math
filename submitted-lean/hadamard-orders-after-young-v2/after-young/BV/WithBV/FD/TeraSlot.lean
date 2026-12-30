/- Source: claude-review-four, Young/FD/TeraSlot.lean. -/
import WithBV.FD.SlotBounds

/-!
# The Teravainen slot

For a slot function `f * ind(X', H) * e(beta n)`, the von Neumann bound and
Teravainen's interval norm give `|hybrid| <= P^7 B^17 c` whenever
`normI 17 X' H f <= c`. `gZ_phase` and `ind_dvd_avg` (with `ee`, `ph_eq`)
are copied from claude-young-review's Review/Lemma1/{SBound,Cong}.lean.
-/

open Finset Real

namespace Young.FD
open Young.Review Young.FM Review.Lemma1

theorem gZ_phase {k : ℕ} (f : ℤ → ℂ) (β : ℝ) :
    gZ (k + 2) (fun n => f n * ph β n) = gZ (k + 2) f := by
  unfold gZ
  exact tsum_congr fun p => cubeProd_phase f β p.1 p.2

/-- `e(t) = exp(2 pi i t)`. -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

theorem ph_eq (β : ℝ) (n : ℤ) : ph β n = ee (β * n) := by
  unfold ph ee; push_cast; ring_nf

/-- `1[m | k] = E_{a mod m} e(a k / m)`. -/
theorem ind_dvd_avg (m : ℕ) (hm : 1 ≤ m) (k : ℤ) :
    (if (m : ℤ) ∣ k then (1 : ℂ) else 0) = avg fun a : Fin m => ee ((a : ℝ) * k / m) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  set ζ : ℂ := ee ((k : ℝ) / m)
  have pw : ∀ a : ℕ, ee ((a : ℝ) * k / m) = ζ ^ a := by
    intro a
    simp only [ζ, ee, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  unfold avg
  rw [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun a => ee ((a : ℝ) * k / m)) m]
  simp only [pw]
  by_cases hd : (m : ℤ) ∣ k
  · rw [if_pos hd]
    obtain ⟨c, hc⟩ := hd
    have : ζ = 1 := by
      simp only [ζ, ee]
      rw [Complex.exp_eq_one_iff]
      refine ⟨c, ?_⟩
      rw [hc]; push_cast; field_simp
    simp only [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp
  · rw [if_neg hd]
    have h1 : ζ ≠ 1 := by
      intro h
      simp only [ζ, ee] at h
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
      apply hd
      refine ⟨n, ?_⟩
      have : ((k : ℝ) / m : ℂ) = n := by
        have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have := hn
        rw [show (2 * ↑π * Complex.I * ((k : ℝ) / m : ℝ) : ℂ) = ((k : ℝ) / m : ℂ) * (2 * π * Complex.I) by
          push_cast; ring] at this
        exact mul_right_cancel₀ hpi this
      have : (k : ℝ) / m = n := by exact_mod_cast this
      have : (k : ℝ) = m * n := by field_simp at this; linarith
      exact_mod_cast this
    have hm' : ζ ^ m = 1 := by
      rw [← pw m]
      simp only [ee]
      rw [Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; field_simp⟩
    rw [geom_sum_eq h1, hm']
    simp

/-- The class indicator as a combination of phases. -/
theorem ind_dvd_phases (m : ℕ) (hm : 1 ≤ m) (a n : ℤ) :
    (if (m : ℤ) ∣ n - a then (1 : ℂ) else 0) =
      ∑ t : Fin m, ((m : ℂ)⁻¹ * ee (-((t : ℝ) * a / m))) * ph ((t : ℝ) / m) n := by
  rw [ind_dvd_avg m hm]
  unfold avg
  rw [Fintype.card_fin, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [ph_eq, mul_assoc, ee_mul]
  congr 2; push_cast; ring
where
  ee_mul (s t : ℝ) : ee s * ee t = ee (s + t) := by
    unfold ee; rw [← Complex.exp_add]; push_cast; ring_nf

theorem pow_chain {A G c Q : ℝ} {k : ℕ} (hQ : 0 < Q) (hA : 0 ≤ A) (hG : G ≤ c ^ k) :
    A ^ k * Q⁻¹ * (Q * G) ≤ (A * c) ^ k := by
  calc A ^ k * Q⁻¹ * (Q * G) = A ^ k * G := by field_simp
    _ ≤ A ^ k * c ^ k := mul_le_mul_of_nonneg_left hG (pow_nonneg hA k)
    _ = (A * c) ^ k := (mul_pow A c k).symm

/-- The Teravainen slot bound. -/
theorem tera_slot {P N N1 : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (W W' : Fin 18 → ℤ → ℂ)
    (j : Fin 18) (f : ℤ → ℂ) (X' H β c : ℝ) (hc : 0 ≤ c)
    (hI : ∀ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H → 0 ≤ n ∧ n < N)
    (hne : ∃ n : ℤ, X' < n ∧ (n : ℝ) ≤ X' + H)
    (hb : normI 17 X' H f ≤ c)
    (hW : ∀ i u, W i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (hW' : ∀ i u, W' i u ≠ 0 → 0 ≤ u ∧ u < N ∧ Odd u)
    (B : ℝ) (hB : 0 < B) (hWB : ∀ i u, ‖W i u‖ ≤ B) (hW'B : ∀ i u, ‖W' i u‖ ≤ B)
    (hN1 : 3 * N ≤ 2 * N1) (hP1 : 2 * N1 < P) (hPM : 6 * N1 + 1 + N ≤ P) (hPN : 18 * N ≤ P) :
    ‖Bsum (hyb W W' j (fun n => f n * Review.Lemma1.ind X' H n * ph β n)) N1‖ ≤ (P : ℝ) ^ 7 * B ^ 17 * c := by
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have supp : ∀ u, f u * Review.Lemma1.ind X' H u ≠ 0 → 0 ≤ u ∧ u < N := by
    intro u hu
    have h2 := right_ne_zero_of_mul hu
    unfold Review.Lemma1.ind at h2; split_ifs at h2 with h
    · exact hI u h
    · exact absurd rfl h2
  have key := gvn_slot hP2 W W' j (fun n => f n * Review.Lemma1.ind X' H n * ph β n)
    (fun u hu => supp u (left_ne_zero_of_mul hu)) hW hW' B hB hWB hW'B hN1 hP1 hPM hPN
  rw [gZ_phase (k := 15) (fun n => f n * Review.Lemma1.ind X' H n) β] at key
  have ge := gZ_eq (P := P) (N := N) (k := 17) (fun n => f n * Review.Lemma1.ind X' H n) supp
    (by omega) (by omega)
  have tg := tera_gS (P := P) (N := N) (k := 16) f X' H c hc hI hne (by omega) (by omega) hb
  have hre : (gZ 17 (fun n => f n * Review.Lemma1.ind X' H n)).re =
      (P : ℝ) ^ 18 * (gS 17 (lift P (fun n => f n * Review.Lemma1.ind X' H n))).re := by
    rw [ge, show ((P : ℂ) ^ (17 + 1)) = (((P : ℝ) ^ 18 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [hre] at key
  have bound : ‖Bsum (hyb W W' j (fun n => f n * Review.Lemma1.ind X' H n * ph β n)) N1‖ ^ (2 ^ 17) ≤
      ((P : ℝ) ^ 7 * B ^ 17 * c) ^ (2 ^ 17) := by
    exact key.trans (pow_chain (by positivity) (by positivity) tg)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (pow_ne_zero _ two_ne_zero)).mp bound

end Young.FD
