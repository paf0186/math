/- Source: claude-short-khale, WithBV/ShortKhale/GenMeanFinal.lean. -/
import WithBV.ShortKhale.GenMeanGlue
import WithBV.ShortKhale.MeanMoment

/-!
# deduction.tex Section 6: the bound for the mean square, and `ShortOfVK`
-/

open Real Complex Finset MeasureTheory FourierTransform Filter

noncomputable section

namespace ShortKhale.Gen

open Review.Almost (lam)

/-- `P(2πξ) = Σ_L (a_L/L) L^{-2πiξ}`. -/
def Pd (X : ℝ) (a : ℕ → ℝ) (ξ : ℝ) : ℂ :=
  dpoly (RL X) (fun L => ((a L / L : ℝ) : ℂ)) (fun n : ℕ => Real.log n) ξ

lemma sum_aL_ph (X : ℝ) (a : ℕ → ℝ) (ξ : ℝ) :
    ∑ L ∈ RL X, aL a L * ph (Real.log L) ξ = Pd X a ξ := by
  unfold Pd dpoly
  refine sum_congr rfl fun L _ => ?_
  simp only [aL, ph]
  congr 2
  push_cast; ring

lemma fourier_FFs (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (h : Std (Q X) φ b) (ξ : ℝ) :
    𝓕 (FFs b φ X d r a) ξ =
      Pd X a ξ * ((Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)) * 𝓕 (gt (Q X) φ) ξ) := by
  unfold FFs
  rw [fourier_FF h, fourier_Fq h, sum_aL_ph, sum_cq_ph, B0_eq b X d h.hT h.hbs]

lemma fourier_Fqs (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (h : Std (Q X) φ b) (ξ : ℝ) :
    𝓕 (Fq (Q X) φ b (Rq X d r) (cq b X) (κd d)) ξ =
      (Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)) * 𝓕 (gt (Q X) φ) ξ := by
  rw [fourier_Fq h, sum_cq_ph, B0_eq b X d h.hT h.hbs]

/-- The mean square of the error is at most `4X^2 ∫ |P|^2 |𝓕 Fq|^2`. -/
lemma ms_le_fourier (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (h : Std (Q X) φ b) {R : ℝ}
    (hR : ∀ s, R < |s| → φ s = 0) (hX : 0 < X) (hL0 : ∀ L, a L ≠ 0 → 0 < L)
    (hu : ∀ t ∈ Set.Icc (X : ℝ) (2 * X), ∀ L, a L ≠ 0 → ∀ v,
      |Real.log t - Real.log L - v| ≤ R / Q X → b (Real.exp v / Q X) = 1) :
    ∫ t in Set.Icc (X : ℝ) (2 * X), (Skern b φ X d r a t - Mkern φ X d a t) ^ 2 / t ≤
      4 * (X : ℝ) ^ 2 * ∫ ξ, ‖Pd X a ξ‖ ^ 2 *
        ‖𝓕 (Fq (Q X) φ b (Rq X d r) (cq b X) (κd d)) ξ‖ ^ 2 := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (FFs b φ X d r a) :=
    FF_contDiff (Rq X d r) (cq b X) (κd d) (RL X) (aL a) h
  have hcs : HasCompactSupport (FFs b φ X d r a) :=
    FF_hcs (Rq X d r) (cq b X) (κd d) (RL X) (aL a) h
  have hint : Integrable (fun u => ‖FFs b φ X d r a u‖ ^ 2) := by
    have := ((hcs.toSchwartzMap hcd).memLp 2 (by norm_num)).integrable_norm_pow (by norm_num)
    simpa using this
  have hcov := cov_bound (fun t => (Skern b φ X d r a t - Mkern φ X d a t) ^ 2 / t)
    (FFs b φ X d r a) X hX' hint (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hX' ht.1
      have e := kern_eq_FFs b φ X d r a h hR t ht0 hL0 (hu t ht)
      rw [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
      field_simp)
  refine hcov.trans (le_of_eq ?_)
  congr 1
  rw [← plancherel hcd hcs]
  congr 1; ext ξ
  rw [fourier_FFs b φ X d r a h ξ, fourier_Fqs b φ X d r h ξ, norm_mul, mul_pow]

lemma integral_inv_sq_add_sq (U : ℝ) (hU : 0 < U) :
    ∫ ξ : ℝ, (ξ ^ 2 + U ^ 2)⁻¹ = π / U := by
  have e : ∀ ξ : ℝ, (ξ ^ 2 + U ^ 2)⁻¹ = (U ^ 2)⁻¹ * (1 + (ξ / U) ^ 2)⁻¹ := by
    intro ξ; field_simp; ring
  simp_rw [e]
  rw [integral_const_mul, Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) U,
    integral_univ_inv_one_add_sq, abs_of_pos hU, smul_eq_mul]
  field_simp

lemma integrable_inv_sq_add_sq (U : ℝ) (hU : 0 < U) :
    Integrable (fun ξ : ℝ => (ξ ^ 2 + U ^ 2)⁻¹) := by
  have e : (fun ξ : ℝ => (ξ ^ 2 + U ^ 2)⁻¹) = fun ξ => (U ^ 2)⁻¹ * (1 + (ξ / U) ^ 2)⁻¹ := by
    ext ξ; field_simp; ring
  rw [e]
  exact (integrable_inv_one_add_sq.comp_div hU.ne').const_mul _

/-- deduction.tex Section 6 in abstract form. -/
lemma J_bound (b φ : ℝ → ℝ) (X : ℝ) (d r : ℕ) (a : ℕ → ℝ) (h : Std (Q X) φ b)
    (U η0 V Pinf Bmax G1 G2 W MB : ℝ) (k : ℕ) (hU : 0 < U) (hη : 0 < η0)
    (hP : ∀ ξ, ‖Pd X a ξ‖ ≤ Pinf)
    (hVK : ∀ ξ, |ξ| ≤ U → ‖Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)‖ ≤ V)
    (hBm : ∀ ξ, ‖Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)‖ ≤ Bmax)
    (hG1 : ∀ ξ, ‖𝓕 (gt (Q X) φ) ξ‖ ≤ G1)
    (hG2 : ∀ ξ, 2 * π * |ξ| * ‖𝓕 (gt (Q X) φ) ξ‖ ≤ G2)
    (hW : ∫ u, ‖Fq (Q X) φ b (Rq X d r) (cq b X) (κd d) u‖ ^ 2 ≤ W)
    (hMB : ∫ ξ in Set.Icc (-U) U, ‖Pd X a ξ‖ ^ (2 * k) ≤ MB) :
    ∫ ξ, ‖Pd X a ξ‖ ^ 2 * ‖𝓕 (Fq (Q X) φ b (Rq X d r) (cq b X) (κd d)) ξ‖ ^ 2 ≤
      η0 ^ 2 * W + Pinf ^ 2 * V ^ 2 * G1 ^ 2 / η0 ^ (2 * k) * MB +
        Pinf ^ 2 * Bmax ^ 2 * G2 ^ 2 / (2 * π * U) := by
  set Fqs := Fq (Q X) φ b (Rq X d r) (cq b X) (κd d)
  have hpi := Real.pi_pos
  have hP0 : 0 ≤ Pinf := (norm_nonneg _).trans (hP 0)
  have hBm0 : 0 ≤ Bmax := (norm_nonneg _).trans (hBm 0)
  have hG10 : 0 ≤ G1 := (norm_nonneg _).trans (hG1 0)
  have hG20 : 0 ≤ G2 := by have := hG2 0; simp at this; linarith [norm_nonneg (𝓕 (gt (Q X) φ) 0)]
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hVK 0 (by simp; linarith))
  set c2 := Pinf ^ 2 * V ^ 2 * G1 ^ 2 / η0 ^ (2 * k)
  set c3 := Pinf ^ 2 * Bmax ^ 2 * G2 ^ 2 / (4 * π ^ 2) * 2
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have hcd := Fq_contDiff (Rq X d r) (cq b X) (κd d) h
  have hcs := Fq_hcs (Rq X d r) (cq b X) (κd d) h
  -- integrability of `‖𝓕 Fq‖^2`
  have hFi : Integrable (fun ξ => ‖𝓕 Fqs ξ‖ ^ 2) := by
    have := ((𝓕 (hcs.toSchwartzMap hcd)).memLp 2 (by norm_num)).integrable_norm_pow (by norm_num)
    have e : (⇑(hcs.toSchwartzMap hcd) : ℝ → ℂ) = Fqs := rfl
    simp only [SchwartzMap.fourier_coe, e] at this
    exact this
  have hPc : Continuous (Pd X a) := dpoly_continuous _ _ _
  have hI2 : Integrable (Set.indicator (Set.Icc (-U) U) fun ξ => c2 * ‖Pd X a ξ‖ ^ (2 * k)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      ((by fun_prop : Continuous fun ξ => c2 * ‖Pd X a ξ‖ ^ (2 * k)).integrableOn_Icc)
  have hI3 : Integrable (fun ξ : ℝ => c3 * (ξ ^ 2 + U ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq U hU).const_mul _
  have hpt : ∀ ξ, ‖Pd X a ξ‖ ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 ≤
      η0 ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 + Set.indicator (Set.Icc (-U) U)
        (fun ξ => c2 * ‖Pd X a ξ‖ ^ (2 * k)) ξ + c3 * (ξ ^ 2 + U ^ 2)⁻¹ := by
    intro ξ
    have hF : ‖𝓕 Fqs ξ‖ = ‖Bsum b X d r (2 * π * ξ) - B0 b X d (2 * π * ξ)‖ *
        ‖𝓕 (gt (Q X) φ) ξ‖ := by rw [fourier_Fqs b φ X d r h ξ, norm_mul]
    have hind : 0 ≤ Set.indicator (Set.Icc (-U) U) (fun ξ => c2 * ‖Pd X a ξ‖ ^ (2 * k)) ξ :=
      Set.indicator_nonneg (fun _ _ => by positivity) _
    have h3 : 0 ≤ c3 * (ξ ^ 2 + U ^ 2)⁻¹ := by positivity
    by_cases hsmall : ‖Pd X a ξ‖ ≤ η0
    · have : ‖Pd X a ξ‖ ^ 2 ≤ η0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsmall 2
      nlinarith [sq_nonneg ‖𝓕 Fqs ξ‖]
    push Not at hsmall
    by_cases hξ : ξ ∈ Set.Icc (-U) U
    · rw [Set.indicator_of_mem hξ]
      have hv := hVK ξ (abs_le.mpr ⟨hξ.1, hξ.2⟩)
      have hFle : ‖𝓕 Fqs ξ‖ ≤ V * G1 := by
        rw [hF]; exact mul_le_mul hv (hG1 ξ) (norm_nonneg _) hV0
      have hratio : 1 ≤ (‖Pd X a ξ‖ / η0) ^ (2 * k) :=
        one_le_pow₀ ((one_le_div hη).mpr hsmall.le)
      have e : c2 * ‖Pd X a ξ‖ ^ (2 * k) = Pinf ^ 2 * V ^ 2 * G1 ^ 2 * (‖Pd X a ξ‖ / η0) ^ (2 * k) := by
        simp only [c2]; rw [div_pow]; field_simp
      rw [e]
      have h1 : ‖Pd X a ξ‖ ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 ≤ Pinf ^ 2 * (V * G1) ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hP ξ) 2)
          (pow_le_pow_left₀ (norm_nonneg _) hFle 2) (by positivity) (by positivity)
      have h2 : Pinf ^ 2 * (V * G1) ^ 2 ≤ Pinf ^ 2 * V ^ 2 * G1 ^ 2 * (‖Pd X a ξ‖ / η0) ^ (2 * k) := by
        rw [mul_pow, ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hratio
      nlinarith [sq_nonneg ‖𝓕 Fqs ξ‖]
    · rw [Set.indicator_of_notMem hξ]
      have hU' : U < |ξ| := by
        by_contra hc; push Not at hc; exact hξ (abs_le.mp hc)
      have hξ0 : 0 < |ξ| := lt_trans hU hU'
      have hg : ‖𝓕 (gt (Q X) φ) ξ‖ ≤ G2 / (2 * π * |ξ|) := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact hG2 ξ
      have hFle : ‖𝓕 Fqs ξ‖ ≤ Bmax * (G2 / (2 * π * |ξ|)) := by
        rw [hF]; exact mul_le_mul (hBm ξ) hg (norm_nonneg _) hBm0
      have hsq : ξ ^ 2 + U ^ 2 ≤ 2 * ξ ^ 2 := by
        have : U ^ 2 ≤ |ξ| ^ 2 := pow_le_pow_left₀ hU.le hU'.le 2
        rw [sq_abs] at this; linarith
      have hc3' : ‖Pd X a ξ‖ ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 ≤ c3 * (ξ ^ 2 + U ^ 2)⁻¹ := by
        have h1 : ‖Pd X a ξ‖ ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 ≤
            Pinf ^ 2 * (Bmax * (G2 / (2 * π * |ξ|))) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hP ξ) 2)
            (pow_le_pow_left₀ (norm_nonneg _) hFle 2) (by positivity) (by positivity)
        have hx2 : 0 < ξ ^ 2 := by rw [← sq_abs]; exact pow_pos hξ0 2
        set K := Pinf ^ 2 * Bmax ^ 2 * G2 ^ 2 / (4 * π ^ 2)
        have hK0 : 0 ≤ K := by positivity
        have e : Pinf ^ 2 * (Bmax * (G2 / (2 * π * |ξ|))) ^ 2 = K * (1 / ξ ^ 2) := by
          simp only [K]; rw [mul_pow, div_pow, mul_pow, mul_pow, sq_abs]; field_simp; ring
        have e3 : c3 * (ξ ^ 2 + U ^ 2)⁻¹ = K * (2 / (ξ ^ 2 + U ^ 2)) := by
          simp only [c3, K]; field_simp
        rw [e] at h1; rw [e3]
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK0)
        rw [div_le_div_iff₀ hx2 (by positivity)]
        linarith
      nlinarith [sq_nonneg ‖𝓕 Fqs ξ‖]
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ => by positivity)
    (((hFi.const_mul (η0 ^ 2)).add hI2).add hI3) (Filter.Eventually.of_forall hpt)
  simp only [Pi.add_apply] at hle
  have hA : Integrable (fun ξ => η0 ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2 +
      Set.indicator (Set.Icc (-U) U) (fun ξ => c2 * ‖Pd X a ξ‖ ^ (2 * k)) ξ) :=
    (hFi.const_mul _).add hI2
  have hA' : Integrable (fun ξ => η0 ^ 2 * ‖𝓕 Fqs ξ‖ ^ 2) := hFi.const_mul _
  rw [integral_add hA hI3, integral_add hA' hI2,
    integral_const_mul, integral_const_mul, integral_inv_sq_add_sq U hU,
    integral_indicator measurableSet_Icc, integral_const_mul] at hle
  have hpl : ∫ ξ, ‖𝓕 Fqs ξ‖ ^ 2 = ∫ u, ‖Fqs u‖ ^ 2 := plancherel hcd hcs
  rw [hpl] at hle
  refine hle.trans ?_
  have e3 : c3 * (π / U) = Pinf ^ 2 * Bmax ^ 2 * G2 ^ 2 / (2 * π * U) := by
    simp only [c3]; field_simp; ring
  rw [e3]
  gcongr

end ShortKhale.Gen
