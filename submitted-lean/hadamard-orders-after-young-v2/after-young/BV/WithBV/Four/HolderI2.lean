/- Source: claude-review-four, Young/Review/HolderI2.lean. -/
import WithBV.Four.Blocks52

/-!
# The second Holder integral from Young's Lemma 5.2

four-second.tex: `G(D)^6` is at most the mean of `G(f)^48` over the eight
factors `f` of `D` (submultiplicativity and AM-GM). Each resulting sum is
bounded by summing first over the variable in which `f` has coefficient
`±1` (`blockL`, `blockV` at `J = 48`), then the other variables at `J = 0`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem amgm8 (y : Fin 8 → ℝ) (hy : ∀ i, 0 ≤ y i) : ∏ i, y i ≤ (∑ i, y i ^ 8) / 8 := by
  have h := Real.geom_mean_le_arith_mean_weighted (s := univ) (fun _ => (1:ℝ)/8)
    (fun i => y i ^ 8) (fun _ _ => by norm_num) (by simp) (fun i _ => pow_nonneg (hy i) 8)
  have e : ∀ i, (y i ^ 8) ^ ((1:ℝ)/8) = y i := by
    intro i
    rw [show ((1:ℝ)/8) = ((8:ℕ):ℝ)⁻¹ by norm_num]
    exact pow_rpow_inv_natCast (hy i) (by norm_num)
  simp only [e] at h
  rw [← mul_sum] at h
  linarith

theorem Gz_nonneg (k : ℤ) : 0 ≤ Gz k := le_trans zero_le_one (Gz_one_le k)

/-- `G(D) <= G(L) G(L') prod G(f_i)` for the six differences. -/
theorem Gz_D_le (L v L' v' : ℕ) :
    Gz (Dz L v L' v') ≤ Gz L * Gz L' * (Gz ((v:ℤ) - v') * Gz ((v:ℤ) - (L - v + 1)) *
      Gz ((v:ℤ) - (L' - v' + 1)) * Gz ((v':ℤ) - (L - v + 1)) *
      Gz ((v':ℤ) - (L' - v' + 1)) * Gz (((L:ℤ) - v + 1) - (L' - v' + 1))) := by
  have g := Gz_mul_le
  have n := fun k => le_trans zero_le_one (Gz_one_le k)
  unfold Dz
  refine (g _ _).trans (mul_le_mul ((g _ _)) ?_ (n _) (mul_nonneg (n _) (n _)))
  refine (g _ _).trans (mul_le_mul ?_ le_rfl (n _) (by repeat (first | apply mul_nonneg | exact Gz_nonneg _)))
  refine (g _ _).trans (mul_le_mul ?_ le_rfl (n _) (by repeat (first | apply mul_nonneg | exact Gz_nonneg _)))
  refine (g _ _).trans (mul_le_mul ?_ le_rfl (n _) (by repeat (first | apply mul_nonneg | exact Gz_nonneg _)))
  refine (g _ _).trans (mul_le_mul ?_ le_rfl (n _) (by repeat (first | apply mul_nonneg | exact Gz_nonneg _)))
  exact g _ _

theorem amgm8' {a b c d e f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    a * b * c * d * e * f * g * h ≤ (a^8 + b^8 + c^8 + d^8 + e^8 + f^8 + g^8 + h^8) / 8 := by
  have := amgm8 ![a, b, c, d, e, f, g, h] (by
    intro i; fin_cases i <;> simp <;> assumption)
  simpa [Fin.prod_univ_eight, Fin.sum_univ_eight] using this

/-- Pointwise: `G(D)^6 <= (1/8) sum of G(f)^48` over the eight factors. -/
theorem G6_le (L v L' v' : ℕ) :
    Gf (Dz L v L' v').natAbs ^ 6 ≤ (Gz L ^ 48 + Gz L' ^ 48 + Gz ((v:ℤ) - v') ^ 48 +
      Gz ((v:ℤ) - (L - v + 1)) ^ 48 + Gz ((v:ℤ) - (L' - v' + 1)) ^ 48 +
      Gz ((v':ℤ) - (L - v + 1)) ^ 48 + Gz ((v':ℤ) - (L' - v' + 1)) ^ 48 +
      Gz (((L:ℤ) - v + 1) - (L' - v' + 1)) ^ 48) / 8 := by
  have n := Gz_nonneg
  have a := amgm8' (pow_nonneg (n L) 6) (pow_nonneg (n L') 6) (pow_nonneg (n ((v:ℤ) - v')) 6)
    (pow_nonneg (n ((v:ℤ) - (L - v + 1))) 6) (pow_nonneg (n ((v:ℤ) - (L' - v' + 1))) 6)
    (pow_nonneg (n ((v':ℤ) - (L - v + 1))) 6) (pow_nonneg (n ((v':ℤ) - (L' - v' + 1))) 6)
    (pow_nonneg (n (((L:ℤ) - v + 1) - (L' - v' + 1))) 6)
  simp only [← pow_mul] at a
  have d := Gz_D_le L v L' v'
  have hD : Gf (Dz L v L' v').natAbs = Gz (Dz L v L' v') := rfl
  rw [hD]
  calc Gz (Dz L v L' v') ^ 6 ≤ (Gz L * Gz L' * (Gz ((v:ℤ) - v') * Gz ((v:ℤ) - (L - v + 1)) *
      Gz ((v:ℤ) - (L' - v' + 1)) * Gz ((v':ℤ) - (L - v + 1)) *
      Gz ((v':ℤ) - (L' - v' + 1)) * Gz (((L:ℤ) - v + 1) - (L' - v' + 1)))) ^ 6 :=
        pow_le_pow_left₀ (Gz_nonneg _) d 6
    _ = _ := by ring
    _ ≤ _ := a

/-- Generic rearrangement: bound by the `(L, v)` weight times a constant. -/
theorem sum4_le_left (Ls' Vs' : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (H : ℝ)
    (h : ∀ L ∈ Ls', ∀ v ∈ Vs', ∑ L' ∈ Ls', ∑ v' ∈ Vs', F L v L' v' ≤ w2 L v * H) :
    ∑ L ∈ Ls', ∑ v ∈ Vs', ∑ L' ∈ Ls', ∑ v' ∈ Vs', F L v L' v' ≤
      (∑ L ∈ Ls', ∑ v ∈ Vs', w2 L v) * H := by
  rw [sum_mul]
  exact sum_le_sum fun L hL => by rw [sum_mul]; exact sum_le_sum fun v hv => h L hL v hv

theorem sum4_le_right (Ls' Vs' : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) (H : ℝ)
    (h : ∀ L' ∈ Ls', ∀ v' ∈ Vs', ∑ L ∈ Ls', ∑ v ∈ Vs', F L v L' v' ≤ w2 L' v' * H) :
    ∑ L ∈ Ls', ∑ v ∈ Vs', ∑ L' ∈ Ls', ∑ v' ∈ Vs', F L v L' v' ≤
      (∑ L ∈ Ls', ∑ v ∈ Vs', w2 L v) * H := by
  have e : ∑ L ∈ Ls', ∑ v ∈ Vs', ∑ L' ∈ Ls', ∑ v' ∈ Vs', F L v L' v' =
      ∑ L' ∈ Ls', ∑ v' ∈ Vs', ∑ L ∈ Ls', ∑ v ∈ Vs', F L v L' v' := by
    calc _ = ∑ L ∈ Ls', ∑ L' ∈ Ls', ∑ v ∈ Vs', ∑ v' ∈ Vs', F L v L' v' :=
          sum_congr rfl fun L _ => sum_comm
      _ = ∑ L' ∈ Ls', ∑ L ∈ Ls', ∑ v ∈ Vs', ∑ v' ∈ Vs', F L v L' v' := sum_comm
      _ = ∑ L' ∈ Ls', ∑ L ∈ Ls', ∑ v' ∈ Vs', ∑ v ∈ Vs', F L v L' v' :=
          sum_congr rfl fun L' _ => sum_congr rfl fun L _ => sum_comm
      _ = _ := sum_congr rfl fun L' _ => sum_comm
  rw [e]
  exact sum4_le_left Ls' Vs' (fun L' v' L v => F L v L' v') H h

section Facts
variable {Y A1 A0 B1 B0 : ℝ}

theorem lamV_nonneg (v : ℕ) : 0 ≤ lam (2*v-1) := lam_nonneg _

theorem V0_le (hY : 1 ≤ Y)
    (hbV0 : ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z), lam (2*v-1) * Gz ((v:ℤ) - z) ^ 0 ≤ B0 * Y) :
    ∑ v ∈ Vs Y, lam (2*v-1) ≤ B0 * Y := by
  have h := hbV0 (-1) (by norm_num; linarith)
  rw [filter_true_of_mem (fun v _ => by omega)] at h
  simpa using h

theorem inner0_le (hbL0 : ∀ v ∈ Vs Y, (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
        lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ 0 ≤ A0 * Y) (hY : 1 ≤ Y)
    (v : ℕ) (hv : v ∈ Vs Y) :
    lam (2*v-1) * ∑ L ∈ Ls Y, lam (L-1) * lam (2*L-2*v-1) ≤ lam (2*v-1) * (A0 * Y) := by
  by_cases hp : (2*v-1).Prime
  · have h := hbL0 v hv hp (-1) (by norm_num; linarith)
    rw [filter_true_of_mem (fun L _ => by omega)] at h
    simp only [pow_zero, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (lam_nonneg _)
  · have : lam (2*v-1) = 0 := by simp [lam, hp]
    rw [this, zero_mul, zero_mul]

theorem W_le (hY : 1 ≤ Y) (hA0 : 0 ≤ A0)
    (hbV0 : ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z), lam (2*v-1) * Gz ((v:ℤ) - z) ^ 0 ≤ B0 * Y)
    (hbL0 : ∀ v ∈ Vs Y, (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
        lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ 0 ≤ A0 * Y) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L v ≤ (B0 * Y) * (A0 * Y) := by
  rw [sum_comm]
  calc ∑ v ∈ Vs Y, ∑ L ∈ Ls Y, w2 L v
      = ∑ v ∈ Vs Y, lam (2*v-1) * ∑ L ∈ Ls Y, lam (L-1) * lam (2*L-2*v-1) := by
        refine sum_congr rfl fun v _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun L _ => by unfold w2; ring
    _ ≤ ∑ v ∈ Vs Y, lam (2*v-1) * (A0 * Y) := sum_le_sum fun v hv => inner0_le hbL0 hY v hv
    _ = (∑ v ∈ Vs Y, lam (2*v-1)) * (A0 * Y) := (sum_mul ..).symm
    _ ≤ (B0 * Y) * (A0 * Y) := mul_le_mul_of_nonneg_right (V0_le hY hbV0) (mul_nonneg hA0 (by linarith))

/-- The shifted inner sum, for any shift depending on `v`. -/
theorem I48_le (hY : 1 ≤ Y) (hA1 : 0 ≤ A1)
    (hbV0 : ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z), lam (2*v-1) * Gz ((v:ℤ) - z) ^ 0 ≤ B0 * Y)
    (hbL : ∀ v ∈ Vs Y, (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
      ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
        lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ 48 ≤ A1 * Y)
    (zf : ℕ → ℤ) (hz : ∀ v ∈ Vs Y, |((zf v : ℤ) : ℝ)| ≤ 41 * Y) :
    ∑ v ∈ Vs Y, lam (2*v-1) * ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ zf v),
      lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - zf v) ^ 48 ≤ (B0 * Y) * (A1 * Y) := by
  calc _ ≤ ∑ v ∈ Vs Y, lam (2*v-1) * (A1 * Y) := by
        refine sum_le_sum fun v hv => ?_
        by_cases hp : (2*v-1).Prime
        · exact mul_le_mul_of_nonneg_left (hbL v hv hp (zf v) (hz v hv)) (lam_nonneg _)
        · have : lam (2*v-1) = 0 := by simp [lam, hp]
          rw [this, zero_mul, zero_mul]
    _ = (∑ v ∈ Vs Y, lam (2*v-1)) * (A1 * Y) := (sum_mul ..).symm
    _ ≤ (B0 * Y) * (A1 * Y) := mul_le_mul_of_nonneg_right (V0_le hY hbV0) (mul_nonneg hA1 (by linarith))

end Facts

/-- The block estimates at one scale. -/
structure Blk (Y A1 A0 B1 B0 : ℝ) : Prop where
  hY : 1 ≤ Y
  hA1 : 0 ≤ A1
  hA0 : 0 ≤ A0
  hB1 : 0 ≤ B1
  hB0 : 0 ≤ B0
  bL : ∀ v ∈ Vs Y, (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
    ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
      lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ 48 ≤ A1 * Y
  bL0 : ∀ v ∈ Vs Y, (2*v-1).Prime → ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
    ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z),
      lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - z) ^ 0 ≤ A0 * Y
  bV : ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
    ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z), lam (2*v-1) * Gz ((v:ℤ) - z) ^ 48 ≤ B1 * Y
  bV0 : ∀ z : ℤ, |(z:ℝ)| ≤ 41 * Y →
    ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ z), lam (2*v-1) * Gz ((v:ℤ) - z) ^ 0 ≤ B0 * Y

section Sums
variable {Y A1 A0 B1 B0 : ℝ}

theorem rngL {L : ℕ} (h : L ∈ Ls Y) : 7*Y ≤ L ∧ (L:ℝ) ≤ 7.01*Y := ⟨(mem_filter.mp h).2.1,
  (mem_filter.mp h).2.2.1⟩
theorem rngV {v : ℕ} (h : v ∈ Vs Y) : 5*Y ≤ v ∧ (v:ℝ) ≤ 5.2*Y := ⟨(mem_filter.mp h).2.1,
  (mem_filter.mp h).2.2.1⟩

/-- `sum_{L,v} w(L,v) T(L,v) = sum_v λ(2v-1) sum_L λ(L-1) λ(2L-2v-1) T(L,v)`. -/
theorem w_inner (T : ℕ → ℕ → ℝ) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L v * T L v =
      ∑ v ∈ Vs Y, lam (2*v-1) * ∑ L ∈ Ls Y, lam (L-1) * lam (2*L-2*v-1) * T L v := by
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]; exact sum_congr rfl fun L _ => by unfold w2; ring

/-- A shift outside the range of `L` removes the filter. -/
theorem filter_all {z : ℤ} (h : ∀ L ∈ Ls Y, (L:ℤ) ≠ z) :
    (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ z) = Ls Y := filter_true_of_mem h

/-- `sum_{L,v} w(L,v) G(L - z(v))^48 << Y^2` for shifts outside the range of `L`. -/
theorem shifted_le (hb : Blk Y A1 A0 B1 B0) (zf : ℕ → ℤ)
    (hz : ∀ v ∈ Vs Y, |((zf v : ℤ) : ℝ)| ≤ 41 * Y) (hout : ∀ v ∈ Vs Y, ∀ L ∈ Ls Y, (L:ℤ) ≠ zf v) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L v * Gz ((L:ℤ) - zf v) ^ 48 ≤ (B0 * Y) * (A1 * Y) := by
  rw [w_inner (fun L v => Gz ((L:ℤ) - zf v) ^ 48)]
  have := I48_le hb.hY hb.hA1 hb.bV0 hb.bL zf hz
  calc _ = ∑ v ∈ Vs Y, lam (2*v-1) * ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ zf v),
        lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - zf v) ^ 48 :=
        sum_congr rfl fun v hv => by rw [filter_all (hout v hv)]
    _ ≤ _ := this

end Sums

section Cases
variable {Y A1 A0 B1 B0 : ℝ}

theorem ite_le (P : Prop) [Decidable P] {x : ℝ} (hx : 0 ≤ x) : (if P then x else 0) ≤ x := by
  split <;> [exact le_rfl; exact hx]

theorem ww_nonneg (L v L' v' : ℕ) : 0 ≤ w2 L v * w2 L' v' := mul_nonneg (w2_nonneg _ _) (w2_nonneg _ _)

/-- A factor shifted in `L`, the shift depending on `v` and the fixed `(L', v')`. -/
theorem caseR (hb : Blk Y A1 A0 B1 B0) (zf : ℕ → ℕ → ℕ → ℤ)
    (hz : ∀ L' ∈ Ls Y, ∀ v' ∈ Vs Y, ∀ v ∈ Vs Y, |((zf L' v' v : ℤ) : ℝ)| ≤ 41 * Y)
    (hout : ∀ L' ∈ Ls Y, ∀ v' ∈ Vs Y, ∀ v ∈ Vs Y, ∀ L ∈ Ls Y, (L:ℤ) ≠ zf L' v' v) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L:ℤ) - zf L' v' v) ^ 48 else 0) ≤
      ((B0 * Y) * (A0 * Y)) * ((B0 * Y) * (A1 * Y)) := by
  have W := W_le hb.hY hb.hA0 hb.bV0 hb.bL0
  have Y0 : 0 ≤ Y := by linarith [hb.hY]
  have H0 : 0 ≤ (B0 * Y) * (A1 * Y) := mul_nonneg (mul_nonneg hb.hB0 Y0) (mul_nonneg hb.hA1 Y0)
  refine (sum4_le_right _ _ _ ((B0 * Y) * (A1 * Y)) fun L' hL' v' hv' => ?_).trans
    (mul_le_mul_of_nonneg_right W H0)
  calc _ ≤ ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L' v' * (w2 L v * Gz ((L:ℤ) - zf L' v' v) ^ 48) :=
        sum_le_sum fun L _ => sum_le_sum fun v _ => by
          refine (ite_le _ (mul_nonneg (ww_nonneg _ _ _ _) (pow_nonneg (Gz_nonneg _) _))).trans
            (le_of_eq (by ring))
    _ = w2 L' v' * ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L v * Gz ((L:ℤ) - zf L' v' v) ^ 48 := by
        rw [mul_sum]; exact sum_congr rfl fun L _ => by rw [mul_sum]
    _ ≤ w2 L' v' * ((B0 * Y) * (A1 * Y)) :=
        mul_le_mul_of_nonneg_left (shifted_le hb (zf L' v') (hz L' hL' v' hv')
          (hout L' hL' v' hv')) (w2_nonneg _ _)

/-- A factor shifted in `L'`, the shift depending on `v'` and the fixed `(L, v)`. -/
theorem caseL (hb : Blk Y A1 A0 B1 B0) (zf : ℕ → ℕ → ℕ → ℤ)
    (hz : ∀ L ∈ Ls Y, ∀ v ∈ Vs Y, ∀ v' ∈ Vs Y, |((zf L v v' : ℤ) : ℝ)| ≤ 41 * Y)
    (hout : ∀ L ∈ Ls Y, ∀ v ∈ Vs Y, ∀ v' ∈ Vs Y, ∀ L' ∈ Ls Y, (L':ℤ) ≠ zf L v v') :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L':ℤ) - zf L v v') ^ 48 else 0) ≤
      ((B0 * Y) * (A0 * Y)) * ((B0 * Y) * (A1 * Y)) := by
  have W := W_le hb.hY hb.hA0 hb.bV0 hb.bL0
  have Y0 : 0 ≤ Y := by linarith [hb.hY]
  have H0 : 0 ≤ (B0 * Y) * (A1 * Y) := mul_nonneg (mul_nonneg hb.hB0 Y0) (mul_nonneg hb.hA1 Y0)
  refine (sum4_le_left _ _ _ ((B0 * Y) * (A1 * Y)) fun L hL v hv => ?_).trans
    (mul_le_mul_of_nonneg_right W H0)
  calc _ ≤ ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y, w2 L v * (w2 L' v' * Gz ((L':ℤ) - zf L v v') ^ 48) :=
        sum_le_sum fun L' _ => sum_le_sum fun v' _ => by
          refine (ite_le _ (mul_nonneg (ww_nonneg _ _ _ _) (pow_nonneg (Gz_nonneg _) _))).trans
            (le_of_eq (by ring))
    _ = w2 L v * ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y, w2 L' v' * Gz ((L':ℤ) - zf L v v') ^ 48 := by
        rw [mul_sum]; exact sum_congr rfl fun L' _ => by rw [mul_sum]
    _ ≤ w2 L v * ((B0 * Y) * (A1 * Y)) :=
        mul_le_mul_of_nonneg_left (shifted_le hb (zf L v) (hz L hL v hv)
          (hout L hL v hv)) (w2_nonneg _ _)

end Cases

section Special
variable {Y A1 A0 B1 B0 : ℝ}

/-- The factor `v - v'`. -/
theorem case3 (hb : Blk Y A1 A0 B1 B0) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((v:ℤ) - v') ^ 48 else 0) ≤
      ((B0 * Y) * (A0 * Y)) * ((A0 * Y) * (B1 * Y)) := by
  have W := W_le hb.hY hb.hA0 hb.bV0 hb.bL0
  have Y0 : 0 ≤ Y := by linarith [hb.hY]
  have H0 : 0 ≤ (A0 * Y) * (B1 * Y) := mul_nonneg (mul_nonneg hb.hA0 Y0) (mul_nonneg hb.hB1 Y0)
  refine (sum4_le_right _ _ _ ((A0 * Y) * (B1 * Y)) fun L' hL' v' hv' => ?_).trans
    (mul_le_mul_of_nonneg_right W H0)
  have hz : |((v':ℤ):ℝ)| ≤ 41 * Y := by
    have := rngV hv'; rw [abs_of_nonneg (by positivity)]; push_cast; linarith
  calc _ ≤ ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L' v' * (if (v:ℤ) ≠ v' then
          w2 L v * Gz ((v:ℤ) - v') ^ 48 else 0) :=
        sum_le_sum fun L _ => sum_le_sum fun v _ => by
          by_cases hd : disc L v L' v'
          · rw [if_neg (not_not.mpr hd)]
            exact mul_nonneg (w2_nonneg _ _) (ite_nonneg (mul_nonneg (w2_nonneg _ _)
              (pow_nonneg (Gz_nonneg _) _)) le_rfl)
          · have hne : (v:ℤ) ≠ v' := fun h => hd (Or.inl (by exact_mod_cast h))
            rw [if_pos hd, if_pos hne]; ring_nf; exact le_rfl
    _ = w2 L' v' * ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ v'),
          lam (2*v-1) * Gz ((v:ℤ) - v') ^ 48 * ∑ L ∈ Ls Y, lam (L-1) * lam (2*L-2*v-1) := by
        have per : ∀ v : ℕ, ∑ L ∈ Ls Y, w2 L' v' * (if (v:ℤ) ≠ v' then
            w2 L v * Gz ((v:ℤ) - v') ^ 48 else 0) = w2 L' v' * (if (v:ℤ) ≠ v' then
            lam (2*v-1) * Gz ((v:ℤ) - v') ^ 48 * ∑ L ∈ Ls Y, lam (L-1) * lam (2*L-2*v-1) else 0) := by
          intro v
          split
          · rw [← mul_sum]; congr 1; rw [mul_sum]
            exact sum_congr rfl fun L _ => by unfold w2; ring
          · simp
        rw [sum_comm]; simp_rw [per]; rw [← mul_sum, sum_filter]
    _ ≤ w2 L' v' * ∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ v'),
          lam (2*v-1) * Gz ((v:ℤ) - v') ^ 48 * (A0 * Y) := by
        apply mul_le_mul_of_nonneg_left _ (w2_nonneg _ _)
        refine sum_le_sum fun v hv => ?_
        have := inner0_le hb.bL0 hb.hY v (mem_filter.mp hv).1
        have G0 : 0 ≤ Gz ((v:ℤ) - v') ^ 48 := pow_nonneg (Gz_nonneg _) _
        nlinarith [mul_le_mul_of_nonneg_left this G0]
    _ = w2 L' v' * ((∑ v ∈ (Vs Y).filter (fun v : ℕ => (v:ℤ) ≠ v'),
          lam (2*v-1) * Gz ((v:ℤ) - v') ^ 48) * (A0 * Y)) := by rw [sum_mul]
    _ ≤ w2 L' v' * ((B1 * Y) * (A0 * Y)) := by
        apply mul_le_mul_of_nonneg_left _ (w2_nonneg _ _)
        exact mul_le_mul_of_nonneg_right (hb.bV v' hz) (mul_nonneg hb.hA0 Y0)
    _ = w2 L' v' * ((A0 * Y) * (B1 * Y)) := by ring

/-- The factor `u - u'`, i.e. `L - (L' + v - v')`, nonzero off the discarded pairs. -/
theorem case8 (hb : Blk Y A1 A0 B1 B0) :
    ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, ∑ L' ∈ Ls Y, ∑ v' ∈ Vs Y,
      (if ¬ disc L v L' v' then w2 L v * w2 L' v' *
        Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48 else 0) ≤
      ((B0 * Y) * (A0 * Y)) * ((B0 * Y) * (A1 * Y)) := by
  have W := W_le hb.hY hb.hA0 hb.bV0 hb.bL0
  have Y0 : 0 ≤ Y := by linarith [hb.hY]
  have H0 : 0 ≤ (B0 * Y) * (A1 * Y) := mul_nonneg (mul_nonneg hb.hB0 Y0) (mul_nonneg hb.hA1 Y0)
  refine (sum4_le_right _ _ _ ((B0 * Y) * (A1 * Y)) fun L' hL' v' hv' => ?_).trans
    (mul_le_mul_of_nonneg_right W H0)
  have hz : ∀ v ∈ Vs Y, |(((L':ℤ) + v - v' : ℤ) : ℝ)| ≤ 41 * Y := by
    intro v hv
    have a := rngL hL'; have b := rngV hv; have c := rngV hv'
    rw [abs_le]; push_cast; constructor <;> linarith
  calc _ ≤ ∑ L ∈ Ls Y, ∑ v ∈ Vs Y, w2 L' v' * (if (L:ℤ) ≠ (L':ℤ) + v - v' then
          w2 L v * Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48 else 0) :=
        sum_le_sum fun L _ => sum_le_sum fun v _ => by
          by_cases hd : disc L v L' v'
          · rw [if_neg (not_not.mpr hd)]
            exact mul_nonneg (w2_nonneg _ _) (ite_nonneg (mul_nonneg (w2_nonneg _ _)
              (pow_nonneg (Gz_nonneg _) _)) le_rfl)
          · have hne : (L:ℤ) ≠ (L':ℤ) + v - v' := fun h => hd (Or.inr (by omega))
            rw [if_pos hd, if_pos hne]; ring_nf; exact le_rfl
    _ = w2 L' v' * ∑ v ∈ Vs Y, lam (2*v-1) *
          ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ (L':ℤ) + v - v'),
            lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48 := by
        have per : ∀ v : ℕ, ∑ L ∈ Ls Y, w2 L' v' * (if (L:ℤ) ≠ (L':ℤ) + v - v' then
            w2 L v * Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48 else 0) = w2 L' v' * (lam (2*v-1) *
            ∑ L ∈ (Ls Y).filter (fun L : ℕ => (L:ℤ) ≠ (L':ℤ) + v - v'),
              lam (L-1) * lam (2*L-2*v-1) * Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48) := by
          intro v
          rw [← mul_sum]; congr 1
          rw [mul_sum, sum_filter]
          refine sum_congr rfl fun L _ => ?_
          split
          · unfold w2; ring
          · simp
        rw [sum_comm]; simp_rw [per]; rw [← mul_sum]
    _ ≤ w2 L' v' * ((B0 * Y) * (A1 * Y)) :=
        mul_le_mul_of_nonneg_left (I48_le hb.hY hb.hA1 hb.bV0 hb.bL
          (fun v => (L':ℤ) + v - v') hz) (w2_nonneg _ _)

end Special

theorem Gz_eq_neg {a b : ℤ} (h : a = -b) : Gz a = Gz b := by rw [h, Gz_neg]

/-- The pointwise split into the eight case forms. -/
theorem split8 (L v L' v' : ℕ) :
    (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gf (Dz L v L' v').natAbs ^ 6 else 0) ≤
      (1/8) * ((if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L:ℤ) - 0) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L':ℤ) - 0) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((v:ℤ) - v') ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L:ℤ) - (2*(v:ℤ) - 1)) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' *
          Gz ((L':ℤ) - ((v:ℤ) + v' - 1)) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' *
          Gz ((L:ℤ) - ((v:ℤ) + v' - 1)) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' * Gz ((L':ℤ) - (2*(v':ℤ) - 1)) ^ 48 else 0) +
        (if ¬ disc L v L' v' then w2 L v * w2 L' v' *
          Gz ((L:ℤ) - ((L':ℤ) + v - v')) ^ 48 else 0)) := by
  by_cases hd : disc L v L' v'
  · simp [hd]
  · simp only [if_pos hd]
    have g := G6_le L v L' v'
    have e4 : Gz ((v:ℤ) - (L - v + 1)) = Gz ((L:ℤ) - (2*(v:ℤ) - 1)) := Gz_eq_neg (by ring)
    have e5 : Gz ((v:ℤ) - (L' - v' + 1)) = Gz ((L':ℤ) - ((v:ℤ) + v' - 1)) := Gz_eq_neg (by ring)
    have e6 : Gz ((v':ℤ) - (L - v + 1)) = Gz ((L:ℤ) - ((v:ℤ) + v' - 1)) := Gz_eq_neg (by ring)
    have e7 : Gz ((v':ℤ) - (L' - v' + 1)) = Gz ((L':ℤ) - (2*(v':ℤ) - 1)) := Gz_eq_neg (by ring)
    have e8 : Gz (((L:ℤ) - v + 1) - (L' - v' + 1)) = Gz ((L:ℤ) - ((L':ℤ) + v - v')) := by
      congr 1; ring
    rw [e4, e5, e6, e7, e8] at g
    simp only [sub_zero]
    have w := ww_nonneg L v L' v'
    have := mul_le_mul_of_nonneg_left g w
    linarith

theorem holderI2 (h52 : YoungLemma52) : HolderI2 := by
  obtain ⟨A1, hA1, e1⟩ := blockL h52 48
  obtain ⟨A0, hA0, e0⟩ := blockL h52 0
  obtain ⟨B1, hB1, f1⟩ := blockV h52 48
  obtain ⟨B0, hB0, f0⟩ := blockV h52 0
  set K1 := (B0 * A0) * (B0 * A1)
  set K3 := (B0 * A0) * (A0 * B1)
  refine ⟨(7 * K1 + K3) / 8 + 1, by positivity, ?_⟩
  have Y1 : ∀ᶠ X : ℝ in atTop, 1 ≤ Yof X := tendsto_Yof.eventually (eventually_ge_atTop 1)
  filter_upwards [e1, e0, f1, f0, Y1] with X e1 e0 f1 f0 Y1
  set Y := Yof X
  have hb : Blk Y A1 A0 B1 B0 := ⟨Y1, hA1.le, hA0.le, hB1.le, hB0.le, e1, e0, f1, f0⟩
  -- the ranges
  have Lpos : ∀ L ∈ Ls Y, (L:ℤ) ≠ 0 := fun L hL h => by
    have := (rngL hL).1; have : (L:ℝ) = 0 := by exact_mod_cast h
    linarith
  have Lsmall : ∀ L ∈ Ls Y, ∀ v ∈ Vs Y, ∀ v' ∈ Vs Y,
      (L:ℤ) ≠ 2*(v:ℤ) - 1 ∧ (L:ℤ) ≠ (v:ℤ) + v' - 1 := by
    intro L hL v hv v' hv'
    have a := rngL hL; have b := rngV hv; have c := rngV hv'
    constructor <;> intro h
    · have : (L:ℝ) = 2*v - 1 := by exact_mod_cast h
      linarith
    · have : (L:ℝ) = v + v' - 1 := by exact_mod_cast h
      linarith
  have zb : ∀ v ∈ Vs Y, ∀ v' ∈ Vs Y, |((2*(v:ℤ) - 1 : ℤ) : ℝ)| ≤ 41 * Y ∧
      |(((v:ℤ) + v' - 1 : ℤ) : ℝ)| ≤ 41 * Y := by
    intro v hv v' hv'
    have b := rngV hv; have c := rngV hv'
    constructor <;> (rw [abs_le]; push_cast; constructor <;> linarith)
  have z0 : |((0:ℤ):ℝ)| ≤ 41 * Y := by simp; linarith
  have S1 := caseR hb (fun _ _ _ => 0) (fun _ _ _ _ _ _ => z0)
    (fun _ _ _ _ _ _ L hL => Lpos L hL)
  have S2 := caseL hb (fun _ _ _ => 0) (fun _ _ _ _ _ _ => z0)
    (fun _ _ _ _ _ _ L hL => Lpos L hL)
  have S3 := case3 hb
  have S4 := caseR hb (fun _ _ v => 2*(v:ℤ) - 1) (fun _ _ _ _ v hv => (zb v hv v hv).1)
    (fun _ _ _ _ v hv L hL => (Lsmall L hL v hv v hv).1)
  have S5 := caseL hb (fun _ v v' => (v:ℤ) + v' - 1) (fun _ _ v hv v' hv' => (zb v hv v' hv').2)
    (fun _ _ v hv v' hv' L' hL' => (Lsmall L' hL' v hv v' hv').2)
  have S6 := caseR hb (fun _ v' v => (v:ℤ) + v' - 1) (fun _ _ v' hv' v hv => (zb v hv v' hv').2)
    (fun _ _ v' hv' v hv L hL => (Lsmall L hL v hv v' hv').2)
  have S7 := caseL hb (fun _ _ v' => 2*(v':ℤ) - 1) (fun _ _ _ _ v' hv' => (zb v' hv' v' hv').1)
    (fun _ _ _ _ v' hv' L' hL' => (Lsmall L' hL' v' hv' v' hv').1)
  have S8 := case8 hb

  have total := sum_le_sum fun L (_ : L ∈ Ls Y) => sum_le_sum fun v (_ : v ∈ Vs Y) =>
    sum_le_sum fun L' (_ : L' ∈ Ls Y) => sum_le_sum fun v' (_ : v' ∈ Vs Y) => split8 L v L' v'
  simp only [← mul_sum, sum_add_distrib] at total
  have Y0 : 0 ≤ Y := by linarith
  have eY : ∀ a b c d : ℝ, (a * Y * (b * Y)) * (c * Y * (d * Y)) = a * b * (c * d) * Y^4 :=
    fun a b c d => by ring
  rw [eY] at S1 S2 S3 S4 S5 S6 S7 S8
  have Y4 : 0 ≤ Y^4 := by positivity
  nlinarith

end Young.Review
