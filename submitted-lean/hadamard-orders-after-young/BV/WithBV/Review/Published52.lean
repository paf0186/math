/- Source: claude-review-base, Young/WS/Published52.lean. -/
import Young.WS.Lemma52
import Young.WS.Lemma52Num
import WithBV.Review.Lemma51

/-! claude-young-review's `Review.Published.YoungLemma52One` (Young, Lemma 5.2,
one form, uniform for `Y ≥ 2`), proved. -/

open Finset Filter Real
namespace Young.Sieve
open scoped Classical

theorem youngLemma52One : Review.Published.YoungLemma52One := by
  intro Cc c0 hC hc0 J
  obtain ⟨Cw, kw, hCw, ws⟩ := weighted_sum J
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (ev52 Cc c0 hC hc0)
  obtain ⟨Cg, hCg, hG⟩ := exists_G_pow_le_rpow J (ε := 1) (by norm_num)
  set Y1 := max Y0 2
  have Y12 : 2 ≤ Y1 := le_max_right _ _
  have lY1 : 0 < Real.log Y1 := Real.log_pos (by linarith)
  set B0 := (2 * Cc * Y1 + 1) * (Cg * (2 * Cc * Y1)) with hB0
  have B00 : 0 ≤ B0 := by positivity
  set A' := 1 + Cw * 12 * 40000 * (2 * Cc + 2) + 4 * Cw * (2 * Cc + 1) ^ 2 with hA'
  have Y01 : Y0 ≤ Y1 := le_max_left _ _
  have A'0 : 0 < A' := by positivity
  clear_value A' B0 Y1
  refine ⟨A' + B0 * Real.log Y1 + 1, by positivity, 3 + kw, ?_⟩
  intro Y hY2 a1 b1 ha1 m hm hmY r z hz
  have Y0' : 0 < Y := by linarith
  have hmY' : (m:ℝ) ≤ Y ^ (0.2:ℝ) := by rw [show (0.2:ℝ) = 1/5 by norm_num]; exact hmY
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have L0 : 0 < Real.log Y := Real.log_pos (by linarith)
  set R0 := ⌊Cc * Y⌋₊
  have fl : ⌊Cc * Y⌋ = ((R0 : ℕ) : ℤ) := (Int.natCast_floor_eq_floor (by positivity)).symm
  have cl : ⌈-(Cc * Y)⌉ = -((R0 : ℕ) : ℤ) := by rw [Int.ceil_neg, fl]
  rw [cl, fl]
  set S := (Icc (-(R0:ℤ)) R0).filter (fun x : ℤ => x ≡ r [ZMOD m] ∧ x ≠ z ∧
      (a1 * x + b1).natAbs.Prime ∧ c0 * Y ≤ a1 * x + b1)
  have inside : ∀ x ∈ S, -(R0:ℤ) ≤ x ∧ x ≤ R0 := fun x hx => mem_Icc.mp (mem_filter.mp hx).1
  have Gm1 : 1 ≤ G m := one_le_G m
  have W1 : 1 ≤ G a1.natAbs := one_le_G _
  have e0 : 1 ≤ G m ^ (3 + kw) := one_le_pow₀ Gm1
  simp only [G_review]
  -- the right side is at least (K) Y/(m log Y)
  have ym : 1 ≤ Y / m := by
    rw [le_div_iff₀ (by linarith), one_mul]
    calc (m:ℝ) ≤ Y ^ (0.2:ℝ) := hmY'
      _ ≤ Y ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = Y := Real.rpow_one Y
  by_cases big : Y0 ≤ Y
  · obtain ⟨h1, hL, hsq, n5, nc0, hlogn, E0, Elo, Ehi, room, hDq, hR⟩ := hY0 Y big
    set n := ⌊Y ^ (1/100:ℝ)⌋₊
    have roomm := room m hmY'
    have hz' : -(R0:ℤ) ≤ z ∧ z ≤ R0 := by
      rw [abs_le] at hz
      constructor
      · have : -z ≤ (R0:ℤ) := by rw [← fl]; exact Int.le_floor.mpr (by push_cast; linarith)
        omega
      · rw [← fl]; exact Int.le_floor.mpr hz.2
    have cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD m] := fun x hx y hy =>
      ((mem_filter.mp hx).2.1).trans ((mem_filter.mp hy).2.1).symm
    have good : ∀ x ∈ S, (a1 * x + b1).natAbs.Prime ∧ (n:ℤ) < a1 * x + b1 := by
      intro x hx
      obtain ⟨-, -, p, l⟩ := (mem_filter.mp hx).2
      refine ⟨p, ?_⟩
      have : (n:ℝ) < ((a1 * x + b1 : ℤ) : ℝ) := lt_of_lt_of_le nc0 (by exact_mod_cast l)
      exact_mod_cast this
    have B := core_one ws hCw.le n5 hm E0 ha1 roomm S inside hz' cong good
    have W : G a1.toNat = G a1.natAbs := by congr 1; omega
    rw [W] at B
    have Ln0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have hQ : 12 * G a1.natAbs * G m ^ 3 / Real.log n ≤
        12 * G a1.natAbs * G m ^ 3 / Real.log n ^ 1 := by rw [pow_one]
    have F := finish52 (j := 1) (kw := kw) h1 hL hsq hm1 hmY' hC (by positivity) hR
      Elo Ehi (by exact_mod_cast E0) (by positivity) hDq hlogn le_rfl (by norm_num) hCw.le
      (by norm_num) W1 Gm1 (by positivity) hQ
    have sumEq : ∑ x ∈ S, G (x - z).natAbs ^ J = ∑ x ∈ S, G (x - z).natAbs ^ J := rfl
    calc ∑ x ∈ S, G (x - z).natAbs ^ J ≤ _ := B
      _ ≤ A' * (Y / (m * Real.log Y ^ 1)) * G a1.natAbs * G m ^ (3 + kw) := by rw [hA']; exact F
      _ ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) * G a1.natAbs * G m ^ (3 + kw) := by
          rw [pow_one]
          have X0 : 0 ≤ Y / (m * Real.log Y) * G a1.natAbs * G m ^ (3 + kw) := by
            have := G_nonneg a1.natAbs; have := G_nonneg m; positivity
          have hB : 0 ≤ B0 * Real.log Y1 := mul_nonneg B00 lY1.le
          calc A' * (Y / (m * Real.log Y)) * G a1.natAbs * G m ^ (3 + kw)
              = A' * (Y / (m * Real.log Y) * G a1.natAbs * G m ^ (3 + kw)) := by ring
            _ ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y) * G a1.natAbs * G m ^ (3 + kw)) :=
                mul_le_mul_of_nonneg_right (by linarith) X0
            _ = _ := by ring
  · push Not at big
    have Y1Y : Y ≤ Y1 := le_trans big.le Y01
    -- crude count
    have cardS : (S.card : ℝ) ≤ 2 * Cc * Y1 + 1 := by
      have c1 : S.card ≤ (Icc (-(R0:ℤ)) R0).card := card_filter_le _ _
      have c2n : (Icc (-(R0:ℤ)) R0).card = 2 * R0 + 1 := by
        rw [Int.card_Icc]; omega
      have c2 : ((Icc (-(R0:ℤ)) R0).card : ℝ) = 2 * R0 + 1 := by
        rw [c2n]; push_cast; ring
      have fR : (R0 : ℝ) ≤ Cc * Y := Nat.floor_le (by positivity)
      have : (S.card : ℝ) ≤ 2 * R0 + 1 := by rw [← c2]; exact_mod_cast c1
      nlinarith
    have term : ∀ x ∈ S, G (x - z).natAbs ^ J ≤ Cg * (2 * Cc * Y1) := by
      intro x hx
      obtain ⟨-, hne, -, -⟩ := (mem_filter.mp hx).2
      have kpos : 0 < (x - z).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hk := hG _ kpos
      rw [Real.rpow_one] at hk
      have xi := inside x hx
      have fR : (R0 : ℝ) ≤ Cc * Y := Nat.floor_le (by positivity)
      have kle : ((x - z).natAbs : ℝ) ≤ 2 * Cc * Y1 := by
        rw [abs_le] at hz
        have : ((x - z).natAbs : ℝ) = |((x:ℝ) - z)| := by
          rw [Nat.cast_natAbs]; push_cast; rfl
        rw [this, abs_le]
        have xr : (x:ℝ) ≤ R0 := by exact_mod_cast xi.2
        have xl : -(R0:ℝ) ≤ x := by exact_mod_cast xi.1
        constructor <;> nlinarith
      calc G (x - z).natAbs ^ J ≤ Cg * ((x - z).natAbs : ℝ) := hk
        _ ≤ Cg * (2 * Cc * Y1) := by gcongr
    have lhs : ∑ x ∈ S, G (x - z).natAbs ^ J ≤ B0 := by
      calc ∑ x ∈ S, G (x - z).natAbs ^ J ≤ ∑ x ∈ S, Cg * (2 * Cc * Y1) := sum_le_sum term
        _ = S.card * (Cg * (2 * Cc * Y1)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * Cc * Y1 + 1) * (Cg * (2 * Cc * Y1)) := by gcongr
        _ = B0 := hB0.symm
    have lY : Real.log Y ≤ Real.log Y1 := Real.log_le_log Y0' Y1Y
    have rhs : B0 ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) * G a1.natAbs *
        G m ^ (3 + kw) := by
      have q1 : 1 / Real.log Y1 ≤ Y / (m * Real.log Y) := by
        rw [div_le_div_iff₀ lY1 (by positivity)]
        have : (m:ℝ) * Real.log Y ≤ Y * Real.log Y1 := by
          have h1 : (m:ℝ) ≤ Y := by rw [le_div_iff₀ (by linarith), one_mul] at ym; exact ym
          nlinarith
        linarith
      have K0 : 0 < A' + B0 * Real.log Y1 + 1 := by positivity
      have step1 : B0 ≤ (A' + B0 * Real.log Y1 + 1) * (1 / Real.log Y1) := by
        rw [mul_one_div, le_div_iff₀ lY1]; linarith
      have step2 : (A' + B0 * Real.log Y1 + 1) * (1 / Real.log Y1) ≤
          (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) := mul_le_mul_of_nonneg_left q1 K0.le
      have yq : 0 ≤ Y / (m * Real.log Y) := div_nonneg Y0'.le (mul_nonneg (by linarith) L0.le)
      have p : 0 ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) := mul_nonneg K0.le yq
      calc B0 ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) := step1.trans step2
        _ ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) * G a1.natAbs :=
            le_mul_of_one_le_right p W1
        _ ≤ _ := by
            have p2 : 0 ≤ (A' + B0 * Real.log Y1 + 1) * (Y / (m * Real.log Y)) * G a1.natAbs := by
              have := G_nonneg a1.natAbs; positivity
            exact le_mul_of_one_le_right p2 e0
    exact lhs.trans rhs

end Young.Sieve
