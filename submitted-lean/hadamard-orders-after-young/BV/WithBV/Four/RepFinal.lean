/- Source: claude-review-four, Young/Review/RepFinal.lean. -/
import WithBV.Four.RepAssembly

/-!
# (replace) from Young's Lemma 5.1, `HolderGcd` and `FourthMoment`
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

theorem wA_nonneg (L L' : ℕ) (h : ℤ) : 0 ≤ wA L L' h := by
  unfold wA; split_ifs
  · exact mul_nonneg (by positivity) (Gf_nonneg _)
  · exact le_refl 0

/-- The pointwise bound: diagonal term plus Young's inequality off it. -/
theorem pointwise {Q Y z t C : ℝ} (C0 : 0 < C) (t0 : 0 < t) (hY : 1 ≤ Y) (hQY : 80 * Y < Q)
    (hb : ∀ L ∈ Ls8 Y, ∀ L' ∈ Ls8 Y, ∀ k : ℤ, k ≠ 0 →
      N2 Q L L' k ≤ 2 * C * (Q * Nat.gcd L L' / Y) * Gf ((L:ℤ) * L' * k).natAbs)
    {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y) (h : ℤ) :
    N2 Q L L' (L - L' + 2 * h) * Cc z Y L L' h ≤
      (if L' = L then (if h = 0 then N2 Q L L 0 * |Cc z Y L L 0| else 0) else 0) +
      2 * C * (Q / Y) * (3/4 * t * wA L L' h ^ (4/3:ℝ) + 1/4 * Cc z Y L L' h ^ 4 / t ^ 3) := by
  set k : ℤ := (L:ℤ) - L' + 2 * h with hk
  set c := Cc z Y L L' h
  have Nn := N2_nonneg Q L L' k
  have base : N2 Q L L' k * c ≤ N2 Q L L' k * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) Nn
  have Y0 : 0 < Y := by
    have := (rng8 hL).1
    have : (0:ℝ) < L := by
      have : 0 < L := by have := (mem_filter.mp hL).2; omega
      exact_mod_cast this
    nlinarith [(rng8 hL).2]
  have Q0 : 0 < Q := by linarith
  have yo := young43 (wA_nonneg L L' h) (abs_nonneg c) t0
  rw [show |c| ^ 4 = c ^ 4 by rw [pow_abs, abs_of_nonneg (by positivity)]] at yo
  have Opos : 0 ≤ 2 * C * (Q / Y) * (3/4 * t * wA L L' h ^ (4/3:ℝ) + 1/4 * c ^ 4 / t ^ 3) := by
    have := wA_nonneg L L' h
    have : 0 ≤ wA L L' h ^ (4/3:ℝ) := rpow_nonneg this _
    positivity
  have Dpos : 0 ≤ (if L' = L then (if h = 0 then N2 Q L L 0 * |Cc z Y L L 0| else 0) else 0) := by
    split_ifs
    · exact mul_nonneg (N2_nonneg _ _ _ _) (abs_nonneg _)
    · exact le_refl 0
    · exact le_refl 0
  by_cases hk0 : k = 0
  · by_cases hLL : L' = L
    · subst hLL
      have h0 : h = 0 := by omega
      subst h0
      rw [if_pos rfl, if_pos rfl]
      have : k = 0 := hk0
      have e : N2 Q L' L' k * |c| = N2 Q L' L' 0 * |Cc z Y L' L' 0| := by rw [this]
      linarith
    · have := N2_zero_off hQY hL hL' hLL
      rw [hk0, this, zero_mul]
      linarith
  · have Nw : N2 Q L L' k ≤ 2 * C * (Q / Y) * wA L L' h := by
      unfold wA
      by_cases hd : ((Nat.gcd L L' : ℕ) : ℤ) ∣ 2 * h
      · rw [if_pos ⟨hk0, hd⟩]
        have := hb L hL L' hL' k hk0
        calc _ ≤ _ := this
          _ = _ := by ring
      · rw [if_neg (fun h' => hd h'.2), mul_zero]
        have emp : Pk Q L L' k = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro qq hqq
          apply hd
          have d1 := Pk_dvd hqq
          have d2 : ((Nat.gcd L L' : ℕ) : ℤ) ∣ (L:ℤ) - L' :=
            dvd_sub (by exact_mod_cast Nat.gcd_dvd_left L L') (by exact_mod_cast Nat.gcd_dvd_right L L')
          have : 2 * h = k - ((L:ℤ) - L') := by rw [hk]; ring
          rw [this]; exact dvd_sub d1 d2
        have := N2_le_card (by linarith : (1:ℝ) ≤ Q) L L' k
        rw [emp, card_empty] at this; simpa using this
    have : N2 Q L L' k * |c| ≤ 2 * C * (Q / Y) * (wA L L' h * |c|) := by
      calc N2 Q L L' k * |c| ≤ 2 * C * (Q / Y) * wA L L' h * |c| :=
            mul_le_mul_of_nonneg_right Nw (abs_nonneg _)
        _ = _ := by ring
    have : 2 * C * (Q / Y) * (wA L L' h * |c|) ≤
        2 * C * (Q / Y) * (3/4 * t * wA L L' h ^ (4/3:ℝ) + 1/4 * c ^ 4 / t ^ 3) :=
      mul_le_mul_of_nonneg_left yo (by positivity)
    linarith

/-- The diagonal collapses to `sum_L lambda(L-1)^2 N(L, L, 0) |C(L, L, 0)|`. -/
theorem diag_collapse {Y : ℝ} (hY : 0 ≤ Y) (V : ℕ → ℝ) :
    ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) *
      ∑ h ∈ Hs Y, (if L' = L then (if h = 0 then V L else 0) else 0) =
    ∑ L ∈ Ls8 Y, lam (L-1) * lam (L-1) * V L := by
  have h0 : (0:ℤ) ∈ Hs Y := by
    unfold Hs; rw [mem_Icc]
    have : (0:ℤ) ≤ ⌊Y⌋ := Int.floor_nonneg.mpr hY
    omega
  refine sum_congr rfl fun L hL => ?_
  have : ∀ L' ∈ Ls8 Y, lam (L-1) * lam (L'-1) *
      ∑ h ∈ Hs Y, (if L' = L then (if h = 0 then V L else 0) else 0) =
      if L = L' then lam (L-1) * lam (L'-1) * V L else 0 := by
    intro L' _
    by_cases e : L' = L
    · subst e; simp only [if_true]
      rw [sum_ite_eq' (Hs Y) 0 (fun _ => V L'), if_pos h0]
    · simp only [if_neg e, if_neg (Ne.symm e), sum_const_zero, mul_zero]
  rw [sum_congr rfl this, sum_ite_eq (Ls8 Y) L (fun L' => lam (L-1) * lam (L'-1) * V L), if_pos hL]

/-- The diagonal bound. -/
theorem diag_le {X Y Q : ℝ} (u1 : 1 ≤ log X) (hY : 1 ≤ Y) (hQ : Q * Y = X) (hYX : 16 * Y ≤ X)
    (hQX : Q ≤ X) (Q1 : 1 ≤ Q) (hbig : 504 * log X ^ 55 ≤ Y) :
    ∑ L ∈ Ls8 Y, lam (L-1) * lam (L-1) *
      (N2 Q L L 0 * |Cc (log X ^ 12) Y L L 0|) ≤ X * Y ^ 2 / log X ^ 3 := by
  set u := log X
  set z := u ^ 12
  have X1 : 1 ≤ X := by linarith
  have z1 : 1 ≤ z := one_le_pow₀ u1
  set B := u ^ 2 + z ^ 2
  have B0 : 0 ≤ B := by positivity
  have Bz : B ≤ 2 * u ^ 24 := by
    have : u ^ 2 ≤ u ^ 24 := pow_le_pow_right₀ u1 (by norm_num)
    have : z ^ 2 = u ^ 24 := by rw [← pow_mul]
    linarith
  have term : ∀ L ∈ Ls8 Y, lam (L-1) * lam (L-1) * (N2 Q L L 0 * |Cc z Y L L 0|) ≤
      u ^ 2 * ((u ^ 2 * (Q + 1)) * ((6 * Y + 1) * B ^ 2)) := by
    intro L hL
    have lL : lam (L-1) ≤ u := lam_le X1 (by
      have : ((L-1:ℕ):ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
      linarith [(rng8 hL).2])
    have l0 := lam_nonneg (L-1)
    have N : N2 Q L L 0 ≤ u ^ 2 * (Q + 1) := by
      have L0 : 0 < L := by have := (mem_filter.mp hL).2; omega
      have h1 := N2_le_card Q1 L L 0
      have h2 : ((Pk Q L L 0).card : ℝ) ≤ Q + 1 :=
        (by exact_mod_cast card_Pk_le L0 0 : ((Pk Q L L 0).card : ℝ) ≤ (Q8 Q).card).trans
          (card_Q8 (by linarith))
      have lQ : log Q ≤ u := log_le_log (by linarith) hQX
      have lQ0 : 0 ≤ log Q := log_nonneg Q1
      calc N2 Q L L 0 ≤ log Q ^ 2 * (Pk Q L L 0).card := h1
        _ ≤ u ^ 2 * (Q + 1) := mul_le_mul (pow_le_pow_left₀ lQ0 lQ 2) h2 (by positivity) (by positivity)
    have Cd : |Cc z Y L L 0| ≤ (6 * Y + 1) * B ^ 2 := by
      rw [Cc_diag, abs_of_nonneg (sum_nonneg fun v _ => sq_nonneg _)]
      calc ∑ v ∈ Vs4 Y, Dd z L v ^ 2 ≤ ∑ v ∈ Vs4 Y, B ^ 2 := sum_le_sum fun v hv => by
            have := Dd_abs_le hY hYX z1 hL hv
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        _ = (Vs4 Y).card * B ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (card_Vs4 (by linarith)) (by positivity)
    have ll : lam (L-1) * lam (L-1) ≤ u ^ 2 := by rw [sq]; exact mul_le_mul lL lL l0 (by linarith)
    exact mul_le_mul ll (mul_le_mul N Cd (abs_nonneg _) (by positivity))
      (mul_nonneg (N2_nonneg _ _ _ _) (abs_nonneg _)) (by positivity)
  calc _ ≤ ∑ L ∈ Ls8 Y, u ^ 2 * ((u ^ 2 * (Q + 1)) * ((6 * Y + 1) * B ^ 2)) := sum_le_sum term
    _ = (Ls8 Y).card * (u ^ 2 * ((u ^ 2 * (Q + 1)) * ((6 * Y + 1) * B ^ 2))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (8 * Y + 1) * (u ^ 2 * ((u ^ 2 * (Q + 1)) * ((6 * Y + 1) * (2 * u ^ 24) ^ 2))) := by
        gcongr
        · exact card_Ls8 (by linarith)
    _ ≤ (9 * Y) * (u ^ 2 * ((u ^ 2 * (2 * Q)) * ((7 * Y) * (2 * u ^ 24) ^ 2))) := by
        gcongr <;> linarith
    _ = 504 * u ^ 52 * (Q * Y) * Y := by ring
    _ ≤ X * Y ^ 2 / u ^ 3 := by
        rw [hQ, le_div_iff₀ (by positivity)]
        have : 504 * u ^ 52 * u ^ 3 = 504 * u ^ 55 := by ring
        have X0 : 0 ≤ X := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ X * Y)]

end Young.Review
