/- Source: claude-six-products and codex-young-two, Young/Two/Scale.lean. -/
import Young.Two.WindowSetup

/-! The first level in one-window.tex. The prime interval lies in a single dyadic block. -/

open Real Finset
namespace Young.Window

set_option exponentiation.threshold 2000

variable {x : ℝ}

theorem slots_bounds (hx : 1900 < x) (hu : x ≤ 2 ^ 21) :
    2 ≤ slots x ∧ slots x ≤ 2048 ∧ 64 * logb 2 x + 2 ≤ height x ∧
    height x < 1389 ∧ height x * slots x = x := by
  have hx0 : 0 < x := by linarith
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (show 1 < x by linarith)
  have h21 : logb 2 x ≤ 21 := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hx0 hu
    rw [Young.Filler.logb_two_pow] at this; norm_num at this; exact this
  set A := 64 * logb 2 x + 2
  have ha : 0 < A := by positivity
  have hs : 2 ≤ slots x := by
    apply Nat.le_floor
    rw [le_div_iff₀ ha]
    unfold A; push_cast; linarith [Young.Filler.logb_le_lin hx0]
  have hs' : (2 : ℝ) ≤ slots x := by exact_mod_cast hs
  have hq : (0 : ℝ) < slots x := by linarith
  have hlo : (slots x : ℝ) * A ≤ x := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hhi : x < ((slots x : ℝ) + 1) * A := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have eq : height x * slots x = x := div_mul_cancel₀ _ hq.ne'
  have hlower : A ≤ height x := by rw [height, le_div_iff₀ hq, mul_comm]; exact hlo
  have hqmax : (slots x : ℝ) ≤ 2048 := by
    by_cases h : x ≤ 2 ^ 16
    · have h1 : 1 < logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) hx0, rpow_one]; linarith
      unfold A at hlo; nlinarith
    · have h16 : (16 : ℝ) ≤ logb 2 x := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]
        norm_num at h ⊢; linarith
      unfold A at hlo; nlinarith
  refine ⟨hs, by exact_mod_cast hqmax,hlower,?_,eq⟩
  have key (c d : ℝ) (hc : c ≤ slots x) (hd : A ≤ d) (hnum : d < (1389 - d) * c)
      (hd' : d ≤ 1389) : height x < 1389 := by
    apply lt_of_mul_lt_mul_right _ hq.le
    rw [eq]
    nlinarith
  by_cases h : x ≤ 2 ^ 12
  · have h12 : logb 2 x ≤ 12 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]
      norm_num at h ⊢; exact h
    exact key 2 770 hs' (by unfold A; linarith) (by norm_num) (by norm_num)
  by_cases h' : x ≤ 2 ^ 16
  · have h16 : logb 2 x ≤ 16 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]
      norm_num at h' ⊢; exact h'
    have hd : A ≤ 1026 := by unfold A; linarith
    have hc : (2.9 : ℝ) ≤ slots x := by nlinarith
    exact key 2.9 1026 hc hd (by norm_num) (by norm_num)
  have hd : A ≤ 1346 := by unfold A; linarith
  have hc : (40 : ℝ) ≤ slots x := by nlinarith
  exact key 40 1346 hc hd (by norm_num) (by norm_num)

theorem index_bounds (hx : 1900 < x) (hu : x ≤ 2 ^ 21) :
    690 ≤ index x ∧ 64 * logb 2 x ≤ index x ∧ height x - 2 < index x ∧
      (2 : ℝ) ^ index x ≤ mid x ∧ mid x < 2 * 2 ^ index x := by
  obtain ⟨hq,-,hl,-,-⟩ := slots_bounds hx hu
  have hq' : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < slots x := by linarith
  have hm : 0 < scale x := by unfold scale; positivity
  have hc : scale x / (4 * slots x) ≤ scale x / 8 := by
    gcongr; linarith
  have hmid : scale x / 2 < mid x := by unfold mid; linarith
  have hp : 0 < mid x := by linarith
  have hx0 : 0 < x := by linarith
  have hl' : (689 : ℝ) < 64 * logb 2 x := by
    have h : (2 : ℝ) ^ 689 < x ^ 64 := by
      with_reducible_and_instances refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) hx.le 64)
      norm_num
    have h' : Real.logb 2 ((2 : ℝ) ^ 689) < Real.logb 2 (x ^ 64) := by
      with_reducible_and_instances exact Real.logb_lt_logb (by norm_num) (by positivity) h
    rw [Young.Filler.logb_two_pow, Real.logb_pow] at h'
    push_cast at h'; exact h'
  have hlog : height x - 1 < logb 2 (mid x) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hp, rpow_sub (by norm_num), rpow_one]
    exact hmid
  have hb : logb 2 (mid x) < (index x : ℝ) + 1 := Nat.lt_floor_add_one _
  have h689 : (689 : ℝ) < index x := by linarith
  refine ⟨by exact_mod_cast h689, by linarith, by linarith, ?_, ?_⟩
  · rw [← rpow_natCast, ← Real.le_logb_iff_rpow_le (by norm_num) hp]
    exact Nat.floor_le (by linarith)
  · rw [Real.logb_lt_iff_lt_rpow (by norm_num) hp, rpow_add (by norm_num), rpow_one,
      rpow_natCast, mul_comm] at hb
    exact hb

/-- Either half of the candidate interval can serve, provided it stays in (P,2P]. -/
theorem prime_range (hx : 1900 < x) (hu : x ≤ 2 ^ 21) :
    ∃ A B : ℝ, 2 ^ index x ≤ A ∧ B ≤ 2 * 2 ^ index x ∧
      scale x - scale x / (2 * slots x) ≤ A ∧ B ≤ scale x ∧
      B - A = scale x / (4 * slots x) := by
  obtain ⟨-,-,-,h1,h2⟩ := index_bounds hx hu
  have hq : (2 : ℝ) ≤ slots x := by exact_mod_cast (slots_bounds hx hu).1
  have hq0 : (0 : ℝ) < slots x := by linarith
  have hm : 0 < scale x := by unfold scale; positivity
  have he : scale x / (2 * slots x) = 2 * (scale x / (4 * slots x)) := by ring
  have ha : scale x / (4 * slots x) ≤ scale x / 8 := by gcongr; linarith
  unfold mid at h1 h2
  by_cases h : scale x ≤ 2 * 2 ^ index x
  · exact ⟨mid x,scale x,h1,h,by unfold mid; linarith [show 0 < scale x / (4 * slots x) by positivity],le_rfl,by unfold mid; ring⟩
  · refine ⟨scale x - scale x / (2 * slots x), mid x, ?_, h2.le, le_rfl, ?_, ?_⟩
    · linarith
    · unfold mid; exact sub_le_self _ (by positivity)
    · unfold mid; rw [he]; ring

theorem scale_pow (hx : 1900 < x) (hu : x ≤ 2 ^ 21) :
    scale x ^ slots x = (2 : ℝ) ^ x := by
  unfold scale
  rw [← rpow_natCast, ← rpow_mul (by norm_num), (slots_bounds hx hu).2.2.2.2]

theorem fit_filler (hx : 1900 < x) (hu : x ≤ 2 ^ 21) {b : ℝ}
    (hb : 1 < b) (hlo : scale x - scale x / (2 * slots x) ≤ b) (hhi : b ≤ scale x) :
    2 * logb 2 b ≤ x ∧ (2 : ℝ) ^ x / b ^ (⌊x / logb 2 b⌋₊ - 1) < 2 ^ 1391 := by
  obtain ⟨hq,-,-,hh,he⟩ := slots_bounds hx hu
  have hq' : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < slots x := by linarith
  have hb0 : 0 < b := by linarith
  have hl : 0 < logb 2 b := logb_pos (by norm_num) hb
  have hbl : logb 2 b ≤ height x := (Real.logb_le_iff_le_rpow (by norm_num) hb0).mpr hhi
  have hqx : (slots x : ℝ) * logb 2 b ≤ x := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hbl hq0.le).trans_eq he
  have hqk : slots x ≤ ⌊x / logb 2 b⌋₊ := Nat.le_floor ((le_div_iff₀ hl).mpr hqx)
  have hm : 0 < scale x := hb0.trans_le hhi
  have h1 : -1 ≤ -(1 / (2 * (slots x : ℝ))) := by
    rw [neg_le_neg_iff, div_le_iff₀ (by positivity)]; linarith
  have hbern : 1 / 2 ≤ (1 + -(1 / (2 * (slots x : ℝ)))) ^ slots x := by
    refine le_trans ?_ (one_add_mul_le_pow (a := -(1 / (2 * (slots x : ℝ)))) (by linarith) (slots x))
    field_simp; linarith
  have hpow : (2 : ℝ) ^ x * (1 / 2) ≤ b ^ slots x := by
    rw [← scale_pow hx hu]
    refine (mul_le_mul_of_nonneg_left hbern (pow_nonneg hm.le _)).trans ?_
    rw [← mul_pow, show scale x * (1 + -(1 / (2 * (slots x : ℝ)))) =
      scale x - scale x / (2 * slots x) by ring]
    exact pow_le_pow_left₀ (mul_nonneg hm.le (by linarith) |>.trans_eq
      (show scale x * (1 + -(1 / (2 * (slots x : ℝ)))) =
        scale x - scale x / (2 * slots x) by ring)) hlo _
  refine ⟨(mul_le_mul_of_nonneg_right hq' hl.le).trans hqx, ?_⟩
  have hhi' : scale x < (2 : ℝ) ^ 1390 := by
    unfold scale
    rw [← rpow_natCast]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
  calc
    _ ≤ 2 * b := by
      rw [div_le_iff₀ (by positivity), mul_assoc, ← pow_succ']
      have hh' := pow_le_pow_right₀ hb.le (show slots x ≤ ⌊x / logb 2 b⌋₊ - 1 + 1 by omega)
      linarith
    _ < 2 * 2 ^ 1390 := by
      with_reducible_and_instances exact mul_lt_mul_of_pos_left (hhi.trans_lt hhi') (by norm_num)
    _ = _ := (pow_succ' (2 : ℝ) 1390).symm

end Young.Window
