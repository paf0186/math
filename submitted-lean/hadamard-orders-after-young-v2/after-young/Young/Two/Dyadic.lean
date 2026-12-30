/- Source: claude-six-products and codex-young-two, Young/Two/Dyadic.lean. -/
import Young.Two.Scale

/-! An elementary choice for the lower part of Level 1. -/

open Real Finset

namespace Young.Window
set_option exponentiation.threshold 2000

theorem dyadic_bounds {x : ℝ} (hx : 1900 < x) (hu : x ≤ 2 ^ 17) :
    690 ≤ dyadic x ∧ 64 * logb 2 x ≤ dyadic x ∧
      (dyadic x : ℝ) + 1 ≤ height x ∧ height x < dyadic x + (2 : ℝ) ∧
      height x + 2 * slots x < 1391 := by
  obtain ⟨hq,-,hl,hh,he⟩ := slots_bounds hx (by linarith)
  have hq2 : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have h689 : (689 : ℝ) < 64 * logb 2 x := by
    have h : (2 : ℝ) ^ 689 < x ^ 64 := by
      with_reducible_and_instances refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by norm_num) hx.le 64)
      norm_num
    have h' : Real.logb 2 ((2 : ℝ) ^ 689) < Real.logb 2 (x ^ 64) := by
      with_reducible_and_instances exact Real.logb_lt_logb (by norm_num) (by positivity) h
    rw [Young.Filler.logb_two_pow, Real.logb_pow] at h'
    push_cast at h'; exact h'
  have hfl : 691 ≤ ⌊height x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hd : (dyadic x : ℝ) + 1 = ⌊height x⌋₊ := by
    exact_mod_cast (show dyadic x + 1 = ⌊height x⌋₊ by unfold dyadic; omega)
  have hd' : height x < (dyadic x : ℝ) + 2 := by linarith [Nat.lt_floor_add_one (height x)]
  refine ⟨by unfold dyadic; omega, by linarith, hd.trans_le (Nat.floor_le (by linarith)),hd',?_⟩
  have hqmax : (slots x : ℝ) ≤ 128 := by
    by_cases h : x ≤ 2 ^ 16
    · nlinarith
    have h16 : (16 : ℝ) ≤ logb 2 x := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hx0]
      norm_num at h ⊢; linarith
    nlinarith
  set A := 64 * logb 2 x + 2
  have hfloor : x < ((slots x : ℝ) + 1) * A :=
    (div_lt_iff₀ (by unfold A; linarith : 0 < A)).mp (Nat.lt_floor_add_one _)
  have h17 : logb 2 x ≤ 17 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]; norm_num at hu ⊢; exact hu
  have h1090 : A ≤ 1090 := by unfold A; linarith
  by_cases hsmall : (slots x : ℝ) < 40
  · by_cases ht : (slots x : ℝ) < 7
    · have h14 : logb 2 x ≤ 14 := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hx0]; norm_num; nlinarith
      have h898 : A ≤ 898 := by unfold A; linarith
      have : height x < 1348 := by nlinarith
      linarith
    have : height x < 1250 := by nlinarith
    linarith
  have : height x < 1120 := by nlinarith
  linarith

theorem dyadic_fit {x : ℝ} (hx : 1900 < x) (hu : x ≤ 2 ^ 17) {b : ℝ}
    (hl : (2 : ℝ) ^ dyadic x < b) (hh : b ≤ 2 * 2 ^ dyadic x) :
    2 * logb 2 b ≤ x ∧ (2 : ℝ) ^ x / b ^ (⌊x / logb 2 b⌋₊ - 1) < 2 ^ 1391 := by
  obtain ⟨hr,-,h1,h2,h3⟩ := dyadic_bounds hx hu
  obtain ⟨hq,-,-,-,he⟩ := slots_bounds hx (by linarith)
  have hq2 : (2 : ℝ) ≤ slots x := by exact_mod_cast hq
  have hb : 1 < b := (one_le_pow₀ (by norm_num)).trans_lt hl
  have hp := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hb
  have hlog : logb 2 b ≤ height x := by
    rw [← pow_succ'] at hh
    have h := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith) hh
    rw [Filler.logb_two_pow] at h; push_cast at h; linarith
  have hlog' : height x - 2 ≤ logb 2 b := by
    have h := logb_lt_logb (b := 2) (by norm_num) (by positivity) hl
    rw [Filler.logb_two_pow] at h; linarith
  have hqx : (slots x : ℝ) * logb 2 b ≤ x := by
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hlog (by positivity)).trans_eq he
  have hqk : slots x ≤ ⌊x / logb 2 b⌋₊ := Nat.le_floor ((le_div_iff₀ hp).mpr hqx)
  have hk : (slots x : ℝ) ≤ ((⌊x / logb 2 b⌋₊ - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show slots x ≤ ⌊x / logb 2 b⌋₊ - 1 + 1 by omega)
  refine ⟨(mul_le_mul_of_nonneg_right hq2 hp.le).trans hqx, ?_⟩
  have hb0 : 0 < b := by linarith
  rw [div_lt_iff₀ (by positivity)]
  have hpow : b ^ (⌊x / logb 2 b⌋₊ - 1) =
      2 ^ (logb 2 b * ((⌊x / logb 2 b⌋₊ - 1 : ℕ) : ℝ)) := by
    rw [rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) hb0, rpow_natCast]
  rw [hpow, ← rpow_natCast _ 1391, ← rpow_add (by norm_num)]
  apply rpow_lt_rpow_of_exponent_lt (by norm_num)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hk hp.le,
    mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) (slots x))]

theorem prime_block {x : ℝ} {r : ℕ} (hr : 690 ≤ r) (hrx : (r : ℝ) ≤ x) :
    ∃ (P : Finset ℕ) (b : ℕ), 2 ^ r < b ∧ b ≤ 2 * 2 ^ r ∧
      (2 : ℝ) ^ r / (202 * x) ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ 2 ^ r < p ∧ p ≤ b ∧ (b : ℝ) * (1 - r / (100 * x)) ≤ p := by
  have hr' : (690 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hx : 0 < x := hr0.trans_le hrx
  set N := (2 : ℝ) ^ r
  have hn : 0 < N := by positivity
  set J := ⌈100 * x / r⌉₊
  have hj : 100 * x ≤ J * (r : ℝ) := (div_le_iff₀ hr0).mp (Nat.le_ceil _)
  have hj1 : (0 : ℝ) < J := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
  have hj2 : (J : ℝ) * r ≤ 101 * x := by
    have := (lt_div_iff₀ hr0).mp (show (J : ℝ) < (100 * x + r) / r by
      rw [add_div, div_self hr0.ne']; exact Nat.ceil_lt_add_one (by positivity))
    linarith
  set S := (Ioc (2 ^ r) (2 * 2 ^ r)).filter Nat.Prime
  have hc : (J : ℝ) * (N / (202 * x)) ≤ S.card := by
    have hpc : 0.66 * N ≤ (r + (1 : ℝ)) * S.card := Filler.primes_count r hr
    have hg : J * ((r : ℝ) + 1) ≤ 102 * x := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < r + (1 : ℝ) by positivity)
    linarith only [mul_le_mul_of_nonneg_right hg hn.le, mul_le_mul_of_nonneg_left hpc hx.le,
      mul_pos hx hn]
  have hm : ∀ p ∈ S, N < p ∧ (p : ℝ) ≤ 2 * N ∧ p.Prime := by
    intro p hp
    obtain ⟨h,ppr⟩ := mem_filter.mp hp
    rw [mem_Ioc] at h
    exact ⟨by unfold N; exact_mod_cast h.1,by unfold N; exact_mod_cast h.2,ppr⟩
  let f := fun p : ℕ => ⌊(2 * N - p) * J / N⌋₊
  have hmap : ∀ p ∈ S, f p ∈ range J := by
    intro p hp
    obtain ⟨h1,h2,-⟩ := hm p hp
    rw [mem_range, show f p = _ from rfl, Nat.floor_lt (by
      exact div_nonneg (mul_nonneg (by linarith) hj1.le) hn.le), div_lt_iff₀ hn]
    nlinarith
  obtain ⟨i,-,hi⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmap
    (nonempty_range_iff.mpr (by exact_mod_cast hj1.ne')) (b := N / (202 * x))
    (by simpa only [nsmul_eq_mul,card_range] using hc)
  set P := S.filter fun p => f p = i
  have hp0 : (0 : ℝ) < P.card := lt_of_lt_of_le (by positivity) hi
  have hpne : P.Nonempty := card_pos.mp (by exact_mod_cast hp0)
  set b := P.max' hpne
  have hmb := P.max'_mem hpne
  have hi' : ∀ p ∈ P, (i : ℝ) * N ≤ (2 * N - p) * J ∧
      (2 * N - p) * J < (i + 1 : ℝ) * N := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [← h2, ← le_div_iff₀ hn, ← div_lt_iff₀ hn]
    exact ⟨Nat.floor_le (by have := (hm p h1).2.1
                            exact div_nonneg (mul_nonneg (by linarith) hj1.le) hn.le),
      Nat.lt_floor_add_one _⟩
  have hb := mem_Ioc.mp (mem_filter.mp (mem_filter.mp hmb).1).1
  refine ⟨P,b,hb.1,hb.2,hi,fun p hp => ?_⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hp).1
  refine ⟨h2,(mem_Ioc.mp h1).1,P.le_max' _ hp,?_⟩
  have hd : ((b : ℝ) - p) * J ≤ N := by linarith [(hi' b hmb).1, (hi' p hp).2]
  have hb' := (hm b (mem_filter.mp hmb).1).1
  have hdiff : (b : ℝ) - p ≤ b * (r / (100 * x)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have hbp : (p : ℝ) ≤ b := by exact_mod_cast P.le_max' _ hp
    linarith only [mul_le_mul_of_nonneg_right hd hr0.le,
      mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hbp), mul_lt_mul_of_pos_right hb' hr0]
  linarith

end Young.Window
