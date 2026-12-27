/- Source: claude-young-review, Review/Almost/AuxSum.lean. -/
import WithBV.Review.Almost.AuxBlock
import WithBV.Review.Almost.Top
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# `AuxReciprocal` from Siegel-Walfisz (almost.tex Section 6)

Sum the block bound over `V = 4^i` for `4^i` between `exp(4 (log x)^(9/10))`
and `x^(1/10)`: the reciprocal sum is
`>= (1/(8 D log 4)) sum_i 1/(i+1) >= (0.1 log log x - 5)/(12 D)`,
which tends to infinity when `D <= (log log x)^(1/2)`.
-/

open Finset Real Filter

namespace Review.Almost

theorem sum_inv_Icc (i0 i1 : ℕ) (h : i0 ≤ i1 + 1) (h0 : 1 ≤ i0) :
    log (i1 + 2) - 1 - log i0 ≤ ∑ i ∈ Icc i0 i1, 1 / ((i : ℝ) + 1) := by
  have split : ∑ i ∈ range (i1 + 1), 1 / ((i : ℝ) + 1) =
      ∑ i ∈ range i0, 1 / ((i : ℝ) + 1) + ∑ i ∈ Icc i0 i1, 1 / ((i : ℝ) + 1) := by
    rw [← sum_union]
    · congr 1; ext i; simp only [mem_range, mem_union, mem_Icc]; omega
    · rw [disjoint_left]; intro i a b; simp only [mem_range, mem_Icc] at a b; omega
  have hcast : ∀ n : ℕ, ((harmonic n : ℚ) : ℝ) = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) := by
    intro n; unfold harmonic; push_cast; simp
  have up := harmonic_le_one_add_log i0
  have lo := log_add_one_le_harmonic (i1 + 1)
  rw [hcast] at up lo
  push_cast at lo
  rw [show (i1 : ℝ) + 1 + 1 = i1 + 2 by ring] at lo
  linarith

theorem blk_disjoint (D : ℕ) : (Set.univ : Set ℕ).PairwiseDisjoint fun i => blk (4 ^ i) D := by
  classical
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro p hp hq
  obtain ⟨a, -⟩ := mem_filter.mp hp
  obtain ⟨b, -⟩ := mem_filter.mp hq
  rw [mem_Ioc] at a b
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : 4 * 4 ^ i ≤ 4 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 4 * 4 ^ j ≤ 4 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) h
    omega

set_option maxHeartbeats 1000000 in
/-- almost.tex Section 6: the auxiliary reciprocal sum, from Siegel-Walfisz. -/
theorem auxReciprocal (sw : Review.Published.SiegelWalfiszAP) : AuxReciprocal := by
  classical
  intro A
  obtain ⟨V1, hV1⟩ := eventually_atTop.mp (blk_bound sw)
  have t9 : Tendsto (fun x : ℕ => log (x : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_logX
  filter_upwards [tendsto_logX.eventually_ge_atTop ((10 : ℝ) ^ (20 : ℝ)),
    ev_loglog_ge (max 100 ((240 * |A|) ^ 2)), t9.eventually_ge_atTop (log V1 + 1),
    eventually_ge_atTop 2] with x hl hL hV hx2
  intro D hD hDL
  set l := log (x : ℝ)
  set L := log l
  have l0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have L100 : 100 ≤ L := le_trans (le_max_left _ _) hL
  have LA : (240 * |A|) ^ 2 ≤ L := le_trans (le_max_right _ _) hL
  have l4 := log_two_gt_d9
  have log4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have g4 : (1.38 : ℝ) ≤ log 4 := by rw [log4]; linarith
  have g4' : log (4 : ℝ) ≤ 1.4 := by rw [log4]; have := log_two_lt_d9; linarith
  set P9 := l ^ (9 / 10 : ℝ)
  have P90 : 0 ≤ P9 := rpow_nonneg l0.le _
  -- l^(1/10) >= 100
  have split : P9 * l ^ (1 / 10 : ℝ) = l := by
    simp only [P9]; rw [← rpow_add l0]; norm_num
  have t100 : (100 : ℝ) ≤ l ^ (1 / 10 : ℝ) := by
    have := rpow_le_rpow (by positivity) hl (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← rpow_mul (by norm_num), show (20 : ℝ) * (1 / 10) = 2 by norm_num,
      show (10 : ℝ) ^ (2 : ℝ) = 100 by norm_num] at this
  have Pl : 100 * P9 ≤ l := by nlinarith
  have l1 : (1 : ℝ) ≤ l := by
    have : (1 : ℝ) ≤ 10 ^ (20 : ℝ) := one_le_rpow (by norm_num) (by norm_num)
    linarith
  have P1 : 1 ≤ P9 := one_le_rpow l1 (by norm_num)
  -- indices
  set i0r := 4 * P9 / log 4
  set i1r := l / (10 * log 4)
  set i0 := ⌈i0r⌉₊
  set i1 := ⌊i1r⌋₊ - 1
  have i0r0 : 0 < i0r := by positivity
  have i0ge : i0r ≤ i0 := Nat.le_ceil _
  have i0le : (i0 : ℝ) < i0r + 1 := Nat.ceil_lt_add_one i0r0.le
  have i0pos : 1 ≤ i0 := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [h] at i0ge; push_cast at i0ge; linarith)
  have fl := Nat.floor_le (show 0 ≤ i1r by positivity)
  have fl2 := Nat.lt_floor_add_one i1r
  have i1big : i0r + 3 ≤ i1r := by
    simp only [i0r, i1r]
    rw [div_add' _ _ _ (by linarith), div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have flpos : 1 ≤ ⌊i1r⌋₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [h] at fl2; push_cast at fl2; linarith)
  have i1cast : (i1 : ℝ) = ⌊i1r⌋₊ - 1 := by
    simp only [i1]; rw [Nat.cast_sub flpos]; push_cast; ring
  have i01 : i0 ≤ i1 + 1 := by
    have : (i0 : ℝ) ≤ i1 + 1 := by rw [i1cast]; linarith
    exact_mod_cast this
  -- D is small
  have Dsqrt : (D : ℝ) ≤ sqrt L := by
    rw [le_sqrt (by positivity) (by linarith)]; exact hDL
  have sqL : sqrt L ≤ P9 := by
    have Ll : L ≤ l := (log_le_sub_one_of_pos l0).trans (by linarith)
    calc sqrt L ≤ sqrt l := sqrt_le_sqrt Ll
      _ = l ^ (1 / 2 : ℝ) := sqrt_eq_rpow l
      _ ≤ P9 := rpow_le_rpow_of_exponent_le (by linarith [Pl]) (by norm_num)
  have Dp : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have scaleI : ∀ i : ℕ, i0 ≤ i → 4 * P9 ≤ i * log 4 := by
    intro i hi
    have e : log 4 * i0r = 4 * P9 := by simp only [i0r]; field_simp
    have : i0r ≤ i := le_trans i0ge (by exact_mod_cast hi)
    calc 4 * P9 = log 4 * i0r := e.symm
      _ ≤ log 4 * i := mul_le_mul_of_nonneg_left this (by linarith)
      _ = i * log 4 := by ring
  -- each block is admissible and lies in auxSet
  have blockOK : ∀ i ∈ Icc i0 i1, 1 / (8 * D * ((i + 1) * log 4)) ≤
      ∑ p ∈ blk (4 ^ i) D, 1 / (p : ℝ) := by
    intro i hi
    obtain ⟨hi0, -⟩ := mem_Icc.mp hi
    have hlog : log ((4 ^ i : ℕ) : ℝ) = i * log 4 := by push_cast; rw [log_pow]
    have big : i0r ≤ i := le_trans i0ge (by exact_mod_cast hi0)
    have V1le : V1 ≤ 4 ^ i := by
      have : log (V1 : ℝ) ≤ log ((4 ^ i : ℕ) : ℝ) := by
        rw [hlog]
        have := scaleI i hi0
        linarith
      by_cases hv : V1 = 0
      · rw [hv]; exact Nat.zero_le _
      have := (log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hv) (by positivity)).mp this
      exact_mod_cast this
    have Dle : (D : ℝ) ≤ log ((4 ^ i : ℕ) : ℝ) := by
      rw [hlog]
      have := scaleI i hi0
      linarith
    have := hV1 (4 ^ i) V1le D hD Dle
    have e : log (4 * ((4 ^ i : ℕ) : ℝ)) = (i + 1) * log 4 := by
      push_cast; rw [← pow_succ', log_pow]; push_cast; ring
    rw [e] at this
    exact this
  have sub : (Icc i0 i1).biUnion (fun i => blk (4 ^ i) D) ⊆ auxSet x D := by
    intro p hp
    obtain ⟨i, hi, hpb⟩ := mem_biUnion.mp hp
    obtain ⟨hi0, hi1⟩ := mem_Icc.mp hi
    obtain ⟨hpI, pp, pm⟩ := mem_filter.mp hpb
    obtain ⟨plo, phi⟩ := mem_Ioc.mp hpI
    have lo : exp (4 * P9) ≤ p := by
      have : exp (4 * P9) ≤ ((4 ^ i : ℕ) : ℝ) := by
        rw [show ((4 ^ i : ℕ) : ℝ) = exp (i * log 4) by
          push_cast; rw [← log_pow, exp_log (by positivity)]]
        apply exp_le_exp.mpr
        exact scaleI i hi0
      have : ((4 ^ i : ℕ) : ℝ) ≤ p := by exact_mod_cast plo.le
      linarith
    have p10 : p ^ 10 ≤ x := by
      have hp4 : (p : ℝ) ≤ 4 ^ (i + 1) := by
        have : p ≤ 4 * 4 ^ i := phi
        have : (p : ℝ) ≤ 4 * 4 ^ i := by exact_mod_cast this
        rw [pow_succ]; linarith
      have hi1' : ((i + 1 : ℕ) : ℝ) * (10 * log 4) ≤ l := by
        have : (i : ℝ) ≤ i1 := by exact_mod_cast hi1
        rw [i1cast] at this
        have : ((i + 1 : ℕ) : ℝ) ≤ i1r := by push_cast; linarith
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      have : (p : ℝ) ^ 10 ≤ x := by
        calc (p : ℝ) ^ 10 ≤ ((4 : ℝ) ^ (i + 1)) ^ 10 := pow_le_pow_left₀ (by positivity) hp4 10
          _ = exp (((i + 1 : ℕ) : ℝ) * (10 * log 4)) := by
              rw [← pow_mul, ← exp_log (show (0 : ℝ) < 4 ^ ((i + 1) * 10) by positivity),
                log_pow]; push_cast; ring_nf
          _ ≤ exp l := exp_le_exp.mpr hi1'
          _ = x := exp_log (by exact_mod_cast (show 0 < x by omega))
      exact_mod_cast this
    have px : p ≤ x := le_trans (Nat.le_self_pow (by norm_num) p) p10
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), pp, pm, lo, p10⟩
  -- assemble
  have rec1 : ∑ i ∈ Icc i0 i1, ∑ p ∈ blk (4 ^ i) D, 1 / (p : ℝ) ≤ Young.recip (auxSet x D) := by
    rw [← sum_biUnion ((blk_disjoint D).subset (Set.subset_univ _))]
    unfold Young.recip
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
  have rec2 : (∑ i ∈ Icc i0 i1, 1 / ((i : ℝ) + 1)) / (8 * D * log 4) ≤
      ∑ i ∈ Icc i0 i1, ∑ p ∈ blk (4 ^ i) D, 1 / (p : ℝ) := by
    rw [sum_div]
    refine sum_le_sum fun i hi => le_trans (le_of_eq ?_) (blockOK i hi)
    field_simp
  have harm := sum_inv_Icc i0 i1 i01 i0pos
  -- the harmonic lower bound in terms of L
  have hlog1 : log (l / (10 * log 4)) ≤ log ((i1 : ℝ) + 2) := by
    apply log_le_log (by positivity)
    rw [i1cast]; linarith
  have hlog0 : log (i0 : ℝ) ≤ log (5 * P9 / log 4) := by
    apply log_le_log (by exact_mod_cast i0pos)
    have P100 : 100 ≤ P9 := le_trans t100 (rpow_le_rpow_of_exponent_le l1 (by norm_num))
    have : i0r + 1 ≤ 5 * P9 / log 4 := by
      rw [show i0r + 1 = (4 * P9 + log 4) / log 4 by simp only [i0r]; field_simp]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have ratio : log (l / (10 * log 4)) - log (5 * P9 / log 4) = log (l ^ (1 / 10 : ℝ) / 50) := by
    rw [← log_div (by positivity) (by positivity)]
    congr 1
    have hP : P9 ≠ 0 := by linarith
    calc l / (10 * log 4) / (5 * P9 / log 4) = (P9 * l ^ (1 / 10 : ℝ)) / (50 * P9) := by
          rw [split]; field_simp; ring
      _ = l ^ (1 / 10 : ℝ) / 50 := by field_simp
  have lr : log (l ^ (1 / 10 : ℝ) / 50) = L / 10 - log 50 := by
    rw [log_div (by positivity) (by norm_num), log_rpow l0]; ring
  have l50 : log (50 : ℝ) ≤ 4 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have h := exp_one_gt_d9
    have e : exp 4 = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [e]; nlinarith [pow_le_pow_left₀ (by norm_num) h.le 4]
  have numer : L / 20 ≤ ∑ i ∈ Icc i0 i1, 1 / ((i : ℝ) + 1) := by linarith
  have final : A ≤ (L / 20) / (8 * D * log 4) := by
    rw [le_div_iff₀ (by positivity)]
    have sL : 0 ≤ sqrt L := sqrt_nonneg _
    have hsq : sqrt L * sqrt L = L := mul_self_sqrt (by linarith)
    have : 240 * |A| ≤ sqrt L := by
      rw [le_sqrt (by positivity) (by linarith)]; exact LA
    have : A * (8 * D * log 4) ≤ |A| * (8 * sqrt L * 1.4) := by
      have := le_abs_self A
      have h0 : 0 ≤ 8 * D * log 4 := by positivity
      calc A * (8 * D * log 4) ≤ |A| * (8 * D * log 4) := mul_le_mul_of_nonneg_right this h0
        _ ≤ |A| * (8 * sqrt L * 1.4) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
            have := mul_le_mul Dsqrt g4' (by linarith) sL
            nlinarith
    nlinarith
  calc A ≤ (L / 20) / (8 * D * log 4) := final
    _ ≤ (∑ i ∈ Icc i0 i1, 1 / ((i : ℝ) + 1)) / (8 * D * log 4) :=
        div_le_div_of_nonneg_right numer (by positivity)
    _ ≤ _ := rec2
    _ ≤ _ := rec1

end Review.Almost
