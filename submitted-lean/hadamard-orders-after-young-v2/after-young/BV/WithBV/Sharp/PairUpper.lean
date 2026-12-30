/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.PairCollisions

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

set_option maxHeartbeats 1000000 in
/-- Per quadruple, in the range of `MomentHyp`. -/
theorem Npair_le (ls : ArithLS) (lam Y Z : ℝ) (l : ℕ) (hlam : 10 ^ 6 ≤ lam)
    (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2)) (hl : (2 : ℝ) ^ l ≤ 2 * lam)
    (z z' : ℕ × ℕ) (hz : z ∈ ReviewMoments.pairSet Y) (hz' : z' ∈ ReviewMoments.pairSet Y)
    (hvv : z.2 ≠ z'.2) :
    ((Npair (Z / Y) l z.1 z.2 z'.1 z'.2).card : ℝ) ≤
      8 * Z * (Nat.gcd (z.1 + 2 * z.2) (z'.1 + 2 * z'.2) : ℕ) / (2 ^ l * Y ^ 2 * lam ^ 4) *
        (FK (z.1 + 2 * z.2) * FK (z'.1 + 2 * z'.2) * FK ((z.2 : ℤ) - z'.2).natAbs) ^ 2 := by
  obtain ⟨hYl, hZY, hY1, hlogY, hlogZ⟩ := scale_facts lam Y Z hlam hY hZ
  clear hY hZ
  set W := Z / Y with hWdef
  set L := z.1 + 2 * z.2
  set L' := z'.1 + 2 * z'.2
  set h := Nat.gcd L L'
  set n : ℕ := 2 ^ (l + 1) with hndef
  set D : ℕ := ⌊2 * W⌋₊ - ⌊W⌋₊ with hDdef
  set s : ℕ := n * (L' / h) with hsdef
  set U : ℕ := D / s + 1 with hUdef
  set F := FK L * FK L' * FK ((z.2 : ℤ) - z'.2).natAbs
  have hF : 0 ≤ F := by
    have := FK_pos L; have := FK_pos L'; have := FK_pos ((z.2 : ℤ) - z'.2).natAbs; positivity
  obtain ⟨⟨-, -, -, -⟩, ho1, ho2, -⟩ := pairSet_mem hz
  obtain ⟨⟨-, -, -, -⟩, ho1', ho2', -⟩ := pairSet_mem hz'
  have hLodd : Odd L := ho1.add_even (even_two_mul _)
  have hL'odd : Odd L' := ho1'.add_even (even_two_mul _)
  obtain ⟨b1, b2, b3, b4⟩ := pair_bounds (by linarith) hz'
  have hL'ge : 5 * Y ≤ (L' : ℝ) := by simp only [L']; push_cast; linarith
  have hL'le : (L' : ℝ) ≤ 8 * Y := by simp only [L']; push_cast; linarith
  have hh0 : 0 < h := Nat.gcd_pos_of_pos_left _ hLodd.pos
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh0
  have hhL' : (h : ℝ) ≤ L' := by exact_mod_cast Nat.le_of_dvd hL'odd.pos (Nat.gcd_dvd_right _ _)
  have hn : (n : ℝ) = 2 * 2 ^ l := by simp [hndef, pow_succ]; ring
  have hl1 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have hsR : (s : ℝ) = n * L' / h := by
    simp only [hsdef]; push_cast
    rw [Nat.cast_div (Nat.gcd_dvd_right L L') (by exact_mod_cast hh0.ne')]; ring
  have hs_lo : (n : ℝ) * (5 * Y) / h ≤ s := by
    rw [hsR]; apply div_le_div_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hL'ge (by positivity)
  have hs_hi : (s : ℝ) ≤ n * (8 * Y) := by
    rw [hsR, div_le_iff₀ (by linarith)]
    have : (n : ℝ) * L' ≤ n * (8 * Y) := mul_le_mul_of_nonneg_left hL'le (by positivity)
    nlinarith [show (0 : ℝ) ≤ n * (8 * Y) by positivity]
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs_lo
  -- W
  have hW3 : Y ^ 3 ≤ W := by
    rw [hWdef, le_div_iff₀ (by linarith)]; nlinarith
  have hW0 : 0 < W := by have : (1 : ℝ) ≤ Y ^ 3 := one_le_pow₀ hY1; linarith
  have hZ0 : 0 < Z := by have : (1 : ℝ) ≤ Y ^ 4 := one_le_pow₀ hY1; linarith
  have hfl : ⌊W⌋₊ ≤ ⌊2 * W⌋₊ := Nat.floor_le_floor (by linarith)
  have hD_hi : (D : ℝ) ≤ W + 1 := by
    simp only [hDdef]; rw [Nat.cast_sub hfl]
    have := Nat.floor_le (show 0 ≤ 2 * W by linarith)
    have := Nat.lt_floor_add_one W
    linarith
  have hD_lo : W - 1 ≤ (D : ℝ) := by
    simp only [hDdef]; rw [Nat.cast_sub hfl]
    have := Nat.floor_le (show 0 ≤ W by linarith)
    have := Nat.lt_floor_add_one (2 * W)
    linarith
  have hU_hi : (U : ℝ) ≤ (W + 1) / s + 1 := by
    simp only [hUdef]; push_cast
    have := Nat.cast_div_le (α := ℝ) (m := D) (n := s)
    have : (D : ℝ) / s ≤ (W + 1) / s := div_le_div_of_nonneg_right hD_hi hs0.le
    linarith
  have hU_lo : (D : ℝ) / s ≤ U := by
    have hs' : 0 < s := by exact_mod_cast hs0
    have := Nat.lt_div_mul_add (a := D) hs'
    have : (D : ℝ) < ((D / s : ℕ) : ℝ) * s + s := by exact_mod_cast this
    rw [div_le_iff₀ hs0]; simp only [hUdef]; push_cast; linarith
  have hlam0 : 0 < lam := by linarith
  have hn_hi : (n : ℝ) ≤ 4 * lam := by rw [hn]; linarith
  have hn0 : (0 : ℝ) < n := by positivity
  have hsh : (n : ℝ) * (5 * Y) ≤ s * h := by
    have := hs_lo; rw [div_le_iff₀ (by linarith)] at this; linarith
  have hW4 : 4 ≤ W := by
    have := le_self_pow₀ hY1 (show 3 ≠ 0 by norm_num)
    nlinarith
  have hZW : Z = W * Y := by rw [hWdef]; field_simp
  have hUup := U_upper lam Y W s n h U hlam hYl hY1 hW3 hh1 hn0 hn_hi hs0 hsh hU_hi
  have hlogU := logU_lower lam Y Z W s D U n hlam hY1 hZ0 hlogY hlogZ hZW hW4 hn_hi hs0 hs_hi
    hD_lo hU_lo
  have hU8 : (10 : ℝ) ^ 8 ≤ Real.log U := by
    have : (10 : ℝ) ^ 12 ≤ lam ^ 2 := by nlinarith
    linarith
  have hs1 : (1 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ n * (5 * Y) / h := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hX : Real.sqrt U ≤ ⌊W⌋₊ := by
    have := Nat.lt_floor_add_one W
    have := sqrtU_le W s U hW4 hs1 hU_hi
    linarith
  have hmain := Npair_card ls l z.1 z.2 z'.1 z'.2 W hLodd hL'odd hvv U rfl hU8 hX
  refine hmain.trans ?_
  rw [hn] at hUup
  exact final_ineq lam Y Z W U h F (Real.log U) l hlam (by linarith) hW0.le (by linarith) hF hZW
    (Nat.cast_nonneg _) hUup hlogU


/-- `16^(16^1000) ≤ e^{λ/10^6}` once `λ ≥ e^{10^12}`. -/
lemma G_le (lam : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) :
    (16 : ℝ) ^ (16 ^ 1000 : ℕ) ≤ Real.exp (lam / 10 ^ 6) := by
  have he3 : (20 : ℝ) ≤ Real.exp 3 := by
    have := Real.exp_one_gt_d9
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
  have hlog16 : Real.log 16 ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]; linarith
  have hbig : (3 * 10 ^ 6 : ℝ) * 16 ^ 1000 ≤ lam := by
    have h1 : (3 * 10 ^ 6 : ℝ) * 16 ^ 1000 ≤ 20 ^ 1005 := by
      rw [show (1005 : ℕ) = 5 + 1000 from rfl, pow_add]
      exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
        (by positivity) (by positivity)
    have h2 : (20 : ℝ) ^ 1005 ≤ Real.exp 3 ^ 1005 := pow_le_pow_left₀ (by norm_num) he3 _
    have h3 : Real.exp 3 ^ 1005 ≤ Real.exp (10 ^ 12) := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by norm_num)
    exact h1.trans (h2.trans (h3.trans hlam))
  have hG : (16 : ℝ) ^ (16 ^ 1000 : ℕ) = Real.exp ((16 ^ 1000 : ℕ) * Real.log 16) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [hG]
  apply Real.exp_le_exp.mpr
  have hN : ((16 ^ 1000 : ℕ) : ℝ) = (16 : ℝ) ^ 1000 := by push_cast; rfl
  rw [hN]
  have hN0 : (0 : ℝ) ≤ (16 : ℝ) ^ 1000 := by positivity
  generalize (16 : ℝ) ^ 1000 = N at hbig hN0 ⊢
  rw [le_div_iff₀ (by norm_num)]
  have : N * Real.log 16 ≤ N * 3 := mul_le_mul_of_nonneg_left hlog16 hN0
  linarith

/-- Integers of one class modulo `m` in an interval of length `B`. -/
lemma prog_card (M0 c : ℤ) (B m : ℕ) (hm : 0 < m) (S : Finset ℤ)
    (hS : ∀ x ∈ S, M0 < x ∧ x ≤ M0 + B ∧ x ≡ c [ZMOD m]) : (S.card : ℝ) ≤ B / m + 1 := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hcard : S.card ≤ (range (B / m + 1)).card := by
    apply card_le_card_of_injOn (fun x => ((x - M0 - 1) / m).toNat)
    · intro x hx
      obtain ⟨h1, h2, -⟩ := hS x hx
      simp only [coe_range, Set.mem_Iio]
      have h0 : 0 ≤ (x - M0 - 1) / m := Int.ediv_nonneg (by linarith) hm'.le
      have hle : (x - M0 - 1) / m ≤ ((B / m : ℕ) : ℤ) := by
        push_cast
        exact Int.ediv_le_ediv hm' (by linarith)
      omega
    · intro x hx y hy hxy
      obtain ⟨hx1, -, hxc⟩ := hS x hx
      obtain ⟨hy1, -, hyc⟩ := hS y hy
      simp only at hxy
      have h0x : 0 ≤ (x - M0 - 1) / m := Int.ediv_nonneg (by linarith) hm'.le
      have h0y : 0 ≤ (y - M0 - 1) / m := Int.ediv_nonneg (by linarith) hm'.le
      have hq : (x - M0 - 1) / m = (y - M0 - 1) / m := by omega
      have hr : (x - M0 - 1) % m = (y - M0 - 1) % m := by
        have := (hxc.trans hyc.symm).sub_right (M0 + 1)
        simpa [Int.ModEq, sub_sub] using this
      have ex := Int.ediv_mul_add_emod (x - M0 - 1) m
      have ey := Int.ediv_mul_add_emod (y - M0 - 1) m
      rw [hq, hr] at ex
      linarith
  rw [card_range] at hcard
  have : (S.card : ℝ) ≤ ((B / m : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have := Nat.cast_div_le (α := ℝ) (m := B) (n := m)
  linarith


lemma lam_facts (lam : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) : 10 ^ 20 ≤ lam := by
  have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 ^ 12 by norm_num)
  norm_num at this hlam ⊢; linarith

lemma log_small (lam : ℝ) (hlam : 10 ^ 6 ≤ lam) (c : ℝ) (hc : 0 < c) (hc' : 4 * 10 ^ 6 ≤ c ^ 2 * lam) :
    Real.log lam ≤ c * lam := by
  have h1 := ReviewSieve.log_le_sqrt lam (by linarith)
  have hs : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 ≤ Real.sqrt lam := Real.sqrt_nonneg _
  have h2 : 2 * Real.sqrt lam ≤ c * lam := by
    have : 1000 ≤ Real.sqrt lam := by
      rw [show (1000 : ℝ) = Real.sqrt (10 ^ 6) by
        rw [show (10 : ℝ) ^ 6 = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hlam
    have hsq : (c * Real.sqrt lam) ^ 2 = c ^ 2 * lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hcs : 2 ≤ c * Real.sqrt lam := by nlinarith [mul_nonneg hc.le hs0]
    calc 2 * Real.sqrt lam ≤ (c * Real.sqrt lam) * Real.sqrt lam := by nlinarith
      _ = c * lam := by rw [mul_assoc, hs]
  linarith

end ReviewSecond
