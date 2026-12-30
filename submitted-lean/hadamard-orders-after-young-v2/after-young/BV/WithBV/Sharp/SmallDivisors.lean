/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.Quadruples

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

set_option maxHeartbeats 1000000 in
lemma hKh_le (lam Y : ℝ) (hlam : 0 < lam) (l h : ℕ) (hh : Odd h) :
    (h : ℝ) * Kh lam Y l h ≤
      23202 * ((2 * ⌊Y⌋₊ + 2 : ℕ) : ℝ) ^ 4 * FK h ^ 16 / (2 ^ l * (h : ℝ) ^ 2 * lam ^ 6) := by
  set B : ℝ := ((2 * ⌊Y⌋₊ + 2 : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh.pos
  set f := FK h
  set a := FK (2 * h)
  set b := FK (2 * (2 ^ (l + 1) * h))
  have hf1 : 1 ≤ f := FK_one_le h
  have ha1 : 1 ≤ a := FK_one_le _
  have hb1 : 1 ≤ b := FK_one_le _
  have haf : a ≤ f := by
    have := FK_two_pow_mul 1 h hh.pos.ne'; simpa using this
  have hbf : b ≤ f := by
    have := FK_two_pow_mul (l + 2) h hh.pos.ne'
    simp only [b]; rw [show 2 * (2 ^ (l + 1) * h) = 2 ^ (l + 2) * h by ring]; exact this
  have hF4 : FK (2 * 2) = 1 := by simpa using FK_two_pow 2
  have hF1 : FK 1 = 1 := by simpa using FK_two_pow 0
  have heq : (h : ℝ) * Kh lam Y l h =
      23201.672 * B ^ 4 * (a ^ 10 * b ^ 3) / (2 ^ l * (h : ℝ) ^ 2 * lam ^ 6) := by
    simp only [Kh, gammaU, hF4, hF1, B, a, b]
    push_cast
    field_simp
    ring
  rw [heq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : a ^ 10 * b ^ 3 ≤ f ^ 10 * f ^ 3 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith) haf 10) (pow_le_pow_left₀ (by linarith) hbf 3)
      (by positivity) (by positivity)
  have h2 : f ^ 10 * f ^ 3 ≤ f ^ 16 := by
    rw [← pow_add]; exact pow_le_pow_right₀ hf1 (by norm_num)
  have hB4 : 0 ≤ B ^ 4 := by positivity
  have k1 : B ^ 4 * (a ^ 10 * b ^ 3) ≤ B ^ 4 * f ^ 16 := mul_le_mul_of_nonneg_left (h1.trans h2) hB4
  have k2 : 0 ≤ B ^ 4 * f ^ 16 := by positivity
  linarith

/-- Step 2: the sum over odd `h ≤ N` of `h · Kh`. -/
theorem hsum_small (lam Y : ℝ) (hlam : 0 < lam) (l N : ℕ) :
    ∑ h ∈ (range (N + 1)).filter Odd, (h : ℝ) * Kh lam Y l h ≤
      4 * 23202 * ((2 * ⌊Y⌋₊ + 2 : ℕ) : ℝ) ^ 4 / (2 ^ l * lam ^ 6) := by
  set B : ℝ := ((2 * ⌊Y⌋₊ + 2 : ℕ) : ℝ)
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have step : ∀ h ∈ (range (N + 1)).filter Odd, (h : ℝ) * Kh lam Y l h ≤
      23202 * B ^ 4 / (2 ^ l * lam ^ 6) * ReviewEuler.gH h := by
    intro h hh
    have ho := (mem_filter.mp hh).2
    refine (hKh_le lam Y hlam l h ho).trans (le_of_eq ?_)
    have hh0 : (h : ℝ) ≠ 0 := by exact_mod_cast ho.pos.ne'
    simp only [ReviewEuler.gH, if_pos ho, ← FK_eq_Ff]
    field_simp
    simp only [B]; ring
  refine (sum_le_sum step).trans ?_
  rw [← mul_sum]
  have hsum : ∑ h ∈ (range (N + 1)).filter Odd, ReviewEuler.gH h ≤ 4 := by
    refine le_trans (le_of_eq ?_) (ReviewEuler.H_partial (N + 1))
    rw [sum_filter]; apply sum_congr rfl; intro h _
    split_ifs with ho
    · rfl
    · simp [ReviewEuler.gH, ho]
  calc 23202 * B ^ 4 / (2 ^ l * lam ^ 6) * ∑ h ∈ (range (N + 1)).filter Odd, ReviewEuler.gH h
      ≤ 23202 * B ^ 4 / (2 ^ l * lam ^ 6) * 4 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Count the prime pairs only at their actual gcd. The weight bounds
below can then drop the gcd equality. -/
noncomputable def fiber (Y : ℝ) (l h : ℕ) :=
  (Qset Y l h).filter fun zz =>
    Nat.gcd (zz.1.1 + 2 * zz.1.2) (zz.2.1 + 2 * zz.2.2) = h

noncomputable def countAt (Z Y : ℝ) (l h : ℕ) : ℝ :=
  ∑ zz ∈ fiber Y l h, ((Npair (Z / Y) l zz.1.1 zz.1.2 zz.2.1 zz.2.2).card : ℝ)

lemma countAt_le (ls : ArithLS) (lam Y Z : ℝ) (l h : ℕ) (hlam : 10 ^ 6 ≤ lam)
    (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2)) (hl : (2 : ℝ) ^ l ≤ 2 * lam) :
    countAt Z Y l h ≤ 8 * Z / (2 ^ l * Y ^ 2 * lam ^ 4) *
      (h * ∑ zz ∈ Qset Y l h, Wq zz.1 zz.2) := by
  have hZ0 : 0 < Z := hZ.symm ▸ Real.exp_pos _
  rw [mul_sum, mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := fiber Y l h)
    (filter_subset _ _) (fun zz _ _ => by have := Wq_nonneg zz.1 zz.2; positivity))
  apply sum_le_sum
  intro zz hzz
  obtain ⟨hq, he⟩ := mem_filter.mp hzz
  obtain ⟨hp, hvv, -⟩ := mem_filter.mp hq
  obtain ⟨hz, hz'⟩ := mem_product.mp hp
  have b := Npair_le ls lam Y Z l hlam hY hZ hl zz.1 zz.2 hz hz' hvv
  rw [he] at b
  exact b.trans_eq (by unfold Wq; ring)

theorem countAt_small (ls : ArithLS) (lam Y Z : ℝ) (l h : ℕ)
    (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2))
    (hl : (2 : ℝ) ^ l ≤ 2 * lam) (hh : Odd h) (hhE : (h : ℝ) ≤ Real.exp (lam / 100)) :
    countAt Z Y l h ≤ 8 * Z / (2 ^ l * Y ^ 2 * lam ^ 4) * (h * Kh lam Y l h) := by
  have hZ0 : 0 < Z := hZ.symm ▸ Real.exp_pos _
  have h6 : 10 ^ 6 ≤ lam := by linarith [lam_facts lam hlam]
  exact (countAt_le ls lam Y Z l h h6 hY hZ hl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (quad_h ls lam Y hlam hY l h hl hh hhE) (Nat.cast_nonneg _)) (by positivity))

/-- One unit of the second moment before multiplying by Z. -/
noncomputable def unitBound (lam Y Z : ℝ) (l : ℕ) : ℝ :=
  Z * Y ^ 2 / ((2 ^ l) ^ 2 * lam ^ 10)

theorem small_sum (ls : ArithLS) (lam Y Z : ℝ) (l : ℕ)
    (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2))
    (hl : (2 : ℝ) ^ l ≤ 2 * lam) :
    ∑ h ∈ (range (⌊Real.exp (lam / 100)⌋₊ + 1)).filter Odd, countAt Z Y l h ≤
      15000000 * unitBound lam Y Z l := by
  have hl20 := lam_facts lam hlam
  have hl0 : 0 < lam := by linarith
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  have hZ0 : 0 < Z := hZ.symm ▸ Real.exp_pos _
  set N := ⌊Real.exp (lam / 100)⌋₊
  set B : ℝ := ((2 * ⌊Y⌋₊ + 2 : ℕ) : ℝ)
  have hB : B ≤ 2.1 * Y := by
    unfold B
    push_cast
    linarith [Nat.floor_le hY0.le, Real.add_one_le_exp lam, hY]
  have hs : ∀ h ∈ (range (N + 1)).filter Odd, countAt Z Y l h ≤
      8 * Z / (2 ^ l * Y ^ 2 * lam ^ 4) * (h * Kh lam Y l h) := by
    intro h hh
    obtain ⟨hr, ho⟩ := mem_filter.mp hh
    exact countAt_small ls lam Y Z l h hlam hY hZ hl ho
      ((Nat.le_floor_iff (Real.exp_pos _).le).mp (Nat.le_of_lt_succ (mem_range.mp hr)))
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (hsum_small lam Y hl0 l N) (by positivity)).trans ?_
  calc
    _ ≤ 8 * Z / (2 ^ l * Y ^ 2 * lam ^ 4) *
        (4 * 23202 * (2.1 * Y) ^ 4 / (2 ^ l * lam ^ 6)) := by
      gcongr
    _ = 14439514.1184 * unitBound lam Y Z l := by
      unfold unitBound
      field_simp
      ring
    _ ≤ _ := by unfold unitBound; gcongr; norm_num

lemma sum_Ioc_inv_sq (N M : ℕ) (hN : 1 ≤ N) : ∑ h ∈ Ioc N M, 1 / (h : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
  have key : ∀ M, N ≤ M → ∑ h ∈ Ioc N M, 1 / (h : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ioc_succ_top (by omega)]
      have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ hM0.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases le_total N M with h | h
  · have := key M h
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  · rw [Ioc_eq_empty (by omega)]; simp

lemma class_count (S : Finset ℕ) (a b h : ℕ) (hh : 0 < h) (hS : S ⊆ Icc a b)
    (hc : ∀ x ∈ S, ∀ y ∈ S, (h : ℤ) ∣ (x : ℤ) - y) :
    (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) / h + 1 := by
  rcases S.eq_empty_or_nonempty with hE | ⟨s0, hs0⟩
  · rw [hE]; simp; positivity
  have hab : a ≤ b := by have := mem_Icc.mp (hS hs0); omega
  have hcard := prog_card ((a : ℤ) - 1) (s0 : ℤ) (b + 1 - a) h hh (S.image (fun x : ℕ => (x : ℤ)))
    (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      have := mem_Icc.mp (hS hy)
      refine ⟨by omega, by push_cast [show a ≤ b + 1 by omega]; omega, ?_⟩
      exact Int.modEq_iff_dvd.mpr (hc s0 hs0 y hy))
  rwa [card_image_of_injective _ Nat.cast_injective] at hcard

lemma FK_sq_le (n : ℕ) (hn : n ≠ 0) :
    FK n ^ 2 ≤ (16 : ℝ) ^ (16 ^ 1000 : ℕ) * (n : ℝ) ^ ((1 : ℝ) / 1000) := by
  refine le_trans ?_ (tail_pointwise n 2 hn (by norm_num))
  rw [FK_eq, ← prod_pow]
  apply prod_le_prod₀ (fun p _ => by positivity)
  intro p hp
  have h5 := (mem_filter.mp hp).2
  have h0 := fp_pow_sub_nonneg p 2 h5
  have : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  nlinarith

/-- Quadruples with `h ∣ L, L'` and `h ∣ u - u'`. -/
noncomputable def Tset (Y : ℝ) (h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((ReviewMoments.pairSet Y) ×ˢ (ReviewMoments.pairSet Y)).filter (fun zz =>
    h ∣ zz.1.1 + 2 * zz.1.2 ∧ h ∣ zz.2.1 + 2 * zz.2.2 ∧ (h : ℤ) ∣ (zz.1.1 : ℤ) - zz.2.1)

end ReviewSecond
