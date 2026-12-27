/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.SmallDivisors

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

set_option maxHeartbeats 1000000 in
theorem Tset_card (Y : ℝ) (hY : 1 ≤ Y) (h : ℕ) (hh : Odd h) (hh8 : (h : ℝ) ≤ 8 * Y) :
    ((Tset Y h).card : ℝ) ≤ 2000 * Y ^ 4 / (h : ℝ) ^ 3 := by
  classical
  have hh0 : 0 < h := hh.pos
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  set Ul := Icc ⌈Y⌉₊ ⌊2 * Y⌋₊
  set Vl := Icc ⌈2 * Y⌉₊ ⌊3 * Y⌋₊
  set U2 : ℕ → Finset ℕ := fun u => Ul.filter (fun u' => (h : ℤ) ∣ (u' : ℤ) - u)
  set V2 : ℕ → Finset ℕ := fun u => Vl.filter (fun v => h ∣ u + 2 * v)
  have hsub : Tset Y h ⊆ Ul.biUnion (fun u => (U2 u).biUnion (fun u' =>
      (V2 u ×ˢ V2 u').image (fun vv => ((u, vv.1), (u', vv.2))))) := by
    intro zz hzz
    simp only [Tset, mem_filter, mem_product] at hzz
    obtain ⟨⟨hz1, hz2⟩, hL, hL', hk⟩ := hzz
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := pairSet_mem hz1
    obtain ⟨⟨b1, b2, b3, b4⟩, -⟩ := pairSet_mem hz2
    simp only [U2, V2, Ul, Vl, mem_biUnion, mem_image, mem_filter, mem_product, mem_Icc]
    refine ⟨zz.1.1, ⟨a1, a2⟩, zz.2.1, ⟨⟨b1, b2⟩, ?_⟩, (zz.1.2, zz.2.2),
      ⟨⟨⟨a3, a4⟩, hL⟩, ⟨b3, b4⟩, hL'⟩, rfl⟩
    rw [← dvd_neg, neg_sub]; exact hk
  -- class counts
  have hUl : (Ul.card : ℝ) ≤ Y + 1 := by
    simp only [Ul, Nat.card_Icc]
    have h1 := Nat.floor_le (show 0 ≤ 2 * Y by linarith)
    have h2 := Nat.le_ceil Y
    rcases le_total (⌊2 * Y⌋₊ + 1) ⌈Y⌉₊ with hc | hc
    · rw [Nat.sub_eq_zero_of_le hc]; simp; linarith
    · rw [Nat.cast_sub hc]; push_cast; linarith
  have hcls : ∀ (S : Finset ℕ) (a b : ℕ), S ⊆ Icc a b → (b : ℝ) + 1 - a ≤ Y + 1 →
      (∀ x ∈ S, ∀ y ∈ S, (h : ℤ) ∣ (x : ℤ) - y) → (S.card : ℝ) ≤ 10 * Y / h := by
    intro S a b hS hab hc
    refine (class_count S a b h hh0 hS hc).trans ?_
    have : ((b + 1 - a : ℕ) : ℝ) ≤ Y + 1 := by
      rcases le_total (b + 1) a with h1 | h1
      · rw [Nat.sub_eq_zero_of_le h1]; simp; linarith
      · rw [Nat.cast_sub h1]; push_cast; linarith
    rw [div_add_one hhR.ne', div_le_div_iff_of_pos_right hhR]
    linarith
  have hU2 : ∀ u, ((U2 u).card : ℝ) ≤ 10 * Y / h := by
    intro u
    apply hcls _ ⌈Y⌉₊ ⌊2 * Y⌋₊ (filter_subset _ _)
    · have h1 := Nat.floor_le (show 0 ≤ 2 * Y by linarith)
      have h2 := Nat.le_ceil Y
      linarith
    · intro x hx y hy
      have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
      have := dvd_sub ‹(h : ℤ) ∣ (x : ℤ) - u› ‹(h : ℤ) ∣ (y : ℤ) - u›
      simpa using this
  have hV2 : ∀ u, ((V2 u).card : ℝ) ≤ 10 * Y / h := by
    intro u
    apply hcls _ ⌈2 * Y⌉₊ ⌊3 * Y⌋₊ (filter_subset _ _)
    · have h1 := Nat.floor_le (show 0 ≤ 3 * Y by linarith)
      have h2 := Nat.le_ceil (2 * Y)
      linarith
    · intro x hx y hy
      have hx' : (h : ℤ) ∣ ((u + 2 * x : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (mem_filter.mp hx).2
      have hy' : (h : ℤ) ∣ ((u + 2 * y : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (mem_filter.mp hy).2
      have h2 : (h : ℤ) ∣ 2 * ((x : ℤ) - y) := by
        have := dvd_sub hx' hy'; push_cast at this
        rw [show 2 * ((x : ℤ) - y) = (u + 2 * x) - (u + 2 * y) by ring]; exact this
      have hc2 : IsCoprime (h : ℤ) 2 := by
        have := Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_right.mpr hh)
        simpa using this
      exact hc2.dvd_of_dvd_mul_left h2
  have hcardN : (Tset Y h).card ≤ ∑ u ∈ Ul, ∑ u' ∈ U2 u, (V2 u).card * (V2 u').card := by
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun u _ => ?_)))
    refine card_biUnion_le.trans (sum_le_sum (fun u' _ => ?_))
    exact card_image_le.trans (le_of_eq (card_product _ _))
  have hcardR : ((Tset Y h).card : ℝ) ≤ ∑ u ∈ Ul, ∑ u' ∈ U2 u, ((V2 u).card : ℝ) * (V2 u').card := by
    exact_mod_cast hcardN
  set c := 10 * Y / h
  have hc0 : 0 ≤ c := by positivity
  have step : ∀ u ∈ Ul, ∑ u' ∈ U2 u, ((V2 u).card : ℝ) * (V2 u').card ≤ c * (c * c) := by
    intro u _
    calc ∑ u' ∈ U2 u, ((V2 u).card : ℝ) * (V2 u').card ≤ ∑ u' ∈ U2 u, c * c :=
          sum_le_sum (fun u' _ => mul_le_mul (hV2 u) (hV2 u') (Nat.cast_nonneg _) hc0)
      _ = (U2 u).card * (c * c) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ c * (c * c) := mul_le_mul_of_nonneg_right (hU2 u) (by positivity)
  refine hcardR.trans ((sum_le_sum step).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  calc (Ul.card : ℝ) * (c * (c * c)) ≤ (Y + 1) * (c * (c * c)) :=
        mul_le_mul_of_nonneg_right hUl (by positivity)
    _ ≤ 2 * Y * (c * (c * c)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2000 * Y ^ 4 / (h : ℝ) ^ 3 := by simp only [c]; field_simp; ring

lemma FK_sq_exp (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (n : ℕ) (hn : n ≠ 0) (hnY : (n : ℝ) ≤ 10 * Y) :
    FK n ^ 2 ≤ Real.exp (lam / 500) := by
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  refine (FK_sq_le n hn).trans ((mul_le_mul (G_le lam hlam)
    (Real.rpow_le_rpow (Nat.cast_nonneg n) hnY (by norm_num)) (by positivity)
    (Real.exp_pos _).le).trans ?_)
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add,
      Real.log_mul (by norm_num) hY0.ne', hY, Real.log_exp]
  apply Real.exp_le_exp.mpr
  linarith [lam_facts lam hlam, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)]

lemma Wq_exp (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (z z' : ℕ × ℕ) (hz : z ∈ ReviewMoments.pairSet Y) (hz' : z' ∈ ReviewMoments.pairSet Y)
    (hvv : z.2 ≠ z'.2) :
    Wq z z' ≤ Real.exp (3 * lam / 500) := by
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  obtain ⟨-, hu, -, hv⟩ := pair_bounds hY0.le hz
  obtain ⟨-, hu', -, hv'⟩ := pair_bounds hY0.le hz'
  have h1 := (pairSet_mem hz).2.1.pos
  have h2 := (pairSet_mem hz').2.1.pos
  have hd : (((z.2 : ℤ) - z'.2).natAbs : ℝ) ≤ 10 * Y := by
    have : ((z.2 : ℤ) - z'.2).natAbs ≤ z.2 + z'.2 := by omega
    exact le_trans (by exact_mod_cast this :
      (((z.2 : ℤ) - z'.2).natAbs : ℝ) ≤ (z.2 : ℝ) + z'.2) (by linarith)
  unfold Wq
  rw [mul_pow, mul_pow, show 3 * lam / 500 = lam / 500 + lam / 500 + lam / 500 by ring,
      Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul
    (FK_sq_exp lam Y hlam hY _ (by omega) (by push_cast; linarith))
    (FK_sq_exp lam Y hlam hY _ (by omega) (by push_cast; linarith))
    (sq_nonneg _) (Real.exp_pos _).le)
    (FK_sq_exp lam Y hlam hY _ (by omega) hd) (sq_nonneg _) (by positivity)

lemma Qset_card (Y : ℝ) (hY : 1 ≤ Y) (l h : ℕ) (hh : Odd h) (hh8 : (h : ℝ) ≤ 8 * Y) :
    ((Qset Y l h).card : ℝ) ≤ 2000 * Y ^ 4 / (h : ℝ) ^ 3 := by
  have hs : Qset Y l h ⊆ Tset Y h := by
    intro zz hzz
    obtain ⟨hp, -, h1, h2, hd⟩ := mem_filter.mp hzz
    rw [Nat.cast_mul] at hd
    exact mem_filter.mpr ⟨hp, h1, h2, dvd_of_mul_left_dvd hd⟩
  exact le_trans (Nat.cast_le.mpr (card_le_card hs)) (Tset_card Y hY h hh hh8)

lemma polynomial_le_exp (lam : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) :
    64000 * lam ^ 12 ≤ Real.exp (lam / 250) := by
  have hl := lam_facts lam hlam
  have h0 : 0 < lam := by linarith
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
  push_cast
  have hs := log_small lam (by linarith) (1 / 10000) (by norm_num) (by norm_num; linarith)
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64000 by norm_num)]

lemma tail_cost (lam : ℝ) (l : ℕ) (hlam : Real.exp (10 ^ 12) ≤ lam)
    (hl : (2 : ℝ) ^ l ≤ 2 * lam) :
    16000 * 2 ^ l * lam ^ 6 * Real.exp (3 * lam / 500) ≤
      (⌊Real.exp (lam / 100)⌋₊ : ℝ) := by
  have hl1 : 1 ≤ lam := by linarith [lam_facts lam hlam]
  have hl0 : 0 < lam := by linarith
  have hpoly : 2 * (16000 * 2 ^ l * lam ^ 6) ≤ Real.exp (lam / 250) := by
    refine le_trans ?_ (polynomial_le_exp lam hlam)
    calc
      _ ≤ 2 * (16000 * (2 * lam) * lam ^ 6) := by gcongr
      _ = 64000 * lam ^ 7 := by ring
      _ ≤ _ := by gcongr; norm_num
  have hcost := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (3 * lam / 500)).le
  rw [← Real.exp_add, show lam / 250 + 3 * lam / 500 = lam / 100 by ring] at hcost
  have hN : 1 ≤ ⌊Real.exp (lam / 100)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  have hN' : (1 : ℝ) ≤ ⌊Real.exp (lam / 100)⌋₊ := by exact_mod_cast hN
  linarith [Nat.lt_floor_add_one (Real.exp (lam / 100))]

lemma countAt_tail (ls : ArithLS) (lam Y Z : ℝ) (l h : ℕ)
    (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2))
    (hl : (2 : ℝ) ^ l ≤ 2 * lam) (hh : Odd h) (hh8 : (h : ℝ) ≤ 8 * Y) :
    countAt Z Y l h ≤ unitBound lam Y Z l * ⌊Real.exp (lam / 100)⌋₊ * (1 / (h : ℝ) ^ 2) := by
  have h6 : 10 ^ 6 ≤ lam := by linarith [lam_facts lam hlam]
  have hl0 : 0 < lam := by linarith
  have hY1 : 1 ≤ Y := by rw [hY]; exact Real.one_le_exp hl0.le
  have hY0 : 0 < Y := by linarith
  have hZ0 : 0 < Z := hZ.symm ▸ Real.exp_pos _
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh.pos
  have hu : 0 ≤ unitBound lam Y Z l := by unfold unitBound; positivity
  have hsum : ∑ zz ∈ Qset Y l h, Wq zz.1 zz.2 ≤
      2000 * Y ^ 4 / (h : ℝ) ^ 3 * Real.exp (3 * lam / 500) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Qset_card Y hY1 l h hh hh8) (Real.exp_pos _).le)
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro zz hzz
    obtain ⟨hp, hvv, -⟩ := mem_filter.mp hzz
    obtain ⟨hz, hz'⟩ := mem_product.mp hp
    exact Wq_exp lam Y hlam hY _ _ hz hz' hvv
  calc
    _ ≤ _ := countAt_le ls lam Y Z l h h6 hY hZ hl
    _ ≤ 8 * Z / (2 ^ l * Y ^ 2 * lam ^ 4) *
        (h * (2000 * Y ^ 4 / (h : ℝ) ^ 3 * Real.exp (3 * lam / 500))) := by gcongr
    _ = unitBound lam Y Z l * (16000 * 2 ^ l * lam ^ 6 * Real.exp (3 * lam / 500)) *
        (1 / (h : ℝ) ^ 2) := by
      unfold unitBound
      field_simp
      ring
    _ ≤ _ := by gcongr; exact tail_cost lam l hlam hl

/-- The cost of the gcd tail is at most A^2/Z. -/
theorem tail_sum (ls : ArithLS) (lam Y Z : ℝ) (l : ℕ)
    (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam) (hZ : Z = Real.exp (lam ^ 2))
    (hl : (2 : ℝ) ^ l ≤ 2 * lam) :
    ∑ h ∈ (Ioc ⌊Real.exp (lam / 100)⌋₊ ⌊8 * Y⌋₊).filter Odd, countAt Z Y l h ≤
      unitBound lam Y Z l := by
  have hl0 : 0 < lam := by linarith [lam_facts lam hlam]
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  have hZ0 : 0 < Z := hZ.symm ▸ Real.exp_pos _
  have hu : 0 ≤ unitBound lam Y Z l := by unfold unitBound; positivity
  set N := ⌊Real.exp (lam / 100)⌋₊
  set M := ⌊8 * Y⌋₊
  have hN : 1 ≤ N := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : ∀ h ∈ (Ioc N M).filter Odd, countAt Z Y l h ≤
      unitBound lam Y Z l * N * (1 / (h : ℝ) ^ 2) := by
    intro h hh
    obtain ⟨hm, ho⟩ := mem_filter.mp hh
    exact countAt_tail ls lam Y Z l h hlam hY hZ hl ho
      ((Nat.le_floor_iff (by positivity)).mp (mem_Ioc.mp hm).2)
  refine (sum_le_sum hs).trans ?_
  rw [← mul_sum]
  have hi : ∑ h ∈ (Ioc N M).filter Odd, 1 / (h : ℝ) ^ 2 ≤ 1 / (N : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (sum_Ioc_inv_sq N M hN)
  exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by field_simp)

end ReviewSecond
