/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.WeightedPairs

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

set_option maxHeartbeats 1000000 in
/-- The sum over `v, v'` for fixed `u, u'` and `h`. -/
theorem inner_uu (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (h : ℕ) (hh : Odd h) (hhE : (h : ℝ) ≤ Real.exp (lam / 100))
    (u u' : ℕ) (hu : u ∈ Uset Y) (hu' : u' ∈ Uset Y) :
    ∑ vv ∈ (Vset Y u h ×ˢ Vset Y u' h).filter (fun vv => vv.1 ≠ vv.2), Wq (u, vv.1) (u', vv.2) ≤
      (betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1 + betaL lam Y u h 0 1 * betaL lam Y u' h 6 (16 / 5) +
        betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1) / 3 := by
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  obtain ⟨huo, huY, -⟩ := Uset_mem hY0.le hu
  obtain ⟨huo', huY', -⟩ := Uset_mem hY0.le hu'
  set A := Vset Y u h
  set B := Vset Y u' h
  set F := (Vset Y u h ×ˢ Vset Y u' h).filter (fun vv : ℕ × ℕ => vv.1 ≠ vv.2)
  have pt : ∀ vv ∈ F, Wq (u, vv.1) (u', vv.2) ≤
      (FK (u + 2 * vv.1) ^ 6 + FK (u' + 2 * vv.2) ^ 6 + FK ((vv.1 : ℤ) - vv.2).natAbs ^ 6) / 3 := by
    intro vv _
    have := amgm3 (FK (u + 2 * vv.1) ^ 2) (FK (u' + 2 * vv.2) ^ 2) (FK ((vv.1 : ℤ) - vv.2).natAbs ^ 2)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    simp only [Wq]
    calc (FK (u + 2 * vv.1) * FK (u' + 2 * vv.2) * FK ((vv.1 : ℤ) - vv.2).natAbs) ^ 2
        = FK (u + 2 * vv.1) ^ 2 * FK (u' + 2 * vv.2) ^ 2 * FK ((vv.1 : ℤ) - vv.2).natAbs ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring
  refine (sum_le_sum pt).trans ?_
  rw [← sum_div, sum_add_distrib, sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hA6 := Vsum0 ls lam Y hlam hY u h huo huY hh hhE 6 (by norm_num) (16 / 5) Eb26
  have hA0 := Vsum0 ls lam Y hlam hY u h huo huY hh hhE 0 (by norm_num) 1 (Eb0 2)
  have hB6 := Vsum0 ls lam Y hlam hY u' h huo' huY' hh hhE 6 (by norm_num) (16 / 5) Eb26
  have hB0 := Vsum0 ls lam Y hlam hY u' h huo' huY' hh hhE 0 (by norm_num) 1 (Eb0 2)
  simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one] at hA0 hB0
  have nA : 0 ≤ ∑ v ∈ A, FK (u + 2 * v) ^ 6 := sum_nonneg (fun _ _ => by positivity)
  have nB : 0 ≤ ∑ v ∈ B, FK (u' + 2 * v) ^ 6 := sum_nonneg (fun _ _ => by positivity)
  have T1 : ∑ vv ∈ F, FK (u + 2 * vv.1) ^ 6 ≤ betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
    rw [sum_product]
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum, mul_comm]
    exact mul_le_mul hA6 (by simpa using hB0) (Nat.cast_nonneg _) (nA.trans hA6)
  have T2 : ∑ vv ∈ F, FK (u' + 2 * vv.2) ^ 6 ≤ betaL lam Y u h 0 1 * betaL lam Y u' h 6 (16 / 5) := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
    rw [sum_product_right]
    simp only [sum_const, nsmul_eq_mul]
    rw [← mul_sum]
    exact mul_le_mul (by simpa using hA0) hB6 nB (le_trans (Nat.cast_nonneg _) (by simpa using hA0))
  have T3 : ∑ vv ∈ F, FK ((vv.1 : ℤ) - vv.2).natAbs ^ 6 ≤
      betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1 := by
    rw [sum_filter_prod_ne (fun vv : ℕ × ℕ => FK ((vv.1 : ℤ) - vv.2).natAbs ^ 6)]
    have each : ∀ b ∈ B, ∑ a ∈ A.filter (fun a => a ≠ b), FK ((a : ℤ) - b).natAbs ^ 6 ≤
        betaL lam Y u h 6 (16 / 5) := by
      intro b hb
      exact Vsum_diff ls lam Y hlam hY u h b huo huY (Vset_mem hY0.le hb).2 hh hhE
    refine (sum_le_sum each).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    have hb6 : 0 ≤ betaL lam Y u h 6 (16 / 5) := nA.trans hA6
    exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hB0) hb6
  linarith


/-- Quadruples with `h ∣ L, L'` and `2Δh ∣ u - u'`. -/
noncomputable def Qset (Y : ℝ) (l h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((ReviewMoments.pairSet Y) ×ˢ (ReviewMoments.pairSet Y)).filter (fun zz =>
    zz.1.2 ≠ zz.2.2 ∧ h ∣ zz.1.1 + 2 * zz.1.2 ∧ h ∣ zz.2.1 + 2 * zz.2.2 ∧
      ((2 ^ (l + 1) * h : ℕ) : ℤ) ∣ (zz.1.1 : ℤ) - zz.2.1)

/-- The constant of the fixed-`h` sum. -/
noncomputable def Kh (lam Y : ℝ) (l h : ℕ) : ℝ :=
  (((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * FK (2 * h) ^ 2) ^ 2 * FK (2 * h) ^ 6 *
    (16 / 5) * gammaU lam Y 2 * gammaU lam Y (2 ^ (l + 1) * h)

set_option maxHeartbeats 1000000 in
theorem quad_h (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (l h : ℕ) (hl : (2 : ℝ) ^ l ≤ 2 * lam) (hh : Odd h) (hhE : (h : ℝ) ≤ Real.exp (lam / 100)) :
    ∑ zz ∈ Qset Y l h, Wq zz.1 zz.2 ≤ Kh lam Y l h := by
  classical
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have hlam0 : 0 < lam := by have := lam_facts lam hlam; linarith
  set k := 2 ^ (l + 1) * h with hkdef
  set Uf : ℕ → Finset ℕ := fun u => (Uset Y).filter (fun u' : ℕ => (k : ℤ) ∣ (u' : ℤ) - u)
  set Vf : ℕ → ℕ → Finset (ℕ × ℕ) := fun u u' =>
    (Vset Y u h ×ˢ Vset Y u' h).filter (fun vv : ℕ × ℕ => vv.1 ≠ vv.2)
  set S4 := (Uset Y).biUnion (fun u => (Uf u).biUnion (fun u' =>
    (Vf u u').image (fun vv => ((u, vv.1), (u', vv.2)))))
  have hsub : Qset Y l h ⊆ S4 := by
    intro zz hzz
    simp only [Qset, mem_filter, mem_product] at hzz
    obtain ⟨⟨hz1, hz2⟩, hvv, hL, hL', hk⟩ := hzz
    obtain ⟨⟨a1, a2, a3, a4⟩, o1, o2, p1, p2, p3⟩ := pairSet_mem hz1
    obtain ⟨⟨b1, b2, b3, b4⟩, o1', o2', p1', p2', p3'⟩ := pairSet_mem hz2
    simp only [S4, Uf, Vf, mem_biUnion, mem_image, mem_filter, mem_product, Uset, Vset, mem_Icc]
    refine ⟨zz.1.1, ⟨⟨a1, a2⟩, o1, p1⟩, zz.2.1, ⟨⟨⟨b1, b2⟩, o1', p1'⟩, ?_⟩, (zz.1.2, zz.2.2),
      ⟨⟨⟨⟨a3, a4⟩, o2, p2, p3, hL⟩, ⟨⟨b3, b4⟩, o2', p2', p3', hL'⟩⟩, hvv⟩, rfl⟩
    rw [← dvd_neg, neg_sub]; exact hk
  have hnn : ∀ x : (ℕ × ℕ) × (ℕ × ℕ), 0 ≤ Wq x.1 x.2 := fun x => Wq_nonneg _ _
  calc ∑ zz ∈ Qset Y l h, Wq zz.1 zz.2
      ≤ ∑ zz ∈ S4, Wq zz.1 zz.2 := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hnn x)
    _ ≤ ∑ u ∈ Uset Y, ∑ zz ∈ (Uf u).biUnion (fun u' =>
          (Vf u u').image (fun vv => ((u, vv.1), (u', vv.2)))), Wq zz.1 zz.2 :=
        sum_biUnion_le_of_nonneg _ _ _ hnn
    _ ≤ ∑ u ∈ Uset Y, ∑ u' ∈ Uf u, ∑ vv ∈ Vf u u', Wq (u, vv.1) (u', vv.2) := by
        apply sum_le_sum; intro u _
        refine (sum_biUnion_le_of_nonneg _ _ _ hnn).trans (le_of_eq ?_)
        apply sum_congr rfl; intro u' _
        rw [sum_image]
        intro x _ y _ e; simp only [Prod.mk.injEq] at e; exact Prod.ext e.1.2 e.2.2
    _ ≤ ∑ u ∈ Uset Y, ∑ u' ∈ Uf u,
          (betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1 + betaL lam Y u h 0 1 * betaL lam Y u' h 6 (16 / 5) +
            betaL lam Y u h 6 (16 / 5) * betaL lam Y u' h 0 1) / 3 := by
        apply sum_le_sum; intro u hu; apply sum_le_sum; intro u' hu'
        exact inner_uu ls lam Y hlam hY h hh hhE u u' hu (mem_filter.mp hu').1
    _ = ∑ u ∈ Uset Y, ∑ u' ∈ Uf u,
          (((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * FK (2 * h) ^ 2) ^ 2 *
            FK (2 * h) ^ 6 * (16 / 5) * (FK (2 * u + 1) ^ 2 * FK (2 * u' + 1) ^ 2) := by
        apply sum_congr rfl; intro u _; apply sum_congr rfl; intro u' _
        simp only [betaL]; ring
    _ = (((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * FK (2 * h) ^ 2) ^ 2 *
          FK (2 * h) ^ 6 * (16 / 5) *
          ∑ u ∈ Uset Y, FK (2 * u + 1) ^ 2 * ∑ u' ∈ Uf u, FK (2 * u' + 1) ^ 2 := by
        rw [mul_sum]; apply sum_congr rfl; intro u _; rw [mul_sum, mul_sum]
    _ ≤ Kh lam Y l h := by
        have hkE : (k : ℝ) ≤ 4 * lam * Real.exp (lam / 100) := by
          simp only [hkdef]; push_cast
          have : (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l := by ring
          rw [this]
          have hE1 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
          nlinarith [mul_le_mul hl hhE hE1 (by positivity)]
        have hk0 : 0 < k := Nat.mul_pos (by positivity) hh.pos
        have inner : ∀ u ∈ Uset Y, ∑ u' ∈ Uf u, FK (2 * u' + 1) ^ 2 ≤ gammaU lam Y k :=
          fun u _ => Usum ls lam Y hlam hY k u hk0 hkE
        have outer : ∑ u ∈ Uset Y, FK (2 * u + 1) ^ 2 ≤ gammaU lam Y 2 := by
          have h2E : ((2 : ℕ) : ℝ) ≤ 4 * lam * Real.exp (lam / 100) := by
            have : (1 : ℝ) ≤ Real.exp (lam / 100) := Real.one_le_exp (by positivity)
            have := lam_facts lam hlam
            push_cast; nlinarith
          refine le_trans (le_of_eq ?_) (Usum ls lam Y hlam hY 2 1 (by norm_num) h2E)
          rw [filter_true_of_mem]
          intro u hu
          obtain ⟨t, ht⟩ := (Uset_mem hY0.le hu).1
          exact ⟨t, by push_cast [ht]; ring⟩
        have hg : 0 ≤ gammaU lam Y k := by
          unfold gammaU; have := FK_pos 1; have := FK_pos (2 * k); positivity
        have hK0 : 0 ≤ (((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * FK (2 * h) ^ 2) ^ 2 *
            FK (2 * h) ^ 6 * (16 / 5) := by have := FK_pos (2 * h); positivity
        have s1 : ∑ u ∈ Uset Y, FK (2 * u + 1) ^ 2 * ∑ u' ∈ Uf u, FK (2 * u' + 1) ^ 2 ≤
            (∑ u ∈ Uset Y, FK (2 * u + 1) ^ 2) * gammaU lam Y k := by
          rw [sum_mul]
          exact sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (inner u hu) (sq_nonneg _))
        have s2 : (∑ u ∈ Uset Y, FK (2 * u + 1) ^ 2) * gammaU lam Y k ≤ gammaU lam Y 2 * gammaU lam Y k :=
          mul_le_mul_of_nonneg_right outer hg
        calc _ ≤ (((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * FK (2 * h) ^ 2) ^ 2 *
              FK (2 * h) ^ 6 * (16 / 5) * (gammaU lam Y 2 * gammaU lam Y k) :=
              mul_le_mul_of_nonneg_left (s1.trans s2) hK0
          _ = Kh lam Y l h := by simp only [Kh, hkdef]; ring


lemma FK_eq_Ff (n : ℕ) : FK n = ReviewEuler.Ff n := rfl

end ReviewSecond
