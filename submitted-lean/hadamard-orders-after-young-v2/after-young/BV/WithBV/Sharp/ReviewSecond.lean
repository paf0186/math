/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.LargeDivisors

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

open ReviewMoments Young in
lemma diagonal (lam Y Z : ℝ) (l : ℕ) (hlam : Real.exp (10 ^ 12) ≤ lam)
    (hY : Y = Real.exp lam) (hZ : 0 < Z) (hl : (2 : ℝ) ^ l ≤ 2 * lam) :
    ((tripleSet Z Y l).card : ℝ) ≤ unitBound lam Y Z l := by
  have hl0 : 0 < lam := by linarith [lam_facts lam hlam]
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  have hs : pairSet Y ⊆ Ioc 0 ⌊2 * Y⌋₊ ×ˢ Ioc 0 ⌊3 * Y⌋₊ := by
    intro z hz
    obtain ⟨⟨-, hu, -, hv⟩, ou, ov, -⟩ := pairSet_mem hz
    exact mem_product.mpr ⟨mem_Ioc.mpr ⟨ou.pos, hu⟩, mem_Ioc.mpr ⟨ov.pos, hv⟩⟩
  have hp := card_le_card hs
  simp only [card_product, Nat.card_Ioc, Nat.sub_zero] at hp
  have hc := (T_card_le Z Y l).trans (Nat.mul_le_mul hp (Nat.sub_le _ _))
  have hsmall : 12 * ((2 : ℝ) ^ l) ^ 2 * lam ^ 10 ≤ Y := by
    calc
      _ ≤ 12 * (2 * lam) ^ 2 * lam ^ 10 := by gcongr
      _ = 48 * lam ^ 12 := by ring
      _ ≤ 64000 * lam ^ 12 := by gcongr; norm_num
      _ ≤ Real.exp (lam / 250) := polynomial_le_exp lam hlam
      _ ≤ Y := by rw [hY]; exact Real.exp_le_exp.mpr (by linarith)
  calc
    ((tripleSet Z Y l).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) * ⌊3 * Y⌋₊ * ⌊2 * (Z / Y)⌋₊ := by
      exact_mod_cast hc
    _ ≤ 2 * Y * (3 * Y) * (2 * (Z / Y)) := by gcongr <;> exact Nat.floor_le (by positivity)
    _ = 12 * Z * Y := by field_simp; ring
    _ ≤ unitBound lam Y Z l := by
      rw [unitBound, le_div_iff₀ (by positivity)]
      calc
        _ = Z * Y * (12 * (2 ^ l) ^ 2 * lam ^ 10) := by ring
        _ ≤ Z * Y * Y := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = _ := by ring

open ReviewMoments Young in
/-- Every nonempty prime count belongs to the fiber at the gcd of L and L'. -/
lemma collision_split (Z Y : ℝ) (hY : 0 ≤ Y) (l N : ℕ) :
    ((collisions (tripleSet Z Y l)).card : ℝ) ≤
      (∑ h ∈ (range (N + 1)).filter Odd, countAt Z Y l h) +
      ∑ h ∈ (Ioc N ⌊8 * Y⌋₊).filter Odd, countAt Z Y l h := by
  classical
  let D := ((pairSet Y) ×ˢ (pairSet Y)).filter fun zz => zz.1.2 ≠ zz.2.2
  let g := fun zz : (ℕ × ℕ) × (ℕ × ℕ) =>
    ((Npair (Z / Y) l zz.1.1 zz.1.2 zz.2.1 zz.2.2).card : ℝ)
  let S := (range (N + 1)).filter Odd
  let T := (Ioc N ⌊8 * Y⌋₊).filter Odd
  have hd : Disjoint S T := by
    rw [disjoint_left]
    intro h hs ht
    have := mem_range.mp (mem_filter.mp hs).1
    have := (mem_Ioc.mp (mem_filter.mp ht).1).1
    omega
  have hsub : (S ∪ T).biUnion (fiber Y l) ⊆ D := by
    intro zz hzz
    obtain ⟨h, -, he⟩ := mem_biUnion.mp hzz
    obtain ⟨hp, hvv, -⟩ := mem_filter.mp (mem_filter.mp he).1
    exact mem_filter.mpr ⟨hp, hvv⟩
  have hcover : ∀ zz ∈ D, zz ∉ (S ∪ T).biUnion (fiber Y l) → g zz = 0 := by
    intro zz hzz hn
    by_contra hg
    obtain ⟨hp, hvv⟩ := mem_filter.mp hzz
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    have hne : (Npair (Z / Y) l zz.1.1 zz.1.2 zz.2.1 zz.2.2).Nonempty := by
      by_contra hempty
      exact hg (by simp [g, not_nonempty_iff_eq_empty.mp hempty])
    have ho := (pairSet_mem ha).2.1.add_even (even_two_mul zz.1.2)
    have ho' := (pairSet_mem hb).2.1.add_even (even_two_mul zz.2.2)
    let h := Nat.gcd (zz.1.1 + 2 * zz.1.2) (zz.2.1 + 2 * zz.2.2)
    have hh : Odd h := odd_of_dvd_odd (Nat.gcd_dvd_left _ _) ho
    have hm : h ∈ S ∪ T := by
      rcases le_or_gt h N with hs | ht
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hs), hh⟩)
      obtain ⟨-, hu, -, hv⟩ := pair_bounds hY ha
      have h8 : h ≤ ⌊8 * Y⌋₊ := by
        refine (Nat.le_of_dvd ho.pos (Nat.gcd_dvd_left _ _)).trans (Nat.le_floor ?_)
        push_cast
        linarith
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht, h8⟩, hh⟩)
    apply hn
    refine mem_biUnion.mpr ⟨h, hm, mem_filter.mpr ⟨?_, rfl⟩⟩
    exact mem_filter.mpr ⟨hp, hvv, Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _,
      (Npair_cong ho ho' hne).1⟩
  calc
    ((collisions (tripleSet Z Y l)).card : ℝ) ≤ ∑ zz ∈ D, g zz := by
      unfold D g
      exact_mod_cast coll_le Z Y l
    _ = ∑ zz ∈ (S ∪ T).biUnion (fiber Y l), g zz := (sum_subset hsub hcover).symm
    _ ≤ ∑ h ∈ S ∪ T, countAt Z Y l h :=
      sum_biUnion_le_of_nonneg _ _ g (fun _ => Nat.cast_nonneg _)
    _ = _ := sum_union hd

open ReviewMoments Young in
theorem momentHyp_of_arithLS (ls : ArithLS) : MomentHyp := by
  intro Z Y l hY _ hl hlog
  rcases le_or_gt Z 0 with hZ | hZ
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hZ).trans (by positivity)
  let lam := Real.sqrt (Real.log Z)
  have hl0 : 0 < lam := by
    have : (0 : ℝ) < 2 ^ l := by positivity
    change 2 ^ l ≤ 2 * lam at hl
    linarith
  have hlogZ : Real.log Z = lam ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hl0).le).symm
  have hZe : Z = Real.exp (lam ^ 2) := by rw [← hlogZ, Real.exp_log hZ]
  have hlogY : Real.log Y = lam := by rw [hY, Real.log_exp]
  rw [hlogY] at hlog
  have hlam := (Real.le_log_iff_exp_le hl0).mp hlog
  have hY0 : 0 < Y := hY.symm ▸ Real.exp_pos _
  have hc := (collision_split Z Y hY0.le l ⌊Real.exp (lam / 100)⌋₊).trans
    (add_le_add (small_sum ls lam Y Z l hlam hY hZe hl) (tail_sum ls lam Y Z l hlam hY hZe hl))
  have hd := diagonal lam Y Z l hlam hY hZ hl
  have hu : 0 ≤ unitBound lam Y Z l := by unfold unitBound; positivity
  refine (mul_le_mul_of_nonneg_right (add_le_add hd hc) hZ.le).trans ?_
  rw [hlogY, hlogZ]
  calc
    _ ≤ 34000000 * unitBound lam Y Z l * Z := by gcongr; linarith
    _ = _ := by unfold unitBound; ring

end ReviewSecond
