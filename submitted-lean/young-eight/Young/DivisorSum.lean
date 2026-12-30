import Young.CollisionSieve

open Finset Filter ButsonTowers.ShortIntervalLengths
namespace Young.Sieve

def groupAt (s h : ℕ) := (admissible (2^s) (Nat.log 2 s)).filter fun z => commonDivisor z = h

noncomputable def volume (s : ℕ) : ℝ := ((2:ℝ)^s)^4/(s:ℝ)^7

def SmallDivisors : Prop :=
  ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, 0 < h → h^10 < 2^s →
    ∑ z ∈ groupAt s h, weight z ≤ A*volume s*(G h^k/(h:ℝ)^2)

def LargeDivisors : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ h : ℕ, 0 < h → 2^s ≤ h^10 →
    ∑ z ∈ groupAt s h, weight z ≤ C*volume s*((h:ℝ)^(-(3/2):ℝ))

theorem common_pos {s : ℕ} {z : Pair} (hz : z ∈ admissible (2^s) (Nat.log 2 s)) :
    0 < commonDivisor z := by
  have ht := (mem_product.mp (mem_filter.mp hz).1).1
  have u := (mem_filter.mp ht).2.1.pos
  exact Nat.gcd_pos_of_pos_left _ (by unfold slope; omega)

theorem smallPairSum (small : SmallDivisors) (large : LargeDivisors) :
    SmallPairEstimate := by
  obtain ⟨A,k,ha,hsa⟩ := small
  obtain ⟨B,hb,hsb⟩ := large
  let f (h : ℕ) := A*(G h^k/(h:ℝ)^2) + B*((h:ℝ)^(-(3/2):ℝ))
  have summ : Summable f :=
    ((summable_G_pow_div_sq k).mul_left A).add
      ((Real.summable_nat_rpow (p := -(3/2))).mpr (by norm_num) |>.mul_left B)
  have nn (h : ℕ) : 0 ≤ f h := by
    have := G_nonneg h
    unfold f
    positivity
  refine ⟨(∑' h, f h)+1,by have : 0 ≤ ∑' h, f h := tsum_nonneg nn; linarith,?_⟩
  filter_upwards [hsa,hsb] with s sa sb
  let T := admissible (2^s) (Nat.log 2 s)
  let D := T.image commonDivisor
  have maps : ∀ z ∈ T, commonDivisor z ∈ D := fun z hz => mem_image_of_mem _ hz
  have vp : 0 ≤ volume s := by unfold volume; positivity
  unfold SmallPairBound
  rw [mul_div_assoc,← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ h ∈ D, f h * volume s := by
      apply sum_le_sum
      intro h hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      have hp := common_pos hz
      have gp := G_nonneg (commonDivisor z)
      unfold f
      rw [add_mul]
      rcases lt_or_ge ((commonDivisor z)^10) (2^s) with sm|lg
      · apply le_trans (sa _ hp sm)
        rw [mul_right_comm A]
        exact le_add_of_nonneg_right (by positivity)
      · apply le_trans (sb _ hp lg)
        rw [mul_right_comm B]
        exact le_add_of_nonneg_left (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((summ.sum_le_tsum D (fun i _ => nn i)).trans (by linarith)) vp

theorem largeSum
    (count : ∀ Y l h : ℕ, 0 < h →
      (((admissible Y l).filter fun z => commonDivisor z = h).card:ℝ) ≤ 4096*(Y:ℝ)^4/(h:ℝ)^3)
    (size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ z ∈ admissible (2^s) (Nat.log 2 s),
      2^s ≤ (commonDivisor z)^10 →
      weight z * (s:ℝ)^7 ≤ C * (commonDivisor z:ℝ) * (commonDivisor z:ℝ) ^ (1/2:ℝ)) :
    LargeDivisors := by
  obtain ⟨C,hc,sizes⟩ := size
  refine ⟨4096*C,by positivity,?_⟩
  filter_upwards [sizes,eventually_ge_atTop 1] with s sz hs
  intro h hp lg
  have hi : ((groupAt s h).card:ℝ) ≤ 4096*((2:ℝ)^s)^4/(h:ℝ)^3 := by
    simpa only [groupAt,Nat.cast_pow,Nat.cast_ofNat] using count (2^s) (Nat.log 2 s) h hp
  have ep : (0:ℝ) < s := by exact_mod_cast hs
  have hh : (0:ℝ) < h := by exact_mod_cast hp
  have eq : (h:ℝ)^(-(3/2):ℝ) = (h:ℝ)^(1/2:ℝ)/(h:ℝ)^2 := by
    rw [show -(3/2:ℝ) = 1/2-(2:ℕ) by norm_num,Real.rpow_sub_natCast hh.ne']
  calc
    _ ≤ ∑ _ ∈ groupAt s h, C*h*(h:ℝ)^(1/2:ℝ)/(s:ℝ)^7 := by
      apply sum_le_sum
      intro z hz
      obtain ⟨mem,e⟩ := mem_filter.mp hz
      apply (le_div_iff₀ (by positivity)).mpr
      rw [← e]
      exact sz z mem (by rwa [e])
    _ ≤ (4096*((2:ℝ)^s)^4/(h:ℝ)^3) * (C*h*(h:ℝ)^(1/2:ℝ)/(s:ℝ)^7) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hi (by positivity)
    _ = _ := by
      rw [eq,volume]
      field_simp

end Young.Sieve
