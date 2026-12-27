import Young.LineRegular
import Young.LineScale
import Young.SieveRoots
import Young.SieveEndpoint

open Finset Filter ButsonTowers.ShortIntervalLengths
namespace Young.Sieve

theorem line_log {s j : ℕ} (hs : 1000 ≤ s) (jl : s^2/2 ≤ j) :
    5 ≤ (2:ℕ)^(j/64) ∧ (2:ℕ)^(j/64) < 2^j ∧
    (s:ℝ)^2/1000 ≤ Real.log ((2^(j/64) : ℕ) : ℝ)/3 := by
  have big : 1000000 ≤ s^2 := by nlinarith
  refine ⟨le_trans (by decide : 5 ≤ (2:ℕ)^3) (Nat.pow_le_pow_right (by decide) (by omega)),
    pow_lt_pow_right₀ (by norm_num) (by omega),?_⟩
  have h : (s:ℝ)^2 ≤ 150*(↑(j/64 : ℕ) : ℝ) := by
    exact_mod_cast (show s^2 ≤ 150*(j/64) by omega)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (j/64)]

theorem largePrimeBound : UniformBound LargePrimeBound := by
  refine ⟨8*1000^2,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop 1000] with s hs
  intro j jl _ z hz
  let l := Nat.log 2 s
  let n := (2:ℕ)^(j/64)
  let M := 2^j/step l z + 1
  let K := exceptionProduct z
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have g := G_pos K
  change ((primePairs (2^j) l z).card : ℝ) ≤
    8*1000^2*2^j/(2^s*(s:ℝ)^5)*((commonDivisor z:ℝ)*G K)
  by_cases somePair : (primePairs (2^j) l z).Nonempty
  · obtain ⟨a,b,ab,card⟩ := primePairs_line hz somePair
    obtain ⟨room,size⟩ := line_scale hs jl hz
    obtain ⟨hn,small,hlog⟩ := line_log hs jl
    let U := line a b (step l z) (step l z.swap) (2^j/step l z)
    have sub : U ⊆ range M := by
      intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp ht).1).2)
    obtain ⟨ma,mb⟩ := mem_product.mp (mem_filter.mp ab).1
    have al : n < a := small.trans_le (mem_Icc.mp (mem_filter.mp ma).1).1
    have bl : n < b := small.trans_le (mem_Icc.mp (mem_filter.mp mb).1).1
    have bound : (U.card:ℝ)*(Real.log n/3)^2 ≤ 4*M*G K := by
      apply affine_pair (a := a) (b := b) (A := step l z) (B := step l z.swap)
        hn (exceptionProduct_pos hz) room _ U sub
      · intro t ht
        obtain ⟨_,pa,pb⟩ := mem_filter.mp ht
        exact ⟨pa,al.trans_le (Nat.le_add_right _ _),pb,bl.trans_le (Nat.le_add_right _ _)⟩
      · intro p hp nd
        exact line_regular ab (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2 nd
    have m : (M:ℝ)*(2^s*s) ≤ 2*2^j*(commonDivisor z:ℝ) := by exact_mod_cast size
    apply le_trans (Nat.cast_le.mpr card)
    calc
      (U.card:ℝ) = U.card*((s:ℝ)^2/1000)^2 * (2^s*s) * 1000^2 / (2^s*(s:ℝ)^5) := by
        field_simp
      _ ≤ 4*M*G K * (2^s*s) * 1000^2 / (2^s*(s:ℝ)^5) := by
        have t : (U.card:ℝ)*((s:ℝ)^2/1000)^2 ≤ 4*M*G K := by
          apply le_trans _ bound
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 2) (by positivity)
        gcongr
      _ = 4*G K*((M:ℝ)*(2^s*s))*1000^2 / (2^s*(s:ℝ)^5) := by ring
      _ ≤ 4*G K*(2*2^j*(commonDivisor z:ℝ))*1000^2 / (2^s*(s:ℝ)^5) := by gcongr
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp somePair,card_empty,Nat.cast_zero]
    positivity

theorem density_of_weighted {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz) (weighted : WeightedSieves) : PositiveDensity :=
  density_of_weighted_sieves smooth linear sw largePrimeBound weighted

end Young.Sieve
