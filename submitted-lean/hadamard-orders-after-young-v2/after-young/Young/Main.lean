import Young.Reciprocals
import Young.Normalized

open Finset Filter ButsonTowers.ShortIntervalLengths
namespace Young
theorem progression_of_counts {K : ℝ} {D : ℕ} (counts : DyadicCounts K D) : UniformBound ProgressionBound := by
  refine ⟨1/(6*2^D),by positivity,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (64*(|K|+1))),eventually_ge_atTop 2] with s hs hs2
  intro j jl ju r _ odd
  let k := Nat.log 2 s
  have sp : 0 < s := by omega
  have sk : 2^k ≤ s := Nat.pow_log_le_self 2 sp.ne'
  have skr : (2:ℝ)^k ≤ s := by exact_mod_cast sk
  have jlo : (s:ℝ)^2 ≤ 2*j + 1 := by exact_mod_cast (show s^2 ≤ 2*j+1 by omega)
  have jhi : (j:ℝ) ≤ 2*(s:ℝ)^2 := by exact_mod_cast ju
  have s2 : (2:ℝ) ≤ s := by exact_mod_cast hs2
  have hj : 16*(|K|+1)*(2:ℝ)^k ≤ j := by
    have aux := mul_le_mul_of_nonneg_right hs (by positivity : (0:ℝ) ≤ s)
    nlinarith [mul_le_mul_of_nonneg_left skr (by positivity : 0 ≤ |K|+1)]
  have hr := (Nat.coprime_two_right.mpr odd).pow_right (k+1)
  have count := counts hj r hr
  rw [show 2*2^(Nat.log 2 s) = 2^(k+1) by rw [pow_succ,mul_comm]]
  unfold progress
  rw [show 2*2^j = 2^(j+1) by rw [pow_succ,mul_comm]]
  apply le_trans _ (le_trans count (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ (Ico_subset_Icc_self)))))
  have den : 2*(2:ℝ)^k*(j+1) ≤ 6*(s:ℝ)^3 := by
    calc
      _ ≤ 2*(s:ℝ)*(3*(s:ℝ)^2) := by gcongr; nlinarith
      _ = _ := by ring
  rw [show (1:ℝ)/(6*2^D)*2^j/(s:ℝ)^3 = 2^j/(6*(s:ℝ)^3*2^D) by ring]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [pow_add]
  convert mul_le_mul_of_nonneg_right den (by positivity : (0:ℝ) ≤ 2^D) using 1
  ring

theorem progression_of_sw (sw : SiegelWalfisz) : UniformBound ProgressionBound := by
  obtain ⟨K,count⟩ := counts_of_sw sw
  exact progression_of_counts count

theorem young_density {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz) (collision : UniformBound CollisionBound) :
    PositiveDensity :=
  density_of_bounds smooth linear (progression_of_sw sw) collision (reciprocal_primes sw)

end Young
