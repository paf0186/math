import Young.Bridge
import Young.Reduction
import ButsonTowers.ShortIntervalOrders

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young

theorem widths_of_smooth {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℕ, WidthsThrough x (C*3^logStar x) := by
  obtain ⟨C,hc⟩ := packet_widths_from_smooth packetAt_product packetAt_insert
    (threeSmooth_of_primeSmooth (primeSmooth_of_logSmooth smooth))
  refine ⟨C, ?_⟩
  intro x m hm mx
  obtain ⟨a,q,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have le : q ≤ m := by
    rw [eq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨w,hw,p⟩ := hc x (by positivity) q (by simp; omega) odd
  have wp : 1 ≤ w := by obtain ⟨v,_,rfl,_⟩ := p; omega
  let rules : Rules PacketAt := ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩
  have full : PacketAt w m := eq.symm ▸ length_double rules wp p a
  obtain ⟨v,pos,rfl,s,col⟩ := full
  exact ⟨v,by omega,certificateWidth s col⟩

/-- Young's two density bounds using Kolpakov's three-summand recursion. -/
theorem density_of_smooth {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (pair : PairConstruction)
    (prime : ∀ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, PrimeData c x (C*3^logStar x)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀,
      δ*x ≤ (oddOrders x).card ∧ δ*x ≤ (orders x).card := by
  obtain ⟨C,widths⟩ := widths_of_smooth smooth
  obtain ⟨c,hc,x₀,hx⟩ := prime C
  exact density_of_primeData pair ⟨c,hc,x₀,fun x h => ⟨_,widths x,hx x h⟩⟩
end Young
