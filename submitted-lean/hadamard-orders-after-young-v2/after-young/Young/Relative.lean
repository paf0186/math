import Young.LargePrime
import Young.DyadicPrimes

open Finset ButsonTowers.ShortIntervalLengths
namespace Young

def RelativeCounts : Prop :=
  ∃ K : ℝ, ∀ j m a : ℕ, a.Coprime (2^m) →
    (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ 3 →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ 3

theorem counts_of_relative (h : RelativeCounts) : ∃ K : ℝ, DyadicCounts K 1 := by
  obtain ⟨C,hC⟩ := h
  refine ⟨|C|+690,?_⟩
  intro j k hj r hr
  rw [abs_of_nonneg (by positivity : 0 ≤ |C|+690)] at hj
  let T : ℝ := 2^k
  let V : ℝ := 2^j
  let L := Real.log V
  have tp : 1 ≤ T := one_le_pow₀ (by norm_num)
  have vp : 0 < V := by unfold V; positivity
  have c0 := abs_nonneg C
  change 16*(|C|+690+1)*T ≤ j at hj
  have jbig : (690:ℝ) ≤ j := by nlinarith
  have jnat : 690 ≤ j := by exact_mod_cast jbig
  have lp : (j:ℝ)/2 ≤ L := by
    unfold L V
    rw [Real.log_pow]
    nlinarith [Real.log_two_gt_d9]
  have l1 : 1 ≤ L := by linarith
  have mod : (2:ℝ)^(k+1) ≤ L^3 := by
    rw [pow_succ]
    exact le_trans (by change T*2 ≤ L; nlinarith) (le_self_pow₀ l1 (by decide))
  have count := hC j (k+1) r hr mod
  have tot : (Nat.totient (2^(k+1)) : ℝ) = T := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
    simp [T]
  rw [tot] at count
  let P : ℝ := ((Ico (2^j) (2^(j+1))).filter Nat.Prime).card
  let N : ℝ := ((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ r [MOD 2^(k+1)]).card
  have main : V/(2*T*(j+1)) ≤ P/T := by
    have base : 0.66*V ≤ ((j:ℝ)+1)*P := Dyadic.count_Ico jnat
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right base (by positivity : 0 ≤ T),
      mul_pos vp (by positivity : 0 < T)]
  have err : C*V/L^3 ≤ V/(4*T*(j+1)) := by
    have l0 : 0 < L := by linarith
    have cube := pow_le_pow_left₀ (by positivity) lp 3
    have cj : 8*|C| *T ≤ j := by nlinarith
    have cj2 : C*(4*T*(j+1)) ≤ (j:ℝ)^2 := by
      apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      nlinarith only [mul_le_mul_of_nonneg_right cj (Nat.cast_nonneg (α := ℝ) j),
        mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ j by linarith) (by positivity : 0 ≤ |C| *T)]
    have cmp : C*(4*T*(j+1)) ≤ L^3 := by
      nlinarith only [cj2,cube,mul_le_mul_of_nonneg_right jbig (sq_nonneg (j:ℝ))]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left cmp vp.le]
  change |N-P/T| ≤ C*V/L^3 at count
  rw [pow_succ 2 k]
  change V/(2*(T*2)*(j+1)) ≤ N
  have eq : V/(2*(T*2)*(j+1)) + V/(4*T*(j+1)) = V/(2*T*(j+1)) := by
    field_simp
    ring
  linarith only [main,err,(abs_le.mp count).1,eq]

theorem Sieve.density_of_relative {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (relative : RelativeCounts) (weighted : Sieve.WeightedSieves) :
    PositiveDensity := by
  obtain ⟨_,counts⟩ := counts_of_relative relative
  exact density_of_bounds smooth linear (progression_of_counts counts)
    (Sieve.collisions_of_sieves Sieve.largePrimeBound
      (Sieve.smallPairSum (Sieve.small_of_classes (Sieve.classes_of_weighted weighted))
        Sieve.largeDivisors)) (reciprocal_of_counts counts)

end Young
