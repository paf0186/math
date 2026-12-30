import TeravainenBridge.Majorant
import TeravainenBridge.Classification

/-! The moment bounds used at (6.27) of arXiv:2610.03707v2,
with a larger absolute logarithmic exponent. -/

open Filter Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

theorem window_size {X e : Real} {I : Finset Int} (h : Window e X I) (he : 0 < e)
    (hx : 81 <= X) :
    (I.card : Real) <= 2^20 * 3 * X /\
    forall n, n IN I -> n.toNat <= I.card ^ 2 := by
  have h1 : 1 <= X := by linarith
  have xp : 0 < X := by linarith
  have h0 := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : 1-e <= 1)
  rw [Real.rpow_one] at h0
  refine And.intro (h.upper.trans (h0.trans (by linarith))) ?_
  intro n hn
  have hn' := h.inside n hn
  have hnn : (n.toNat : Real) = n := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 <= n by exact_mod_cast xp.le.trans hn'.1)
  have hc : 3 <= X ^ (1/4 : Real) := by
    have h81 : (81 : Real) ^ (1/4 : Real) = 3 := by
      rw [show (81:Real) = 3^4 by norm_num, <- Real.rpow_natCast_mul (by norm_num : (0:Real) <= 3)]
      norm_num
    exact h81.ge.trans (Real.rpow_le_rpow (by norm_num) hx (by norm_num))
  have hu : (n.toNat : Real) <= (I.card : Real) ^ 2 := by
    calc
      _ <= 3 * X := hnn.le.trans hn'.2
      _ <= X ^ (1/4 : Real) * X := by gcongr
      _ = X ^ (1/4 + 1 : Real) := (Real.rpow_add_one xp.ne' _).symm
      _ <= X ^ ((5/8 + e) * (2 : Nat)) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by push_cast; linarith)
      _ = (X ^ (5/8 + e)) ^ 2 := Real.rpow_mul_natCast xp.le _ _
      _ <= _ := by have := h.lower; gcongr
  exact_mod_cast hu

theorem log_cost (a c d : Nat) {X Z : Real} (hl : 2 <= Real.log X)
    (hz : 1 <= Z) (h : 1 + Real.log Z <= Real.log X ^ 2) :
    (1 + Real.log Z) ^ a * (2^c * (1 + Real.log Z)^d) <=
      Real.log X ^ (2*a + (c + 2*d)) := by
  have hp : 0 <= 1 + Real.log Z := by linarith [Real.log_nonneg hz]
  rw [pow_add, pow_add, pow_mul, pow_mul]
  gcongr

private theorem log_mono {t : Real} {a b : Nat} (h : 1 <= t) (hab : a <= b) :
    t ^ a <= t ^ b := by gcongr

theorem costs :
    exists C : Nat, large X, forall R, Real.log X^C <= R ->
      let Z := 2^20 * 3 * X
      let K := 1 + Real.log Z
      1 <= R /\ 1 <= Z /\ K ^ 80 * K ^ (2^80 : Nat) <= R /\
        K ^ 80 * (2^81 * K ^ (2^160 : Nat)) <= R := by
  let a := 2*80 + (0 + 2*(2^80))
  let b := 2*80 + (81 + 2*(2^160))
  refine Exists.intro (max a b) ?_
  filter_upwards [log_large 1000, eventually_ge_atTop 1] with X hl hx
  intro R hr
  let Z := 2^20 * 3 * X
  have hz : 1 <= Z := by unfold Z; linarith
  have ht : 2 <= Real.log X := by linarith
  have hk : 1 + Real.log Z <= Real.log X ^ 2 := by
    have h0 : 0 < X := by linarith
    unfold Z
    rw [Real.log_mul (by norm_num) h0.ne', Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast
    nlinarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0:Real) < 3)]
  have hn : 1 <= Real.log X := by linarith
  have ha : Real.log X ^ a <= R := (log_mono hn (le_max_left a b)).trans hr
  have hb : Real.log X ^ b <= R := (log_mono hn (le_max_right a b)).trans hr
  have hr' : 1 <= R := by
    rw [<- pow_zero (Real.log X)]
    exact (log_mono hn (Nat.zero_le (max a b))).trans hr
  have hp := log_cost 80 0 (2^80) ht hz hk
  rw [pow_zero, one_mul] at hp
  exact And.intro hr' (And.intro hz (And.intro (hp.trans ha)
    ((log_cost 80 81 (2^160) ht hz hk).trans hb)))

theorem moments {e : Real} (he : 0 < e) : ProductMoments e := by
  cases costs with | intro C h =>
  refine Exists.intro C ?_
  filter_upwards [h, eventually_ge_atTop 81] with X hc hx
  intro R hr I hi m b _ hy
  let Z := 2^20 * 3 * X
  have hc' := hc R hr
  have hR := hc'.1
  have hz : 1 <= Z := hc'.2.1
  have hpre : (1 + Real.log Z) ^ 80 * (1 + Real.log Z) ^ (2^80 : Nat) <= R := hc'.2.2.1
  refine Blocks.Moments.mk ?_ ?_ ?_
  next =>
    intro S Y
    exact (b.prefix S hz rfl hy (by decide : 0 < 2) (by decide) Y).trans
      (mul_le_mul_of_nonneg_right hpre (by positivity))
  next =>
    intro S Y
    exact (b.prefix S hz rfl hy (by decide : 0 < 4) (by decide) Y).trans
      (mul_le_mul_of_nonneg_right (hpre.trans (by nlinarith)) (by positivity))
  next =>
    cases hi.shape with | intro y hi' =>
    cases hi' with | intro z hi' =>
    subst I
    have hs := window_size hi he hx
    have ht := short_divisors 80 y z hz hs.1 hs.2
    have hk : 0 <= 1 + Real.log Z := by linarith [Real.log_nonneg hz]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc'.2.2.2
      (Nat.cast_nonneg (interval y z).card))
    rw [mul_left_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' := hi.inside n hn
    have hp : 0 < n.toNat := by simp only [interval, mem_Ioc] at hn; omega
    have hnn : (n.toNat : Real) = n := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hN : (n.toNat : Real) <= Z := by unfold Z; linarith [hn'.2]
    exact b.power_bound univ hz hp hN (by decide)

theorem classification {e : Real} (he : 0 < e) : Classification e := classify (moments he)

theorem expansion_at {e : Real} (he : 0 < e) : HeathBrown e := heathBrown (classification he)

end Teravainen.Identity
