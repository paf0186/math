import Young.Box
import ButsonTowers.ShortIntervalLogGrowth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset Filter ButsonTowers.ShortIntervalBound
namespace Young

/-- Siegel-Walfisz for moduli `q = 2^m` on the dyadic intervals `[2^j, 2^(j+1))`:
for each `A` there is `K` such that, whenever `q ≤ (log 2^j)^A` and `(a,q) = 1`,
the number of primes `p ≡ a (mod q)` in `[2^j, 2^(j+1))` differs from
`(∫_{2^j}^{2^(j+1)} dt / log t) / φ(q)` by at most `K 2^j / (log 2^j)^A`.
This is the difference of the classical statement
`π(x;q,a) = li(x)/φ(q) + O_A(x/(log x)^A)` at the endpoints of the interval. -/
def SiegelWalfisz : Prop :=
  ∀ A : ℕ, ∃ K : ℝ, ∀ j m a : ℕ, a.Coprime (2^m) →
    (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ A →
    |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A

/-- Primes in `[2^j, 2^(j+1))` congruent to one modulo `2^(k+1)`. -/
def dyadicPrimes (j k : ℕ) : Finset ℕ :=
  (Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ 1 [MOD 2^(k+1)]

theorem harmonic_doubling {J : ℕ} (hJ : 1 ≤ J) (R : ℕ) :
    (R:ℝ)/2 ≤ ∑ j ∈ Ico J (J*2^R), 1/((j:ℝ)+1) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have h₁ : J ≤ J*2^R := Nat.le_mul_of_pos_right _ (by positivity)
    have h₂ : J*2^R ≤ J*2^(R+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [← sum_Ico_consecutive _ h₁ h₂]
    have lo : (J*2^R : ℕ) • (1/((J*2^(R+1) : ℕ):ℝ)) ≤ ∑ j ∈ Ico (J*2^R) (J*2^(R+1)), 1/((j:ℝ)+1) := by
      have := card_nsmul_le_sum (Ico (J*2^R) (J*2^(R+1))) (fun j => 1/((j:ℝ)+1))
        (1/((J*2^(R+1) : ℕ):ℝ)) (by
          intro j hj
          rw [mem_Ico] at hj
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast hj.2)
      simpa [Nat.card_Ico, pow_succ, show J*(2^R*2) - J*2^R = J*2^R by ring_nf; omega] using this
    have half : (J*2^R : ℕ) • (1/((J*2^(R+1) : ℕ):ℝ)) = 1/2 := by
      rw [nsmul_eq_mul]; push_cast
      have : (0:ℝ) < J := by exact_mod_cast hJ
      field_simp; ring
    push_cast at ih ⊢
    linarith

theorem integral_inv_log_ge (j : ℕ) (hj : 1 ≤ j) :
    (2:ℝ)^j / Real.log ((2:ℝ)^(j+1)) ≤ ∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t := by
  have V2 : (2:ℝ) ≤ 2^j := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
  have le : (2:ℝ)^j ≤ 2^(j+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have logpos : ∀ t ∈ Set.Icc ((2:ℝ)^j) (2^(j+1)), 0 < Real.log t := fun t ht =>
    Real.log_pos (by linarith [ht.1])
  have cont : ContinuousOn (fun t => 1 / Real.log t) (Set.uIcc ((2:ℝ)^j) (2^(j+1))) := by
    rw [Set.uIcc_of_le le]
    exact continuousOn_const.div (Real.continuousOn_log.mono fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [ht.1]) fun t ht => (logpos t ht).ne'
  have mono := intervalIntegral.integral_mono_on le intervalIntegrable_const cont.intervalIntegrable
    (f := fun _ => 1 / Real.log ((2:ℝ)^(j+1))) (μ := MeasureTheory.volume) (fun t ht => by
      apply one_div_le_one_div_of_le (logpos t ht)
      exact Real.log_le_log (by linarith [ht.1]) ht.2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at mono
  convert mono using 1
  rw [pow_succ]; ring


theorem dyadicCount {K : ℝ}
    (hK : ∀ j m a : ℕ, a.Coprime (2^m) → (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ 3 →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ 3)
    {j k : ℕ} (hj : 16*(|K|+1)*(2:ℝ)^k ≤ j)
    (r : ℕ) (hr : r.Coprime (2^(k+1))) :
    (2:ℝ)^j/(2*2^k*((j:ℝ)+1)) ≤
      (((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ r [MOD 2^(k+1)]).card : ℝ) := by
  set T : ℝ := 2^k
  set V : ℝ := 2^j
  have T1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hK0 := abs_nonneg K
  have j16 : (16:ℝ) ≤ j := by nlinarith
  have j1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  have V0 : 0 < V := by positivity
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have hL : Real.log V = j * Real.log 2 := Real.log_pow _ _
  have hL' : Real.log ((2:ℝ)^(j+1)) = (j+1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  set L := Real.log V
  have Lj : (j:ℝ)/2 ≤ L := by rw [hL]; nlinarith
  have mod : (2:ℝ)^(k+1) ≤ L^3 := by
    have : (2:ℝ)^(k+1) ≤ L := by rw [pow_succ]; nlinarith
    have h1 : 1 ≤ L*L := by nlinarith
    have : L ≤ L*(L*L) := by nlinarith
    calc (2:ℝ)^(k+1) ≤ L := by assumption
      _ ≤ L*(L*L) := this
      _ = L^3 := by ring
  have tot : (Nat.totient (2^(k+1)) : ℝ) = T := by
    rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]; simp [T]
  have h := hK j (k+1) r hr mod
  rw [tot] at h
  set N : ℝ := (((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ r [MOD 2^(k+1)]).card : ℝ)
  set I := ∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t
  have hI := integral_inv_log_ge j j1
  rw [hL'] at hI
  change V/((j+1)*Real.log 2) ≤ I at hI
  change |N - I/T| ≤ K*V/L^3 at h
  have main : V/(T*(j+1)) ≤ I/T := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : V/((j+1)*Real.log 2) * T ≤ I * T := mul_le_mul_of_nonneg_right hI (by positivity)
    have e : V/((j+1)*Real.log 2) * T * Real.log 2 = V*T/(j+1) := by field_simp
    have e2 : V * T / (j+1) * (j+1) = V*T := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right this (le_of_lt (by linarith : (0:ℝ) < Real.log 2)),
      mul_pos V0 (by positivity : (0:ℝ) < T)]
  have err : K*V/L^3 ≤ V/(2*T*(j+1)) := by
    have L0 : 0 < L := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have Kle : K ≤ |K| := le_abs_self K
    have L3 : (j:ℝ)^3/8 ≤ L^3 := by
      have := pow_le_pow_left₀ (by positivity) Lj 3
      linarith [show ((j:ℝ)/2)^3 = (j:ℝ)^3/8 by ring]
    have jj : 32*(|K|)*T*j ≤ (j:ℝ)^3/8 := by
      have : 256*(|K|+1)*T ≤ (j:ℝ)^2 := by nlinarith
      nlinarith
    have T0 : 0 ≤ 2*T*((j:ℝ)+1) := by positivity
    have a1 : K*(2*T*(j+1)) ≤ (|K|)*(2*T*(j+1)) := mul_le_mul_of_nonneg_right Kle T0
    have a2 : (|K|)*(2*T*(j+1)) ≤ 32*(|K|)*T*j := by nlinarith [mul_nonneg hK0 (by positivity : (0:ℝ) ≤ T)]
    have : K*(2*T*(j+1)) ≤ L^3 := by linarith
    nlinarith
  have Nlo : V/(2*T*(j+1)) ≤ N := by
    have := (abs_le.mp h).1
    have e : V/(T*(j+1)) - V/(2*T*(j+1)) = V/(2*T*(j+1)) := by field_simp; ring
    linarith
  exact Nlo

def DyadicCounts (K : ℝ) (D : ℕ) : Prop :=
  ∀ {j k : ℕ}, 16*(|K|+1)*(2:ℝ)^k ≤ j → ∀ r : ℕ, r.Coprime (2^(k+1)) →
    (2:ℝ)^j/(2*2^(k+D)*((j:ℝ)+1)) ≤
      (((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ r [MOD 2^(k+1)]).card : ℝ)

theorem counts_of_sw (sw : SiegelWalfisz) : ∃ K : ℝ, DyadicCounts K 0 := by
  obtain ⟨K,hK⟩ := sw 3
  exact ⟨K,fun h r hr => dyadicCount hK h r hr⟩

theorem recip_of_count {K : ℝ} {D : ℕ} (count : DyadicCounts K D)
    {j k : ℕ} (hj : 16*(|K|+1)*(2:ℝ)^k ≤ j) :
    1/(4*(2:ℝ)^(k+D)*((j:ℝ)+1)) ≤ recip (dyadicPrimes j k) := by
  set T : ℝ := 2^(k+D)
  set V : ℝ := 2^j
  set N : ℝ := ((dyadicPrimes j k).card : ℝ)
  have V0 : 0 < V := by positivity
  have Nlo : V/(2*T*(j+1)) ≤ N :=
    count hj 1 (Nat.coprime_one_left _)
  have hrec : N/(2*V) ≤ recip (dyadicPrimes j k) := by
    unfold recip
    have := card_nsmul_le_sum (dyadicPrimes j k) (fun p => 1/(p:ℝ)) (1/(2*V)) (by
      intro p hp
      simp only [dyadicPrimes, mem_filter, mem_Ico] at hp
      have p0 : (0:ℝ) < p := by exact_mod_cast hp.2.1.pos
      apply one_div_le_one_div_of_le p0
      have : (p:ℝ) < (2^(j+1) : ℕ) := by exact_mod_cast hp.1.2
      push_cast at this; rw [pow_succ] at this; linarith)
    rw [nsmul_eq_mul] at this
    simpa [N, div_eq_mul_one_div N] using this
  calc 1/(4*T*((j:ℝ)+1)) = V/(2*T*(j+1))/(2*V) := by field_simp; ring
    _ ≤ N/(2*V) := by gcongr
    _ ≤ _ := hrec


theorem dyadicPrimes_recip {K : ℝ}
    (hK : ∀ j m a : ℕ, a.Coprime (2^m) → (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ 3 →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ 3)
    {j k : ℕ} (hj : 16*(|K|+1)*(2:ℝ)^k ≤ j) :
    1/(4*(2:ℝ)^k*((j:ℝ)+1)) ≤ recip (dyadicPrimes j k) := by
  exact recip_of_count (D := 0) (K := K) (fun h r hr => dyadicCount hK h r hr) hj

theorem log_pow_le_sqrt (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ u : ℝ in atTop, B*(4*Real.log u)^8 ≤ √u ∧ 1 ≤ Real.log u := by
  have o := (isLittleO_log_rpow_rpow_atTop (8:ℝ) (by norm_num : (0:ℝ) < 1/2)).bound
    (by positivity : (0:ℝ) < 1/(B*4^8+1))
  filter_upwards [o, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with u hu hl hu0
  refine ⟨?_, hl⟩
  have l0 : 0 ≤ Real.log u := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← Real.sqrt_eq_rpow] at hu
  have s0 : 0 ≤ √u := Real.sqrt_nonneg u
  have : B*4^8*(1/(B*4^8+1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; linarith
  calc B*(4*Real.log u)^8 = B*4^8*Real.log u^8 := by ring
    _ ≤ B*4^8*(1/(B*4^8+1)*√u) := by gcongr
    _ = B*4^8*(1/(B*4^8+1))*√u := by ring
    _ ≤ 1*√u := by gcongr
    _ = √u := one_mul _

theorem gap_exp_le_sqrt_log (C : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, B * (2:ℝ)^(8*2^(C*3^logStar x)) ≤ √(Real.log x) := by
  filter_upwards [eventually_gap_pow_le_iterated_log C 1 3,
    Real.tendsto_log_atTop.eventually (log_pow_le_sqrt B hB), eventually_gt_atTop 1]
    with x hT hu hx
  obtain ⟨hu, hl⟩ := hu
  set k := C*3^logStar x
  set u := Real.log x
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l20 : 0 < Real.log 2 := by linarith
  have u1 : 1 < u := by
    have := Real.add_one_le_exp (1:ℝ)
    have := (Real.le_log_iff_exp_le (Real.log_pos hx)).mp hl
    linarith
  set L1 := Real.logb 2 x
  have hL1 : L1 = u / Real.log 2 := rfl
  have L1u : u ≤ L1 := by rw [hL1, le_div_iff₀ l20]; nlinarith
  set L2 := Real.logb 2 L1
  have L2pos : 0 < L2 := Real.logb_pos (by norm_num) (by linarith)
  have L2le : L2 ≤ 4*Real.log u := by
    have e : Real.log L1 = Real.log u - Real.log (Real.log 2) := by
      rw [hL1, Real.log_div (by linarith) l20.ne']
    have ll : -1 ≤ Real.log (Real.log 2) := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) (by linarith : (1/2:ℝ) ≤ Real.log 2)
      rw [one_div, Real.log_inv] at this
      linarith
    have lL1 : 0 ≤ Real.log L1 := Real.log_nonneg (by linarith)
    change Real.log L1 / Real.log 2 ≤ _
    rw [div_le_iff₀ l20]
    nlinarith
  have hT' : (2:ℝ)^k ≤ Real.logb 2 L2 := by
    simpa [Function.iterate_succ, L2, L1] using hT
  have step : (2:ℝ)^(2^k) ≤ L2 := by
    have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hT'
    rw [Real.rpow_logb (by norm_num) (by norm_num) L2pos] at this
    calc (2:ℝ)^(2^k) = (2:ℝ)^(((2^k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ = (2:ℝ)^((2:ℝ)^k) := by push_cast; rfl
      _ ≤ L2 := this
  calc B * (2:ℝ)^(8*2^k) = B * ((2:ℝ)^(2^k))^8 := by rw [← pow_mul, mul_comm 8]
    _ ≤ B * (4*Real.log u)^8 := by gcongr; exact step.trans L2le
    _ ≤ √u := hu


theorem reciprocal_of_gap {base : ℕ} (basePos : 0 < base)
    (gap : ∀ C : ℕ, ∀ B : ℝ, 0 ≤ B →
      ∀ᶠ x : ℝ in atTop, B * (2:ℝ)^(8*2^(C*base^logStar x)) ≤ √(Real.log x))
    {K : ℝ} {D : ℕ} (count : DyadicCounts K D) (C : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P,
      p.Prime ∧ Odd p ∧ 2*2^(C*base^logStar (x:ℝ)) ∣ p-1 ∧
      Real.exp (10*√(Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ) := by
  set B : ℝ := 210*(|K|+1)
  have hK0 := abs_nonneg K
  have ev := (gap (C+D) B (by positivity)).and
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ev] with x hx
  obtain ⟨hB, hl⟩ := hx
  set k := C*base^logStar (x:ℝ)
  set s := √(Real.log x)
  set R := 8*2^(k+D)
  set E : ℝ := (2:ℝ)^R
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have s1 : 1 ≤ s := Real.one_le_sqrt.mpr hl
  have ss : s^2 = Real.log x := Real.sq_sqrt (by linarith)
  have x0 : (0:ℝ) < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · simp [h] at hl; norm_num at hl
    · exact_mod_cast h
  have kE : (2:ℝ)^k ≤ E := pow_le_pow_right₀ (by norm_num)
    (by have := Nat.lt_two_pow_self (n := k+D); omega)
  have E1 : 1 ≤ E := one_le_pow₀ (by norm_num)
  have kD : k+D ≤ (C+D)*base^logStar (x:ℝ) := by
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right D (by positivity)) _
  have BE : 210*(|K|+1)*E ≤ s := by
    apply le_trans _ hB
    unfold E R
    gcongr <;> norm_num
  have E210 : 210*E ≤ s := by nlinarith
  set J := ⌈20*s⌉₊
  have J1 : 20*s ≤ J := Nat.le_ceil _
  have J2 : (J:ℝ) < 20*s + 1 := Nat.ceil_lt_add_one (by positivity)
  have J0 : 1 ≤ J := by exact_mod_cast (show (1:ℝ) ≤ J by linarith)
  refine ⟨(Ico J (J*2^R)).biUnion fun j => dyadicPrimes j k, ?_, ?_⟩
  · have disj : (↑(Ico J (J*2^R)) : Set ℕ).PairwiseDisjoint fun j => dyadicPrimes j k := by
      intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro p hi hj
      simp only [dyadicPrimes, mem_filter, mem_Ico] at hi hj
      rcases lt_or_gt_of_ne hij with h | h
      · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show i+1 ≤ j by omega)
        omega
      · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j+1 ≤ i by omega)
        omega
    have hsum : recip ((Ico J (J*2^R)).biUnion fun j => dyadicPrimes j k) =
        ∑ j ∈ Ico J (J*2^R), recip (dyadicPrimes j k) := by
      unfold recip; rw [sum_biUnion disj]
    rw [hsum]
    have each : ∀ j ∈ Ico J (J*2^R),
        1/(4*(2:ℝ)^(k+D)) * (1/((j:ℝ)+1)) ≤ recip (dyadicPrimes j k) := by
      intro j hj
      have jJ : (J:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
      have : 16*(|K|+1)*(2:ℝ)^k ≤ j := by nlinarith
      have := recip_of_count count this
      rw [one_div_mul_one_div]; exact this
    have harm := harmonic_doubling J0 R
    have := sum_le_sum each
    rw [← mul_sum] at this
    have T0 : (0:ℝ) < 4*(2:ℝ)^(k+D) := by positivity
    have : 1/(4*(2:ℝ)^(k+D)) * ((R:ℝ)/2) = 1 := by
      simp only [R]; push_cast; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left harm (by positivity : (0:ℝ) ≤ 1/(4*(2:ℝ)^(k+D)))]
  · intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    simp only [dyadicPrimes, mem_filter, mem_Ico] at hp
    obtain ⟨⟨lo, hi⟩, pr, hmod⟩ := hp
    rw [mem_Ico] at hj
    refine ⟨pr, ?_, ?_, ?_, ?_⟩
    · have := hmod.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero k))
      exact Nat.odd_iff.mpr this
    · have := (Nat.modEq_iff_dvd' pr.one_le).mp hmod.symm
      rwa [pow_succ, mul_comm] at this
    · have e : (2:ℝ)^J = Real.exp (J*Real.log 2) := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      have : Real.exp (10*s) ≤ (2:ℝ)^J := by
        rw [e]; apply Real.exp_le_exp.mpr; nlinarith
      calc Real.exp (10*s) ≤ (2:ℝ)^J := this
        _ ≤ (2:ℝ)^j := pow_le_pow_right₀ (by norm_num) hj.1
        _ ≤ p := by exact_mod_cast lo
    · have up : (p:ℝ) ≤ (2:ℝ)^(J*2^R) := by
        have : p ≤ 2^(J*2^R) :=
          hi.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact_mod_cast this
      have e : (2:ℝ)^(J*2^R) = Real.exp (J*E*Real.log 2) := by
        rw [← Real.exp_log (by positivity : (0:ℝ) < (2:ℝ)^(J*2^R)), Real.log_pow]
        simp only [E]; push_cast; ring_nf
      have JE : J*E ≤ Real.log x / 10 := by
        have : (J:ℝ)*E ≤ 21*s*(s/210) := by
          apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        nlinarith
      show (p:ℝ) ≤ (x:ℝ)^(1/10:ℝ)
      rw [Real.rpow_def_of_pos x0]
      calc (p:ℝ) ≤ _ := up
        _ = _ := e
        _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_pos (by positivity : (0:ℝ) < J) (by positivity : (0:ℝ) < E)])

theorem reciprocal_of_counts {K : ℝ} {D : ℕ} (count : DyadicCounts K D) (C : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P,
      p.Prime ∧ Odd p ∧ 2*2^(C*3^logStar (x:ℝ)) ∣ p-1 ∧
      Real.exp (10*√(Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ) := by
  exact reciprocal_of_gap (base := 3) (by decide) gap_exp_le_sqrt_log count C

/-- The reciprocal prime sum of Section 7: under Siegel-Walfisz, for every
`C` and all large `x` there are primes `p ≡ 1 (mod 2^(k+1))`, `k = C*3^(log* x)`,
in `[exp(10 √(log x)), x^(1/10)]` whose reciprocals sum to at least one. -/
theorem reciprocal_primes (sw : SiegelWalfisz) (C : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P,
      p.Prime ∧ Odd p ∧ 2*2^(C*3^logStar (x:ℝ)) ∣ p-1 ∧
      Real.exp (10*√(Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ) := by
  obtain ⟨K,count⟩ := counts_of_sw sw
  exact reciprocal_of_counts count C

end Young
