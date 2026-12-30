/- Source: claude-review-primes, Young/PrimesMain.lean.
   The shared count below works for both tuple and matrix witnesses. -/
import WithBV.PrimesAssembly
import WithBV.PrimesAsymp
import Young.Smooth

/-!
For the exceptional cofactors we need a dyadic bound only above
2^(5m), where 2^(10m) <= x < 2^(10m+10). In that range x <= X^3,
so the modulus chosen at x still falls within the uniform bound at X.
-/

open Finset Filter
namespace Young.PrimesReview
open scoped Classical
open Young.Results ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths

/-- The reciprocal sum over the auxiliary blocks is at least `T` when the
block range is `[J, J·2^R)` with `R = 8T·2^k` (the library's argument). -/
theorem recip_aux {K : ℝ}
    (hsw : ∀ j m a : ℕ, a.Coprime (2^m) → (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ 3 →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ 3)
    {T k J : ℕ} (J1 : 1 ≤ J) (hJ : 16*(|K|+1)*(2:ℝ)^k ≤ J) :
    (T:ℝ) ≤ recip (auxP k J (J*2^(8*T*2^k))) := by
  rw [recip_auxP]
  have each : ∀ j ∈ Ico J (J*2^(8*T*2^k)),
      1/(4*(2:ℝ)^k) * (1/((j:ℝ)+1)) ≤ recip (dyadicPrimes j k) := by
    intro j hj
    have jJ : (J:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have := dyadicPrimes_recip hsw (k := k) (j := j) (by linarith)
    rw [one_div_mul_one_div]; exact this
  have harm := harmonic_doubling J1 (8*T*2^k)
  have s := sum_le_sum each
  rw [← mul_sum] at s
  have : 1/(4*(2:ℝ)^k) * (((8*T*2^k : ℕ):ℝ)/2) = T := by
    push_cast; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left harm (by positivity : (0:ℝ) ≤ 1/(4*(2:ℝ)^k))]

def RareFailures (ok : Criterion) : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, X ≤ x → x ≤ X^3 →
    ∀ J : ℕ, 200 * Real.exp (Real.log x ^ (9/10:ℝ)) ^ 2 * 2^(Tuples.scale C x) ≤ 8 * (2:ℝ)^J →
      (((Icc X (2*X)).filter (· ∈ badSetFor ok x (Tuples.scale C x) J)).card : ℝ) ≤ ε * X

def ShiftedFor (ok : Criterion) : Prop :=
  ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
    ∃ (P : Finset ℕ) (S : ℝ), 0 < S ∧ (∀ r ∈ P, Auxiliary x (Tuples.scale C x) r) ∧
      LowCount x P S ε ∧ BadCountFor ok x (Tuples.scale C x) P S ε

set_option maxHeartbeats 4000000 in
theorem transfer {ok : Criterion} (mono : Increases ok)
    (y51 : YoungLemma51) (y52 : YoungLemma52) (sw : SiegelWalfisz)
    (bv : BVPi) (width : RareFailures ok) : ShiftedFor ok := by
  obtain ⟨C, hC⟩ := y51
  obtain ⟨K, e, Y₀, hK⟩ := y52 2 1 (by norm_num) (by norm_num)
  intro Cw ε ep
  obtain ⟨Ksw, hsw⟩ := sw 3
  obtain ⟨Kbv, hbv⟩ := bv
  set c : ℝ := |K| * 3^e / Real.log 2 with hc
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have c0 : 0 ≤ c := by positivity
  set a0 : ℝ := ε / (256 * (c * √(108*|C|) + 1))
  have a00 : 0 < a0 := by positivity
  set η : ℝ := a0^2
  have η0 : 0 < η := by positivity
  have sη : √η = a0 := Real.sqrt_sq a00.le
  have hη : 16 * c * √(108*|C|) * √η ≤ ε/16 := by
    rw [sη]
    simp only [a0]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 0 ≤ c * √(108*|C|) := by positivity
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (width Cw (η/4) (by positivity))
  set T : ℕ := ⌈48/ε⌉₊ + 1
  have T48 : 48/ε ≤ (T:ℝ) := by
    have := Nat.le_ceil (48/ε); push_cast [T]; linarith
  have T1 : (1:ℝ) ≤ T := by simp [T]
  set c5 : ℝ := 672 * √η * √c / ε
  set D : ℝ := 16*(|Ksw|+1) + 12
  set D' : ℝ := |Y₀| + 8
  set Nb : ℕ := 0
  -- facts in m
  have mt : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    ((((((eventually_ge_atTop 10).and (poly_le_exp 1 (336/ε) one_lt_two)).and
      (poly_le_exp 2 (336/ε) (show (1:ℝ) < 16 by norm_num))).and
      (poly_le_exp Nb ((21:ℝ)^Nb) (show (1:ℝ) < 8 by norm_num))).and
      ((eventually_ge_atTop ⌈16*|Kbv|/ε⌉₊).and
        (poly_le_exp 0 (2/η) (show (1:ℝ) < 8 by norm_num)))).and
      (mt.eventually (master T (D := D) (D' := D') (c₅ := c5) (by positivity) (by positivity)
        (by positivity))))
  -- facts in x
  have tx : Tendsto (fun x : ℕ => ((8*x : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' (by norm_num))
  filter_upwards [tx.eventually (eventually_gap_pow_le_iterated_log Cw 1 3),
    tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    eventually_ge_atTop (2^(10*M0)), eventually_ge_atTop (2^(10*N))]
    with x gap hPi xM xN
  -- dyadic scale of x
  set L := Nat.log 2 x
  set m := L / 10
  have x0 : x ≠ 0 := by have := Nat.one_le_two_pow (n := 10*M0); omega
  have Lge : 10*M0 ≤ L := Nat.le_log_of_pow_le (by norm_num) xM
  have mM : M0 ≤ m := by omega
  have mN : N ≤ m := by
    have : 10*N ≤ L := Nat.le_log_of_pow_le (by norm_num) xN
    omega
  obtain ⟨⟨⟨⟨⟨m10, f1⟩, f2⟩, f3⟩, ⟨f4, f5⟩⟩, f6⟩ := hM0 m mM
  have hlo : 2^(10*m) ≤ x :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_log_le_self 2 x0)
  have hhi : x < 2^(10*m+10) :=
    (Nat.lt_pow_succ_log_self (by norm_num) x).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have x2 : 2 ≤ x := le_trans (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (show 1 ≤ 10*m by omega))) hlo
  have xr0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have lx : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have lxhi : Real.log x ≤ 10*m+11 := by
    have : Real.log x < (10*m+10 : ℕ) * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log xr0 (by exact_mod_cast hhi)
    push_cast at this; nlinarith
  have lxlo : 6*(m:ℝ) ≤ Real.log x := by
    have : (10*m : ℕ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
    push_cast at this
    have hm0 : (0:ℝ) ≤ m := by positivity
    have := mul_le_mul_of_nonneg_left l2.le hm0
    linarith
  have mr10 : (10:ℝ) ≤ m := by exact_mod_cast m10
  -- the widths and the gap bound
  set k := Cw*3^logStar (((8*x : ℕ):ℕ):ℝ)
  set R := 8*T*2^k
  set G : ℝ := (Real.logb 2 (10*(m:ℝ)+13))^(8*T)
  have RG : (2:ℝ)^R ≤ G := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, pow_one] at gap
    set v1 := Real.logb 2 (((8*x:ℕ):ℕ):ℝ)
    have v1hi : v1 ≤ 10*m+13 := by
      have h4 : ((8*x : ℕ) : ℝ) < 2^((10*m+13 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have : 8*x < 2^(10*m+13) := by
          calc 8*x < 8*2^(10*m+10) := by omega
            _ = 2^(10*m+13) := by ring
        exact_mod_cast this
      have := (Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)).mpr h4
      have e : (((10*m+13 : ℕ)):ℝ) = 10*m+13 := by push_cast; ring
      rw [e] at this; exact this.le
    have v1lo : (2:ℝ) ≤ v1 := by
      have : (2:ℝ)^((2:ℕ):ℝ) ≤ ((8*x:ℕ):ℝ) := by
        rw [Real.rpow_natCast]
        have : (2:ℝ) ≤ x := by exact_mod_cast x2
        push_cast; norm_num; linarith
      have := (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr this
      exact_mod_cast this
    set v2 := Real.logb 2 v1
    have v2pos : 0 < v2 := Real.logb_pos (by norm_num) (by linarith)
    have v2hi : v2 ≤ Real.logb 2 (10*m+13) := Real.logb_le_logb_of_le (by norm_num) (by linarith) v1hi
    have step : (2:ℝ)^(2^k) ≤ v2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) gap
      rw [Real.rpow_logb (by norm_num) (by norm_num) v2pos] at this
      calc (2:ℝ)^(2^k) = (2:ℝ)^(((2^k : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
        _ = (2:ℝ)^((2:ℝ)^k) := by push_cast; rfl
        _ ≤ v2 := this
    calc (2:ℝ)^R = ((2:ℝ)^(2^k))^(8*T) := by rw [← pow_mul]; simp only [R]; ring_nf
      _ ≤ v2^(8*T) := pow_le_pow_left₀ (by positivity) step _
      _ ≤ G := pow_le_pow_left₀ v2pos.le v2hi _
  have kR : (2:ℝ)^k ≤ 2^R := pow_le_pow_right₀ (by norm_num)
    (by have : 2^k ≤ R := Nat.le_mul_of_pos_left _ (by positivity : 0 < 8*T)
        have := Nat.lt_two_pow_self (n := k); omega)
  have G1 : (1:ℝ) ≤ G := le_trans (one_le_pow₀ (by norm_num)) RG
  set J := m / 2^R
  set J1 := J * 2^R
  have J1m : J1 ≤ m := Nat.div_mul_le_self m (2^R)
  set brk : ℝ := 3*(10*(m:ℝ)+11)^(9/10:ℝ) + D*G + D' + 2*Real.logb 2 (c5*((m:ℝ)+1)^2+1)
  have Jbig : brk ≤ J := by
    have hJ : (m:ℝ)/2^R - 1 ≤ J := by
      have := Nat.div_add_mod m (2^R)
      have hmod := Nat.mod_lt m (show 0 < 2^R by positivity)
      have e : (m:ℝ) = 2^R * J + (m % 2^R : ℕ) := by
        have := congrArg (fun n : ℕ => (n:ℝ)) this; push_cast at this; linarith
      have : ((m % 2^R : ℕ):ℝ) < 2^R := by exact_mod_cast hmod
      rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
      nlinarith
    have hG : (m:ℝ)/G - 1 ≤ (m:ℝ)/2^R - 1 := by
      gcongr
    have mf : G * (brk + 1) ≤ m := by simpa [brk, G] using f6
    have : brk + 1 ≤ (m:ℝ)/G := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have logpos : 0 ≤ Real.logb 2 (c5*((m:ℝ)+1)^2+1) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [show 0 ≤ c5 by positivity])
  have r90 : 0 ≤ (10*(m:ℝ)+11)^(9/10:ℝ) := by positivity
  have D'8 : 8 ≤ D' := by simp only [D']; linarith [abs_nonneg Y₀]
  have DG0 : 0 ≤ D*G := mul_nonneg (by positivity) (by linarith)
  have JD : D*G ≤ J := by
    have : 0 ≤ D' := by positivity
    linarith
  have J2 : 2 ≤ J := by
    have : (12:ℝ) ≤ D*G := by nlinarith [show (12:ℝ) ≤ D by simp only [D]; nlinarith [abs_nonneg Ksw]]
    exact_mod_cast (show (2:ℝ) ≤ J by linarith)
  have hs16 : 16*(|Ksw|+1)*(2:ℝ)^k ≤ J := by
    have : 16*(|Ksw|+1)*(2:ℝ)^k ≤ D*G := by
      simp only [D]; nlinarith [abs_nonneg Ksw, pow_pos (by norm_num : (0:ℝ) < 2) k]
    linarith
  have h5 : 5*(k+1) ≤ J := by
    have kk : ((k:ℕ):ℝ) + 1 ≤ 2^k := by
      have := Nat.lt_two_pow_self (n := k); exact_mod_cast this
    have : (5*(k+1) : ℕ) ≤ (J:ℝ) := by
      push_cast
      have : 5*((k:ℝ)+1) ≤ D*G := by
        simp only [D]; nlinarith [abs_nonneg Ksw]
      linarith
    exact_mod_cast this
  have hY : Y₀ ≤ (2:ℝ)^J := by
    have : |Y₀| ≤ J := by
      have hD' : D' = |Y₀| + 8 := rfl
      linarith [Jbig, r90, logpos, DG0]
    have : (J:ℝ) < 2^J := by exact_mod_cast Nat.lt_two_pow_self
    linarith [le_abs_self Y₀]
  -- the width fit
  have fit : 200 * Real.exp (Real.log x ^ (9/10:ℝ)) ^ 2 * 2^k ≤ 8 * (2:ℝ)^J := by
    have r9 : Real.log x ^ (9/10:ℝ) ≤ (10*(m:ℝ)+11)^(9/10:ℝ) :=
      Real.rpow_le_rpow lx.le lxhi (by norm_num)
    have Jlow : 3*(10*(m:ℝ)+11)^(9/10:ℝ) + 6 + k ≤ J := by
      have kk : (k:ℝ) ≤ G := by
        have : (k:ℝ) < 2^k := by exact_mod_cast Nat.lt_two_pow_self
        linarith
      have : G ≤ D*G := by simp only [D]; nlinarith [abs_nonneg Ksw]
      linarith
    have h2k : (2:ℝ)^k = Real.exp (k*Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have e1 : Real.exp (Real.log x ^ (9/10:ℝ)) ^ 2 * 2^k =
        Real.exp (2*Real.log x ^ (9/10:ℝ) + k*Real.log 2) := by
      rw [h2k, Real.exp_add, ← Real.exp_nat_mul]; norm_num
    have e2 : (2:ℝ)^J = Real.exp (J*Real.log 2) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    rw [mul_assoc, e1, e2]
    have l25 : Real.log 25 < 4 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h : (2.7:ℝ)^4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      rw [e4]; norm_num at h ⊢; linarith
    have : Real.log 25 + 2*Real.log x ^ (9/10:ℝ) + k*Real.log 2 ≤ J*Real.log 2 := by
      have a := mul_le_mul_of_nonneg_right Jlow (show (0:ℝ) ≤ Real.log 2 by linarith)
      have b := mul_le_mul_of_nonneg_left l2.le r90
      have r0 : 0 ≤ Real.log x ^ (9/10:ℝ) := by positivity
      have a' : 3*((10*(m:ℝ)+11)^(9/10:ℝ)*Real.log 2) + 6*Real.log 2 + k*Real.log 2 ≤
          J*Real.log 2 := by
        have e : (3*(10*(m:ℝ)+11)^(9/10:ℝ) + 6 + k)*Real.log 2 =
          3*((10*(m:ℝ)+11)^(9/10:ℝ)*Real.log 2) + 6*Real.log 2 + k*Real.log 2 := by ring
        linarith
      linarith
    calc 200 * Real.exp (2*Real.log x ^ (9/10:ℝ) + k*Real.log 2)
        = 8 * Real.exp (Real.log 25 + (2*Real.log x ^ (9/10:ℝ) + k*Real.log 2)) := by
          rw [Real.exp_add (Real.log 25), Real.exp_log (by norm_num)]; ring
      _ ≤ 8 * Real.exp (J*Real.log 2) := by gcongr; linarith
  -- recip and the auxiliary set
  have hrecT : (T:ℝ) ≤ recip (auxP k J J1) :=
    recip_aux hsw (T := T) (by omega) hs16
  set P := auxP k J J1
  have Pfacts : ∀ r ∈ P, r.Prime ∧ Odd r ∧ r < 2^m ∧ 2*2^k ∣ r - 1 := by
    intro r hr
    obtain ⟨j, hj, hr⟩ := auxP_mem hr
    simp only [dyadicPrimes, mem_filter, mem_Ico] at hr
    obtain ⟨⟨_, hi⟩, pr, md⟩ := hr
    have dv : 2^(k+1) ∣ r - 1 := (modEq_one_iff pr.one_le).mp md
    refine ⟨pr, ?_, ?_, by rw [← pow_succ']; exact dv⟩
    · have := (Nat.modEq_iff_dvd' pr.one_le).mpr ((dvd_pow_self 2 (Nat.succ_ne_zero k)).trans dv)
      exact Nat.odd_iff.mpr this.symm
    · have := Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (show j+1 ≤ m by have := (mem_Ico.mp hj).2; omega)
      omega
  have rphi : 0 < recipPhi P := lt_of_lt_of_le (by linarith) (hrecT.trans
    (recip_le_recipPhi fun r hr => (Pfacts r hr).1))
  refine ⟨P, recipPhi P / 2, by positivity, fun r hr => ?_, ?_, ?_⟩
  · obtain ⟨pr, od, lt, dv⟩ := Pfacts r hr
    have rx : r ≤ x := by
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show m ≤ 10*m by omega)
      omega
    exact ⟨pr, od, rx, dv⟩
  · -- LowCount
    have hQ : (2:ℝ)^(2*m) ≤ (x:ℝ)^(1/4:ℝ) := by
      rw [show (1/4:ℝ) = (4:ℝ)⁻¹ by norm_num,
        Real.le_rpow_inv_iff_of_pos (by positivity) xr0.le (by norm_num)]
      rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlo
    have Pi3 : (((Icc 1 x).filter Nat.Prime).card : ℝ) ≤ 3 * (x / Real.log x) := by
      have e : ((Icc 1 x).filter Nat.Prime).card = Nat.primeCounting x := primesTo_card x
      rw [e]
      rw [Nat.floor_natCast] at hPi
      have l4 : Real.log 4 < 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; linarith
      have xl : 0 ≤ (x:ℝ) / Real.log x := by positivity
      calc (Nat.primeCounting x : ℝ) ≤ (Real.log 4 + 1) * x / Real.log x := hPi
        _ = (Real.log 4 + 1) * (x / Real.log x) := by ring
        _ ≤ 3 * (x / Real.log x) := by gcongr; linarith
    have x3 : 3 ≤ x := le_trans (le_trans (by norm_num : 3 ≤ 2^2)
      (Nat.pow_le_pow_right (by norm_num) (show 2 ≤ 10*m by omega))) hlo
    have bvx := hbv x x3
    apply low_at_pi (m := m) (E := Kbv * x / Real.log x ^ 2) (T := T)
      (fun r hr => ⟨(Pfacts r hr).1, (Pfacts r hr).2.1, (Pfacts r hr).2.2.1⟩) hQ bvx lx
      Pi3 hrecT T48 T1 ep
    have : 16*|Kbv|/ε ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast f4)
    have h96 : 96*Kbv ≤ ε * Real.log x := by
      have := (div_le_iff₀ ep).mp this
      nlinarith [le_abs_self Kbv]
    rw [show 24 * (Kbv * x / Real.log x ^ 2) = 24*Kbv * (x / Real.log x) / Real.log x by
      field_simp]
    rw [div_le_iff₀ lx]
    have xl : 0 ≤ x / Real.log x := by positivity
    nlinarith
  · -- BadCount
    apply bad_at (ok := ok) @mono hC hK hsw (m := m) (X₀ := 2^(5*m)) m10 hlo hhi J2 J1m hs16 h5 hY
      ?_ ?_ η0 ep (by simpa [hc] using hη) ?_ ?_ ?_ (le_trans T1 hrecT)
    · intro X hX Xx
      have NX : N ≤ X := by
        have := Nat.lt_two_pow_self (n := 5*m)
        omega
      have x3 : x ≤ X^3 := calc
        x ≤ 2^(10*m+10) := hhi.le
        _ ≤ 2^(5*m*3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = (2^(5*m))^3 := pow_mul _ _ _
        _ ≤ X^3 := Nat.pow_le_pow_left hX _
      exact hN X NX x Xx x3 J fit
    · have h : 2/η ≤ (8:ℝ)^m := by simpa using f5
      rw [div_le_iff₀ η0] at h
      push_cast
      rw [show 8*m = 3*m + 5*m by omega, pow_add, pow_mul (2:ℝ) 3]
      norm_num
      have hp : 1 ≤ η/2 * (8:ℝ)^m := by nlinarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hp
    · have h := mul_le_mul_of_nonneg_left f1 ep.le
      have e : ε * (336/ε * (m:ℝ)^1) = 336*m := by field_simp
      rw [e] at h
      linarith
    · have h := mul_le_mul_of_nonneg_left f2 ep.le
      have e0 : ε * (336/ε * (m:ℝ)^2) = 336*(m:ℝ)^2 := by field_simp
      rw [e0] at h
      have e : (16:ℝ)^m * 2^(6*m) = 2^(10*m) := by
        rw [show (16:ℝ)^m = 2^(4*m) by rw [pow_mul]; norm_num, ← pow_add]; ring_nf
      have xx : (2:ℝ)^(10*m) ≤ x := by exact_mod_cast hlo
      have p6 : (0:ℝ) ≤ 2^(6*m) := by positivity
      have lm : Real.log x ≤ 21*m := by linarith
      calc 16 * (m:ℝ) * 2^(6*m) * Real.log x ≤ 16 * m * 2^(6*m) * (21*m) := by gcongr
        _ = 336*(m:ℝ)^2 * 2^(6*m) := by ring
        _ ≤ ε * 16^m * 2^(6*m) := by gcongr
        _ = ε * 2^(10*m) := by rw [mul_assoc, e]
        _ ≤ ε * x := by gcongr
    · -- n3
      have cc : √(|K| * 3^e / Real.log 2) = √c := by rw [hc]
      rw [cc]
      set V := c5*((m:ℝ)+1)^2+1
      have V1 : 1 ≤ V := by nlinarith [show 0 ≤ c5 by positivity]
      have JV : 2*Real.logb 2 V ≤ J := by linarith
      have pJ : V^2 ≤ (2:ℝ)^J := by
        have e : (2:ℝ)^(2*Real.logb 2 V) = V^2 := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num)
            (by linarith), Real.rpow_two]
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) JV
        rw [e, Real.rpow_natCast] at this
        exact this
      have sJ : V ≤ √((2:ℝ)^J) := Real.le_sqrt_of_sq_le pJ
      have lhs : 32 * √η * m * √c * Real.log x ≤ ε * (c5*((m:ℝ)+1)^2) := by
        have e : ε * (c5*((m:ℝ)+1)^2) = 672*√η*√c*((m:ℝ)+1)^2 := by
          simp only [c5]; field_simp
        rw [e]
        have h1 : (m:ℝ) * Real.log x ≤ 21*((m:ℝ)+1)^2 := by
          have : Real.log x ≤ 21*((m:ℝ)+1) := by linarith
          nlinarith
        calc 32 * √η * m * √c * Real.log x = (32*√η*√c)*(m*Real.log x) := by ring
          _ ≤ (32*√η*√c)*(21*((m:ℝ)+1)^2) := by gcongr
          _ = _ := by ring
      nlinarith [mul_le_mul_of_nonneg_left sJ ep.le]

end Young.PrimesReview
