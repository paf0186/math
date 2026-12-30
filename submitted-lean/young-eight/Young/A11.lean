/- Source: claude-review-base, A11.lean, with the shared density argument. -/
import Young.Main
import Young.Relative
import Young.AppendixAIter

/-! Young's Theorem 1.1 along the paper's own route: Appendix A widths
C*11^(log* x) from five friable squares, in place of Kolpakov's three-summand
widths C*3^(log* x).  The analytic part is copied from BitScale, Reciprocals,
Normalized and Endpoint with the base 3 replaced by 11. -/

open Filter Finset ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.A11

private theorem t32_mul_le_two_pow {n : ℕ} (hn : 8 ≤ n) : 32*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem five_mul_le_two_pow {n : ℕ} (hn : 5 ≤ n) : 5*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; omega

private theorem t32_pow_le_tower {i : ℕ} (hi : 5 ≤ i) : 32^i ≤ tower i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
  have hj : j+2 ≤ tower j := level_le j
  have h1 : 2^(j+2) ≤ tower (j+1) := by
    show 2^(j+2) ≤ 2^(tower j)
    exact Nat.pow_le_pow_right (by norm_num) hj
  show 32^(j+2) ≤ 2^(tower (j+1))
  calc 32^(j+2) = 2^(5*(j+2)) := by rw [pow_mul]; norm_num
    _ ≤ 2^(2^(j+2)) := Nat.pow_le_pow_right (by norm_num) (five_mul_le_two_pow (by omega))
    _ ≤ 2^(tower (j+1)) := Nat.pow_le_pow_right (by norm_num) h1

private theorem width_le_tower11 (L j : ℕ) (hL : L ≤ j) (hj : 5 ≤ j) : L*11^j ≤ tower j := by
  have le : L ≤ 2^j := le_trans hL (Nat.lt_two_pow_self (n:=j)).le
  calc
    L*11^j ≤ 2^j * 16^j := Nat.mul_le_mul le (Nat.pow_le_pow_left (by norm_num) j)
    _ = 32^j := by rw [← Nat.mul_pow]
    _ ≤ tower j := t32_pow_le_tower hj

private theorem tower_under_logs11 (r j : ℕ) (x : ℝ) (hx : (tower (j+r) : ℝ) ≤ x) :
    (tower j : ℝ) ≤ (Real.logb 2)^[r] x := by
  induction r generalizing x with
  | zero => simpa using hx
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    have hlo : 0 < (tower (j+(r+1)) : ℝ) := by
      exact_mod_cast (show 0 < tower (j+(r+1)) by have := level_le (j+(r+1)); omega)
    have hh := (Real.strictMonoOn_logb (b:=(2:ℝ)) (by norm_num)).monotoneOn
      (show _ ∈ Set.Ioi 0 from hlo) (show x ∈ Set.Ioi 0 from hlo.trans_le hx) hx
    rw [Nat.add_succ, tower, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hh
    exact hh

theorem gap11 (C k r : ℕ) :
    ∀ᶠ x : ℝ in atTop, ((2:ℝ)^(C*11^logStar x))^k ≤ (Real.logb 2)^[r] x := by
  let L := k*C*11^(r+2)
  filter_upwards [logStar_tendsto.eventually_ge_atTop (L+r+7)] with x hx
  let j := logStar x - (r+2)
  have he : logStar x = j+(r+2) := by dsimp [j]; omega
  have hL : L ≤ j := by dsimp [j]; omega
  have h₅ : 5 ≤ j := by dsimp [j]; omega
  have hprev : (tower (j+1+r) : ℝ) ≤ x := by
    by_contra! h
    have := logStar_le_of_le_tower h.le
    omega
  have natBound : (C*11^logStar x)*k ≤ tower j := by
    rw [he, pow_add]
    calc
      C * (11^j * 11^(r+2)) * k = L * 11^j := by dsimp [L]; ring
      _ ≤ tower j := width_le_tower11 L j hL h₅
  calc
    ((2:ℝ)^(C*11^logStar x))^k = 2^((C*11^logStar x)*k) := (pow_mul ..).symm
    _ ≤ (tower (j+1) : ℝ) := by
      rw [tower, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) natBound
    _ ≤ _ := tower_under_logs11 r (j+1) x hprev


theorem bitScale (C : ℕ) : ∀ᶠ x : ℕ in Filter.atTop,
    let s := Nat.sqrt (Nat.log 2 x)
    let k := C*11^ButsonTowers.ShortIntervalBound.logStar (x:ℝ)
    2^(s^2) ≤ x ∧ x < 2^((s+1)^2) ∧ 2^k ≤ s ∧
    ∀ p : ℕ, Real.exp (10*Real.sqrt (Real.log x)) ≤ p →
      (p:ℝ) ≤ Real.rpow x (1/10:ℝ) → 2^(4*s) ≤ p ∧ p^10 ≤ x := by
  have hg := tendsto_natCast_atTop_atTop.eventually
    (gap11 C 2 1)
  filter_upwards [hg, eventually_ge_atTop 1] with x hgap hx1
  intro s k
  set n := Nat.log 2 x with hn
  have hlo : 2^n ≤ x := Nat.pow_log_le_self 2 (by omega)
  have hhi : x < 2^(n+1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hs1 : s^2 ≤ n := Nat.sqrt_le' n
  have hs2 : n < (s+1)^2 := Nat.lt_succ_sqrt' n
  have hxpos : (0:ℝ) < x := by exact_mod_cast hx1
  refine ⟨le_trans (Nat.pow_le_pow_right (by norm_num) hs1) hlo,
    lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega)), ?_, ?_⟩
  · simp only [Function.iterate_one] at hgap
    have hlt : Real.logb 2 x < (n+1 : ℕ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hxpos, Real.rpow_natCast]
      exact_mod_cast hhi
    have h1 : ((2:ℕ)^k)^2 < (s+1)^2 := by
      have : (((2:ℕ)^k)^2 : ℝ) < (n+1 : ℕ) := by
        push_cast at hlt ⊢; exact lt_of_le_of_lt hgap hlt
      have : ((2:ℕ)^k)^2 < n+1 := by exact_mod_cast this
      omega
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).1 h1
    omega
  · intro p hp1 hp2
    have hp0 : (0:ℝ) ≤ p := by positivity
    constructor
    · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2' : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (x := 2) (by norm_num) (by norm_num); linarith
      have hnx : (n:ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hlo)
      have hsn : ((s:ℝ))^2 ≤ n := by exact_mod_cast hs1
      have key : 4 * (s:ℝ) * Real.log 2 ≤ 10 * Real.sqrt (Real.log x) := by
        have h0 : 0 ≤ Real.log x := le_trans (by positivity) hnx
        rw [show 10 * Real.sqrt (Real.log x) = Real.sqrt (100 * Real.log x) by
          rw [Real.sqrt_mul (by norm_num), show (100:ℝ) = 10^2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        apply Real.le_sqrt_of_sq_le
        have : (4 * (s:ℝ) * Real.log 2)^2 = 16 * (s:ℝ)^2 * (Real.log 2 * Real.log 2) := by
          ring
        rw [this]
        have hll : Real.log 2 * Real.log 2 ≤ Real.log 2 := by nlinarith
        have : 16 * (s:ℝ)^2 * (Real.log 2 * Real.log 2) ≤ 16 * n * Real.log 2 := by
          have := mul_le_mul hsn hll (by positivity) (by positivity)
          nlinarith
        nlinarith
      have : ((2^(4*s) : ℕ) : ℝ) ≤ p := by
        refine le_trans ?_ hp1
        rw [show ((2^(4*s) : ℕ) : ℝ) = Real.exp (4 * (s:ℝ) * Real.log 2) by
          rw [show 4 * (s:ℝ) * Real.log 2 = ((4*s : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
            Real.exp_nat_mul, Real.exp_log (by norm_num)]
          push_cast; rfl]
        exact Real.exp_le_exp.2 key
      exact_mod_cast this
    · have : (p:ℝ)^10 ≤ x := by
        calc (p:ℝ)^10 ≤ (Real.rpow x (1/10:ℝ))^10 := pow_le_pow_left₀ hp0 hp2 10
          _ = x := by
            rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
            norm_num
      exact_mod_cast this


theorem gap_exp_le_sqrt_log (C : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∀ᶠ x : ℝ in atTop, B * (2:ℝ)^(8*2^(C*11^logStar x)) ≤ √(Real.log x) := by
  filter_upwards [gap11 C 1 3,
    Real.tendsto_log_atTop.eventually (log_pow_le_sqrt B hB), eventually_gt_atTop 1]
    with x hT hu hx
  obtain ⟨hu, hl⟩ := hu
  set k := C*11^logStar x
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


/-- The reciprocal prime sum of Section 7: under Siegel-Walfisz, for every
`C` and all large `x` there are primes `p ≡ 1 (mod 2^(k+1))`, `k = C*11^(log* x)`,
in `[exp(10 √(log x)), x^(1/10)]` whose reciprocals sum to at least one. -/
theorem reciprocal_primes (sw : SiegelWalfisz) (C : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P,
      p.Prime ∧ Odd p ∧ 2*2^(C*11^logStar (x:ℝ)) ∣ p-1 ∧
      Real.exp (10*√(Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ) := by
  obtain ⟨K,count⟩ := counts_of_sw sw
  exact reciprocal_of_gap (base := 11) (by decide) gap_exp_le_sqrt_log count C

def AnalyticEstimates : Prop :=
  ∀ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, PrimeEstimates c x (C*11^logStar x)

def PrimeReciprocals : Prop :=
  ∀ C : ℕ, ∀ᶠ x : ℕ in atTop,
    let k := C*11^logStar (x:ℝ)
    ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ 2*2^k ∣ p-1 ∧
      Real.exp (10*Real.sqrt (Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ)


theorem analytic_of_bounds (sm : LinearForms) (pr : UniformBound ProgressionBound)
    (co : UniformBound CollisionBound) (rec : PrimeReciprocals) : AnalyticEstimates := by
  obtain ⟨a,ha,hsm⟩ := sm
  obtain ⟨b,hb,hpr⟩ := pr
  obtain ⟨g,hg,hco⟩ := co
  let c := min (a*b/16384) ((a*b)^2/(16384*g))
  have hc : 0 < c := by unfold c; positivity
  have c₁ : 16384*c ≤ a*b := by
    linarith only [show c ≤ a*b/16384 from min_le_left _ _]
  have c₂ : 16384*c*g ≤ (a*b)^2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16384*g)).mp
      (show c ≤ (a*b)^2/(16384*g) from min_le_right _ _)
    linarith only [h]
  have grow : ∀ᶠ s : ℕ in atTop, (s:ℝ)^6 ≤ 2^s := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 6 (by norm_num : (1:ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with s h
    exact (div_le_one (by positivity : (0:ℝ) < 2^s)).mp h.le
  intro C
  refine ⟨c,hc,eventually_atTop.1 ?_⟩
  filter_upwards [rec C,bitScale C,bitScale_tendsto.eventually (eventually_ge_atTop 128),
    bitScale_tendsto.eventually hsm, bitScale_tendsto.eventually hpr,
    bitScale_tendsto.eventually hco, bitScale_tendsto.eventually grow] with x r u hs sm pr co big
  obtain ⟨P,sum,hP⟩ := r
  obtain ⟨lo,hi,hk,interval⟩ := u
  refine ⟨P,sum,?_⟩
  intro p hp
  obtain ⟨prime,odd,res,lower,upper⟩ := hP p hp
  obtain ⟨pl,ph⟩ := interval p lower upper
  obtain ⟨j,jl,ju,gt,cut,fit,cover⟩ := dyadicScale hs lo hi pl ph hk
  refine ⟨prime,odd,(Nat.le_self_pow (by decide : 10 ≠ 0) p).trans ph,res,
    _,_,_,Nat.le_log_of_pow_le (by decide : 1 < 2) hk,gt,cut,fit,?_⟩
  exact normalizedBox ha hb hc c₁ c₂ prime.pos (by omega) big cover sm (pr j jl ju) (co j jl ju)


theorem widths_of_five {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℕ, WidthsThrough x (C*11^logStar x) := by
  obtain ⟨C,hc⟩ := AppendixA.packet_uniform_widths hκ five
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

theorem density_of_widths {C : ℕ} (widths : ∀ x : ℕ, WidthsThrough x (C*11^logStar x))
    (analytic : AnalyticEstimates) : PositiveDensity := by
  have prime (C : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, PrimeData c x (C*11^logStar x) := by
    obtain ⟨c,hc,x₀,hx⟩ := analytic C
    exact ⟨c,hc,x₀+1,fun x h => (hx x (by omega)).data hc (by omega)⟩
  obtain ⟨c,hc,x₁,hx⟩ := prime C
  obtain ⟨δ,hδ,x₀,hn⟩ := density_of_primeData pairConstruction
    ⟨c,hc,x₁,fun x h => ⟨_,widths x,hx x h⟩⟩
  refine ⟨δ/2, by positivity, (x₀:ℝ)+2, ?_⟩
  intro x hx
  have hfloor := Nat.lt_floor_add_one x
  have le : x₀ ≤ ⌊x⌋₊ := by exact_mod_cast (show (x₀:ℝ) ≤ ⌊x⌋₊ by linarith)
  have lower : δ/2*x ≤ δ*⌊x⌋₊ := by
    have : 0 ≤ (x₀:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*⌊x⌋₊ by linarith) hδ.le]
  exact ⟨lower.trans (hn _ le).1,lower.trans (hn _ le).2⟩

theorem density {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀)
    (analytic : AnalyticEstimates) : PositiveDensity := by
  obtain ⟨_,widths⟩ := widths_of_five hκ five
  exact density_of_widths widths analytic

theorem density_of_bounds {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀)
    (sm : LinearForms) (pr : UniformBound ProgressionBound) (co : UniformBound CollisionBound)
    (rec : PrimeReciprocals) : PositiveDensity :=
  density hκ five (analytic_of_bounds sm pr co rec)

/-- Theorem 1.1 of Young 2612.08633 by the paper's own Appendix A. -/
theorem young_density {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz) (collision : UniformBound CollisionBound) :
    PositiveDensity :=
  density_of_bounds hκ five linear (progression_of_sw sw) collision (reciprocal_primes sw)

theorem analytic_of_relative (linear : LinearForms) (relative : RelativeCounts)
    (weighted : Sieve.WeightedSieves) : AnalyticEstimates := by
  obtain ⟨_,counts⟩ := counts_of_relative relative
  exact analytic_of_bounds linear (progression_of_counts counts)
    (Sieve.collisions_of_sieves Sieve.largePrimeBound
      (Sieve.smallPairSum (Sieve.small_of_classes (Sieve.classes_of_weighted weighted))
        Sieve.largeDivisors))
    (reciprocal_of_gap (base := 11) (by decide) gap_exp_le_sqrt_log counts)

theorem density_of_relative {κ n₀ : ℕ} (hκ : 1 ≤ κ) (five : AppendixA.FiveLogSmooth κ n₀)
    (linear : LinearForms) (relative : RelativeCounts) (weighted : Sieve.WeightedSieves) :
    PositiveDensity :=
  density hκ five (analytic_of_relative linear relative weighted)

end Young.A11
