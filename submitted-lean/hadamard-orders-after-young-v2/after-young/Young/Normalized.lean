import Young.ScaleChoice
import Young.BitScale
import Young.Construction
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young

theorem dyadicScale {x p s k : ℕ} (hs : 128 ≤ s) (lo : 2^(s^2) ≤ x)
    (hi : x < 2^((s+1)^2)) (pl : 2^(4*s) ≤ p) (ph : p^10 ≤ x) (hk : 2^k ≤ s) :
    ∃ j : ℕ, s^2/2 ≤ j ∧ j ≤ 2*s^2 ∧ 8*2^s < 2^j ∧
      64*(p*(16*2^j*2^s+6*2^s)) ≤ x ∧ 48*(2^s)^2*2^k ≤ 8*p ∧ x ≤ 8192*p*2^j*2^s := by
  obtain ⟨Q,a,b,_,c,d,e⟩ := chooseScale x p s k hs lo hi pl ph hk
  have qp : 0 < Q := lt_of_lt_of_le (by positivity) a
  let j := Nat.log 2 Q
  have jl : s^2/2 ≤ j := Nat.le_log_of_pow_le (by decide) a
  have ju : 2^j ≤ Q := Nat.pow_log_le_self _ qp.ne'
  have qj : Q ≤ 2^j*2 := by
    rw [← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Q).le
  refine ⟨j,jl,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ju.trans b),?_,?_,d,?_⟩
  · change 2^3*2^s < 2^j
    rw [← pow_add]
    have : 128*s ≤ s^2 := by nlinarith
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  · exact le_trans (by gcongr) c
  · calc
      x ≤ 4096*p*Q*2^s := e
      _ ≤ 4096*p*(2^j*2)*2^s := by gcongr
      _ = _ := by ring

def SmallPrimeBound (a : ℝ) (s : ℕ) : Prop :=
  a*(2:ℝ)^(2*s)/s^3 ≤ (small (2^s)).card

def ProgressionBound (b : ℝ) (s j : ℕ) : Prop :=
  ∀ r < 2*2^(Nat.log 2 s), Odd r →
    b*(2:ℝ)^j/s^3 ≤ (progress (2^j) (2*2^(Nat.log 2 s)) r).card

def CollisionBound (g : ℝ) (s j : ℕ) : Prop :=
  ((collisions (box (2^s) (2^j) (Nat.log 2 s))).card : ℝ) ≤
    g*((2:ℝ)^j*2^s)*(2^s/(s:ℝ)^6)^2

theorem normalizedBox {x p s j : ℕ} {a b g c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (c₁ : 16384*c ≤ a*b) (c₂ : 16384*c*g ≤ (a*b)^2)
    (pp : 0 < p) (sp : 0 < s) (big : (s:ℝ)^6 ≤ 2^s) (cut : x ≤ 8192*p*2^j*2^s)
    (sm : SmallPrimeBound a s) (pr : ProgressionBound b s j) (co : CollisionBound g s j) :
    BoxEstimates (c*x*(1/(p:ℝ))) (2^s) (2^j) (Nat.log 2 s) := by
  unfold SmallPrimeBound at sm
  unfold ProgressionBound at pr
  refine ⟨_,_,by positivity,sm,pr,?_⟩
  let Z := (2:ℝ)^j*2^s
  let F := (2:ℝ)^s/(s:ℝ)^6
  have zp : 0 < Z := by unfold Z; positivity
  have fp : 1 ≤ F := (one_le_div (by positivity : (0:ℝ) < (s:ℝ)^6)).mpr big
  have ab : a*2^(2*s)/(s:ℝ)^3 * (b*2^j/(s:ℝ)^3) = a*b*Z*F := by
    unfold Z F
    rw [mul_comm 2 s, pow_mul]
    ring
  rw [ab]
  have upper : 2*(c*x*(1/(p:ℝ))) ≤ 16384*c*Z := by
    have ux : (x:ℝ) ≤ 8192*p*Z := by
      unfold Z
      rw [← mul_assoc]
      exact_mod_cast cut
    calc
      _ ≤ 2*(c*(8192*p*Z)*(1/(p:ℝ))) := by gcongr
      _ = _ := by field_simp; ring
  constructor
  · exact upper.trans ((mul_le_mul_of_nonneg_right c₁ zp.le).trans
      (le_mul_of_one_le_right (by positivity) fp))
  · calc
      _ ≤ 16384*c*Z * (g*Z*F^2) :=
        mul_le_mul upper co (by positivity) (by positivity)
      _ = 16384*c*g * (Z*F)^2 := by ring
      _ ≤ (a*b)^2 * (Z*F)^2 := by gcongr
      _ = _ := by ring

def PrimeReciprocals : Prop :=
  ∀ C : ℕ, ∀ᶠ x : ℕ in atTop,
    let k := C*3^logStar (x:ℝ)
    ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ 2*2^k ∣ p-1 ∧
      Real.exp (10*Real.sqrt (Real.log x)) ≤ p ∧ (p:ℝ) ≤ Real.rpow x (1/10:ℝ)

def UniformBound (f : ℝ → ℕ → ℕ → Prop) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ s : ℕ in atTop, ∀ j : ℕ, s^2/2 ≤ j → j ≤ 2*s^2 → f b s j

def LinearForms : Prop := ∃ a : ℝ, 0 < a ∧ ∀ᶠ s : ℕ in atTop, SmallPrimeBound a s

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

theorem density_of_bounds {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (sm : LinearForms) (pr : UniformBound ProgressionBound) (co : UniformBound CollisionBound)
    (rec : PrimeReciprocals) : PositiveDensity :=
  density_from_estimates smooth (analytic_of_bounds sm pr co rec)

end Young
