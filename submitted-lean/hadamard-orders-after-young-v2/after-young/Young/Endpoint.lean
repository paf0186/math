import Young.Smooth
import Young.Box

open Finset ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young

/-- Numerical estimates at one scale. A counts small pairs and B counts
primes per reduced residue class. D is the desired number of distinct values. -/
def BoxEstimates (D : ℝ) (Y Q l : ℕ) : Prop :=
  ∃ A B : ℝ, 0 ≤ B ∧ A ≤ (small Y).card ∧
    (∀ a < 2*2^l, Odd a → B ≤ (progress Q (2*2^l) a).card) ∧
    2*D ≤ A*B ∧ 2*D*(collisions (box Y Q l)).card ≤ (A*B)^2

theorem BoxEstimates.moment {D : ℝ} {Y Q l : ℕ} (h : BoxEstimates D Y Q l)
    (pos : 0 < D) :
    let T := box Y Q l
    0 < T.card ∧ D * (T.card + (collisions T).card : ℝ) ≤ (T.card : ℝ)^2 := by
  obtain ⟨A,B,hb,ha,sw,lo,off⟩ := h
  have count := firstMoment ha hb sw
  have diag := mul_le_mul_of_nonneg_right (lo.trans count)
    (by positivity : (0:ℝ) ≤ (box Y Q l).card)
  have pairs := off.trans (pow_le_pow_left₀ (by linarith) count 2)
  constructor
  · exact_mod_cast (show (0:ℝ) < (box Y Q l).card by linarith)
  · linarith only [diag,pairs]

def PrimeEstimates (c : ℝ) (x k : ℕ) : Prop :=
  ∃ P : Finset ℕ, 1 ≤ recip P ∧ ∀ p ∈ P, p.Prime ∧ Odd p ∧ p ≤ x ∧ 2*2^k ∣ p-1 ∧
    ∃ Y Q l : ℕ, k ≤ l ∧ 8*Y < Q ∧ 64*(p*(16*Q*Y+6*Y)) ≤ x ∧
      48*Y^2*2^k ≤ 8*p ∧ BoxEstimates (c*x*(1/(p:ℝ))) Y Q l

theorem PrimeEstimates.data {c : ℝ} {x k : ℕ} (h : PrimeEstimates c x k)
    (hc : 0 < c) (hx : 0 < x) : PrimeData c x k := by
  obtain ⟨P,sum,good⟩ := h
  refine ⟨P,sum,?_⟩
  intro p hp
  obtain ⟨pr,odd,le,res,Y,Q,l,kl,big,cut,fit,est⟩ := good p hp
  have pp := pr.pos
  obtain ⟨size,bound⟩ := est.moment (by positivity)
  refine ⟨pr,odd,le,res,l,box Y Q l,kl,size,bound,?_⟩
  intro t ht
  obtain ⟨valid,n,b⟩ := boxFacts big ht
  exact ⟨valid, (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left p n)).trans cut,
    (Nat.mul_le_mul_right _ b).trans fit⟩

def AnalyticEstimates : Prop :=
  ∀ C : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, PrimeEstimates c x (C*3^logStar x)

def PositiveDensity : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ x₀ : ℝ, ∀ x ≥ x₀,
    δ*x ≤ (oddOrders ⌊x⌋₊).card ∧ δ*x ≤ (orders ⌊x⌋₊).card

theorem density {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (pair : PairConstruction) (analytic : AnalyticEstimates) : PositiveDensity := by
  have prime (C : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ x₀ : ℕ, ∀ x ≥ x₀, PrimeData c x (C*3^logStar x) := by
    obtain ⟨c,hc,x₀,hx⟩ := analytic C
    exact ⟨c,hc,x₀+1,fun x h => (hx x (by omega)).data hc (by omega)⟩
  obtain ⟨δ,hδ,x₀,hn⟩ := density_of_smooth smooth pair prime
  refine ⟨δ/2, by positivity, (x₀:ℝ)+2, ?_⟩
  intro x hx
  have hfloor := Nat.lt_floor_add_one x
  have le : x₀ ≤ ⌊x⌋₊ := by exact_mod_cast (show (x₀:ℝ) ≤ ⌊x⌋₊ by linarith)
  have lower : δ/2*x ≤ δ*⌊x⌋₊ := by
    have : 0 ≤ (x₀:ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show x ≤ 2*⌊x⌋₊ by linarith) hδ.le]
  exact ⟨lower.trans (hn _ le).1,lower.trans (hn _ le).2⟩
end Young
