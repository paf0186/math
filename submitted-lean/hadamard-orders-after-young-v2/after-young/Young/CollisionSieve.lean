import Young.Common
import Young.Main
import Young.SieveWeight

open Finset Filter ButsonTowers.ShortIntervalLengths
namespace Young.Sieve

abbrev Pair := (ℕ × ℕ) × (ℕ × ℕ)
def slope (x : ℕ × ℕ) := x.1 + 2*x.2
def commonDivisor (z : Pair) := Nat.gcd (slope z.1) (slope z.2)
def parameters (p : Triple × Triple) : Pair := ((p.1.u,p.1.v),(p.2.u,p.2.v))

def admissible (Y l : ℕ) := (small Y ×ˢ small Y).filter fun z =>
  z.1.2 ≠ z.2.2 ∧ z.1.1 ≡ z.2.1 [MOD 2*commonDivisor z*2^l]

noncomputable def weight (z : Pair) : ℝ :=
  commonDivisor z * G (slope z.1 * slope z.2 * (z.1.2-z.2.2 + (z.2.2-z.1.2)))

def primePairs (Q l : ℕ) (z : Pair) :=
  (choices Q (2*2^l) z.1 ×ˢ choices Q (2*2^l) z.2).filter fun p =>
    p.1*slope z.1 + 2*z.1.2 = p.2*slope z.2 + 2*z.2.2

theorem project {Y Q l : ℕ} {t : Triple} (ht : t ∈ box Y Q l) :
    (t.u,t.v) ∈ small Y ∧ t.q ∈ choices Q (2*2^l) (t.u,t.v) := by
  obtain ⟨⟨⟨u,v⟩,q⟩,hz,rfl⟩ := mem_image.mp ht
  exact mem_sigma.mp hz

theorem fiber_le (Y Q l : ℕ) (z : Pair) :
    ((collisions (box Y Q l)).filter fun p => parameters p = z).card ≤
      (primePairs Q l z).card := by
  apply card_le_card_of_injOn (fun p => (p.1.q,p.2.q))
  · rintro ⟨t,s⟩ h
    obtain ⟨hc,eqz⟩ := mem_filter.mp h
    subst z
    obtain ⟨hh,eq,_⟩ := mem_filter.mp hc
    obtain ⟨ht,hs⟩ := mem_product.mp hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(project ht).2,(project hs).2⟩,eq⟩
  · rintro ⟨⟨u,v,q⟩,⟨a,b,r⟩⟩ h ⟨⟨u',v',q'⟩,⟨a',b',r'⟩⟩ h' he
    have eq := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    simp only [parameters,Prod.mk.injEq] at eq he ⊢
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := eq
    obtain ⟨rfl,rfl⟩ := he
    simp

def LargePrimeBound (A : ℝ) (s j : ℕ) : Prop :=
  ∀ z ∈ admissible (2^s) (Nat.log 2 s),
    ((primePairs (2^j) (Nat.log 2 s) z).card : ℝ) ≤
      A*2^j/(2^s*(s:ℝ)^5)*weight z

def SmallPairBound (B : ℝ) (s : ℕ) : Prop :=
  ∑ z ∈ admissible (2^s) (Nat.log 2 s), weight z ≤ B*((2:ℝ)^s)^4/s^7

theorem combine {A B : ℝ} {s j : ℕ} (ha : 0 < A)
    (large : LargePrimeBound A s j) (smallBound : SmallPairBound B s)
    (maps : Set.MapsTo parameters
      (collisions (box (2^s) (2^j) (Nat.log 2 s)) : Finset _)
      (admissible (2^s) (Nat.log 2 s) : Finset _)) :
    CollisionBound (A*B) s j := by
  unfold CollisionBound
  rw [card_eq_sum_card_fiberwise maps, Nat.cast_sum]
  calc
    _ ≤ ∑ z ∈ admissible (2^s) (Nat.log 2 s), A*2^j/(2^s*(s:ℝ)^5)*weight z :=
      sum_le_sum fun z hz => le_trans (Nat.cast_le.mpr (fiber_le _ _ _ z)) (large z hz)
    _ ≤ A*2^j/(2^s*(s:ℝ)^5)*(B*((2:ℝ)^s)^4/s^7) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left smallBound (by positivity)
    _ = _ := by
      by_cases h : s = 0
      · simp [h]
      field_simp

theorem maps_parameters {Y Q l : ℕ} (big : 8*Y < Q) :
    Set.MapsTo parameters (collisions (box Y Q l) : Finset _) (admissible Y l : Finset _) := by
  rintro ⟨t,u⟩ h
  obtain ⟨both,eq,ne⟩ := mem_filter.mp h
  obtain ⟨ht,hu⟩ := mem_product.mp both
  exact mem_filter.mpr ⟨mem_product.mpr ⟨(project ht).1,(project hu).1⟩,ne,
    (boxFacts big ht).1.common (boxFacts big hu).1 eq⟩

def SmallPairEstimate := ∃ B : ℝ, 0 < B ∧ ∀ᶠ s : ℕ in atTop, SmallPairBound B s

theorem collisions_of_sieves (large : UniformBound LargePrimeBound)
    (pairs : SmallPairEstimate) : UniformBound CollisionBound := by
  obtain ⟨A,ha,la⟩ := large
  obtain ⟨B,hb,pb⟩ := pairs
  refine ⟨A*B,by positivity,?_⟩
  filter_upwards [la,pb,eventually_ge_atTop 10] with s l p hs
  intro j jl ju
  apply combine ha (l j jl ju) p
  apply maps_parameters
  change 2^3*2^s < 2^j
  rw [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  have : 10*s ≤ s^2 := by nlinarith
  omega

theorem density_of_sieves {κ n₀ : ℕ} (smooth : ThreeLogSmooth κ n₀)
    (linear : LinearForms) (sw : SiegelWalfisz)
    (large : UniformBound LargePrimeBound) (pairs : SmallPairEstimate) : PositiveDensity :=
  young_density smooth linear sw (collisions_of_sieves large pairs)

end Young.Sieve
