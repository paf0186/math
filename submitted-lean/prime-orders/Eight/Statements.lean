import Young.Density64
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Young 2612.10047, Theorem 1.1. -/
open Filter Finset
open scoped Classical
namespace Young

noncomputable def missing8 (X : Nat) : Finset Nat :=
  (Icc 1 X).filter fun m => Not (H (8 * m))

def AlmostAllEight : Prop :=
  forall eps : Real, 0 < eps -> Filter.Eventually
    (fun X : Nat => ((missing8 X).card : Real) <= eps * X) atTop

def AlmostAllEightRate : Prop :=
  forall eta : Real, 0 < eta -> Filter.Eventually (fun X : Nat =>
    ((missing8 X).card : Real) <= X * Real.log (Real.log X) ^ (-1 + eta)) atTop

theorem AlmostAllEightRate.almostAll (h : AlmostAllEightRate) : AlmostAllEight := by
  intro eps he
  have lim : Tendsto (fun X : Nat => Real.log (Real.log X) ^ (-(1/2) : Real))
      atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : Real) < 1/2)).comp
      (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [h (1/2) (by norm_num), lim.eventually (eventually_le_nhds he)] with X hX hl
  rw [show (-1 + 1/2 : Real) = -(1/2) by norm_num] at hX
  exact hX.trans ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X)).trans_eq (mul_comm _ _))

theorem missing64_le_missing8 (X : Nat) : (missing64 X).card <= (missing8 X).card := by
  apply card_le_card
  intro m hm
  have p := mem_filter.mp hm
  refine mem_filter.mpr (And.intro p.1 fun h => p.2 ?_)
  rw [show 64 * m = 2 ^ 3 * (8 * m) by ring]
  exact (sylvester 3).mul h

theorem AlmostAllEight.to64 (h : AlmostAllEight) (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun X : Nat => ((missing64 X).card : Real) <= eps * X) atTop := by
  filter_upwards [h eps he] with X hX
  exact (Nat.cast_le.mpr (missing64_le_missing8 X)).trans hX

theorem orders_lower8 (x : Nat) : x / 8 <= (orders x).card + (missing8 (x / 8)).card := by
  have sub : ((Icc 1 (x/8)).filter fun m => H (8*m)).image (fun m => 8*m) <= orders x := by
    intro v hv
    obtain h := mem_image.mp hv
    cases h with
    | intro m hm =>
      rw [<- hm.2]
      have hp := mem_filter.mp hm.1
      have bounds := mem_Icc.mp hp.1
      exact mem_filter.mpr (And.intro (mem_Icc.mpr (by omega)) hp.2)
  have card := card_le_card sub
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) h)] at card
  have split := card_filter_add_card_filter_not (s := Icc 1 (x/8)) fun m => H (8*m)
  rw [Nat.card_Icc] at split
  unfold missing8
  omega

theorem AlmostAllEight.density (h : AlmostAllEight) (eps : Real) (he : 0 < eps) :
    Filter.Eventually (fun x : Nat => (1/8 - eps)*x <= (orders x).card) atTop := by
  have lim : Tendsto (fun x : Nat => x / 8) atTop atTop := Nat.tendsto_div_const_atTop (by decide)
  filter_upwards [lim.eventually (h eps he),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 / eps))] with x hx hlarge
  have h1 : ((x/8 : Nat) : Real) <= (orders x).card + (missing8 (x/8)).card := by
    exact_mod_cast orders_lower8 x
  have h2 : (x : Real) <= 8*((x/8 : Nat) : Real) + 8 := by
    exact_mod_cast (show x <= 8*(x/8) + 8 by omega)
  have h3 : 8*((x/8 : Nat) : Real) <= x := by
    exact_mod_cast (show 8*(x/8) <= x by omega)
  change ((missing8 (x/8)).card : Real) <= eps * ((x/8 : Nat) : Real) at hx
  change 2 / eps <= (x : Real) at hlarge
  field_simp at hlarge
  linarith [mul_le_mul_of_nonneg_left h3 he.le]

end Young
