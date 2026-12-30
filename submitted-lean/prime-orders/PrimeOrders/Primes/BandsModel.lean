import PrimeOrders.Primes.BandsLevel

/- Comparison with the exponential in (10) of the primes paper.
   Bounding the sum of the differences between 1/(p-2)
   and 1/(p-1) by one suffices for absolute constants. -/
open Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes.Bands

variable {X : Nat} {T : Finset Nat}

private def major (p : Nat) : Real := 1 / ((p : Real) - 2)

private theorem major_sum (h : SieveSet X T) : T.sum major <= 1 + massT T := by
  let N := T.sup id + 3
  have big : 3 <= N := Nat.le_add_left _ _
  have sub : T <= Ico 3 N := by
    intro p hp
    have ps : p <= T.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr (And.intro (large_prime h p hp) (by unfold N; omega))
  have next (p : Nat) : major (p+1) = weight p := by
    unfold major weight
    push_cast
    ring
  have pos : 0 <= major N := by
    have : (3 : Real) <= N := by exact_mod_cast big
    exact div_nonneg zero_le_one (by linarith)
  have total : T.sum major - T.sum weight <= 1 := by
    rw [<- sum_sub_distrib]
    calc
      _ = T.sum (fun p => -major (p+1) - -major p) := by
        apply sum_congr rfl
        intro p _
        rw [next]
        ring
      _ <= (Ico 3 N).sum (fun p => -major (p+1) - -major p) := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro p hp _
        have low : (3 : Real) <= p := by exact_mod_cast (mem_Ico.mp hp).1
        rw [neg_sub_neg, next, major, weight]
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ = -major N - -major 3 := sum_Ico_sub (fun p => -major p) big
      _ <= 1 := by
        rw [show major 3 = 1 by norm_num [major]]
        linarith
  exact sub_le_iff_le_add.mp total

private theorem factor_lower {p : Nat} (hp : 3 <= p) :
    Real.exp (-major p) <= 1 - weight p := by
  have low : (3 : Real) <= p := by exact_mod_cast hp
  have pos : 0 < (p : Real) - 2 := by linarith
  have one : 0 < (p : Real) - 1 := by linarith
  have mp : 0 < major p := by unfold major; positivity
  rw [Real.exp_neg, <- one_div]
  calc
    _ <= 1 / (major p + 1) :=
      one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)
    _ = 1 - weight p := by
      unfold major weight
      field_simp
      ring

theorem exponential_bounds (h : SieveSet X T) :
    Real.exp (-1) * Real.exp (-massT T) <= survive T weight /\
    survive T weight <= Real.exp (-massT T) := by
  constructor
  . rw [<- Real.exp_add]
    calc
      _ <= Real.exp (-T.sum major) := Real.exp_le_exp.mpr (by linarith [major_sum h])
      _ = T.prod (fun p => Real.exp (-major p)) := by rw [<- Real.exp_sum, sum_neg_distrib]
      _ <= survive T weight := by
        unfold survive
        gcongr with p hp
        exact factor_lower (large_prime h p hp)
  . change T.prod (fun p => 1 - weight p) <= Real.exp (-T.sum weight)
    rw [<- sum_neg_distrib, Real.exp_sum]
    have nonneg : forall p, Membership.mem T p -> 0 <= 1 - weight p :=
      fun p hp => sub_nonneg.mpr (good_weight h p hp).2
    have bound (p : Nat) : 1 - weight p <= Real.exp (-weight p) := by
      linarith only [Real.add_one_le_exp (-weight p)]
    gcongr with p hp
    all_goals first | exact nonneg | apply bound

theorem model_bounds {n : Nat} {U E : Family} (h : SieveSet X T)
    (b : Bounds X T (spent n) (lossSum n) U E) :
    (Real.exp (-1) / 2) * Real.exp (-massT T) <= poly (Max.max U E) weight /\
    poly U weight <= 2 * Real.exp (-massT T) := by
  have estimate := b.approx weight b.model
  have pos := (survive_nonneg b.model).trans estimate.2
  have e := exponential_bounds h
  have loss := b.loss.trans (mul_le_mul_of_nonneg_right (loss_le n) pos)
  rw [poly_union b.separate]
  constructor
  . linarith only [loss, pos, e.1, estimate.2]
  . linarith only [loss, pos, e.2, estimate.1]

end Young.PrimeOrders.Primes.Bands
