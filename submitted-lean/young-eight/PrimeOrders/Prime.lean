import PrimeOrders.Lift

open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders
open Young.Results Young.PrimesReview

def missesPred (x : Nat) := (primes x).filter fun p => Not (Predecessor p)

def FewMisses : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    ((missesPred x).card : Real) <= e * (x / Real.log x)) atTop

theorem count (rare : Rare) : FewMisses := by
  refine (Tuples.widths_scale Six.threeLogSmooth150).elim fun C w => ?_
  have shifted := transfer (ok := fitsAt) @increasing youngLemma51 youngLemma52
    Young.Analytic.siegelWalfisz_li (bvPi_of_bv Young.Analytic.bv) (rareFailures rare)
  intro e ep
  filter_upwards [shifted C e ep] with x h
  refine h.elim fun P hp => hp.elim fun S hs => ?_
  have sp := hs.1
  have aux := hs.2.1
  have low := hs.2.2.1
  have high := hs.2.2.2
  let k := Tuples.scale C x
  let D := (primes x).filter fun p => ((divisors P p).card : Real) < S
  let T := SDiff.sdiff (missesPred x) D
  have main : (T.card : Real)*S <= S*(e/2*(x/Real.log x)) := by
    calc
      _ = T.sum (fun _ => S) := by simp
      _ <= T.sum (fun p => ((badFor fitsAt P k p).card : Real)) := by
        apply sum_le_sum
        intro p pt
        have mt := mem_sdiff.mp pt
        have pm := mem_filter.mp mt.1
        have pr := mem_filter.mp pm.1
        have eq : badFor fitsAt P k p = divisors P p := by
          apply filter_true_of_mem
          intro r hr use
          exact pm.2 (construct (w x) pr.2 (mem_Icc.mp pr.1).2 (aux r (mem_filter.mp hr).1) use)
        rw [eq]
        exact le_of_not_gt fun lt => mt.2 (mem_filter.mpr (And.intro pm.1 lt))
      _ <= (primes x).sum (fun p => ((badFor fitsAt P k p).card : Real)) :=
        sum_le_sum_of_subset_of_nonneg
          (sdiff_subset.trans (filter_subset _ _)) (fun _ _ _ => by positivity)
      _ <= _ := high
  have bound : (T.card : Real) <= e/2*(x/Real.log x) :=
    le_of_mul_le_mul_right (by rwa [mul_comm S] at main) sp
  have size : ((missesPred x).card : Real) <= (T.card : Real) + D.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := missesPred x) (t := D))
  change (D.card : Real) <= _ at low
  linarith only [size, low, bound]

def Almost (Q : Nat -> Prop) (a : Nat) : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
    let S := (primes x).filter Q
    ((S.filter fun p => Not (H (a*p))).card : Real) <= e*S.card) atTop

theorem relative {Q : Nat -> Prop} {a : Nat} (few : FewMisses)
    (incl : forall p : Nat, Dvd.dvd 64 (p-1) -> Q p)
    (ok : forall p : Nat, p.Prime -> Q p -> Predecessor p -> H (a*p)) :
    Almost Q a := by
  refine Young.Analytic.progressionCount.elim fun c hc => ?_
  intro e ep
  have cp := hc.1
  filter_upwards [few (e*c) (by positivity), hc.2] with x h hpc
  let S := (primes x).filter Q
  have sub : (progression x).card <= S.card := by
    apply card_le_card
    intro p hp
    have m := mem_filter.mp hp
    exact mem_filter.mpr (And.intro m.1 (incl p m.2))
  rw [mul_assoc] at h
  refine le_trans ?_ (h.trans
    (mul_le_mul_of_nonneg_left (hpc.trans (Nat.cast_le.mpr sub)) ep.le))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  have pm := mem_filter.mp hp
  have ms := mem_filter.mp pm.1
  exact mem_filter.mpr (And.intro ms.1 fun yes =>
    pm.2 (ok p (mem_filter.mp ms.1).2 ms.2 yes))

theorem order64 (few : FewMisses) : Almost (fun _ => True) 64 := by
  apply relative few (fun _ _ => True.intro)
  intro p pr _ good
  apply primeOrder (b := 1) pr good (by decide)
  refine good.elim fun j hj => hj.elim fun m hm => ?_
  rw [hm.2.1]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 1 <= j+1)) _

theorem order16 (few : FewMisses) : Almost (fun p => Dvd.dvd 4 (p-1)) 16 := by
  apply relative few (fun _ h => dvd_trans (by decide : Dvd.dvd 4 64) h)
  exact fun _ pr div good => primeOrder (b := 2) pr good (by decide) div

theorem order4 (few : FewMisses) : Almost (fun p => Dvd.dvd 8 (p-1)) 4 := by
  apply relative few (fun _ h => dvd_trans (by decide : Dvd.dvd 8 64) h)
  exact fun _ pr div good => primeOrder (b := 3) pr good (by decide) div

end Young.PrimeOrders
