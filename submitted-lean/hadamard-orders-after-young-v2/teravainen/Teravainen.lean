import Teravainen.Forms
import Teravainen.Transfer

/-! Both transfer arguments and all four after-Young conclusions. -/

open Filter Finset
open scoped Classical

namespace Teravainen

open Review.Almost

theorem width17 (h : CutoffAt 17 (1/32)) : IntermediateWidth :=
  intermediateWidth (replace_of (qpair Young.Sieve.youngLemma51Two)
    (holder1 Young.Sieve.youngLemma52One) (fourth_of (forms17 h)))
    (Review.Combined.model_of_short (ShortKhale.short_of_khaleThm11 ShortKhale.khaleThm11))

open Young Young.Results

theorem four_doublings (h : CutoffAt 17 (1/32)) :
    exists d : Real, 0 < d /\
      Filter.Eventually (fun x : Nat => d * x <= (oddOrders16 x).card) atTop :=
  Young.Review.four_doublings_of_khale (FM.formsHyp_of_transfer (transfer17 h))
    ShortKhale.khaleThm11

theorem six_doublings (h : CutoffAt 17 (1/32)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      ((oddMissing64 x).card : Real) <= eps * x) atTop :=
  (width17 h).six_doublings

theorem prime_targets (h : CutoffAt 17 (1/32)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((primes x).filter fun p => Not (H (4096*p))).card : Real) <=
        eps * (x / Real.log x)) atTop :=
  (width17 h).prime_targets

theorem primes_one_mod_64 (h : CutoffAt 17 (1/32)) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((progression x).filter fun p => Not (H (4*p))).card : Real) <=
        eps * (progression x).card) atTop :=
  (width17 h).primes_one_mod_64

end Teravainen
