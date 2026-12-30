import WithBV.Published
import WithBV.Four.FourPublished
import WithBV.ShortKhale.GRH

/-! The companion results from Teravainen, arXiv:2610.03707v2, Theorem 1.1. -/

open Filter Finset
open scoped Classical

namespace Young.Published
open Results

theorem six_doublings (hT : _root_.Review.Lemma1.TeravainenThm11) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      ((oddMissing64 x).card : Real) <= eps * x) atTop :=
  _root_.Review.Combined.six_doublings_two hT ShortKhale.khaleThm11

theorem prime_targets (hT : _root_.Review.Lemma1.TeravainenThm11) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((primes x).filter fun p => Not (H (4096*p))).card : Real) <=
        eps * (x / Real.log x)) atTop :=
  _root_.Review.Combined.prime_targets_two hT ShortKhale.khaleThm11

theorem primes_one_mod_64 (hT : _root_.Review.Lemma1.TeravainenThm11) :
    forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
      (((progression x).filter fun p => Not (H (4*p))).card : Real) <=
        eps * (progression x).card) atTop :=
  _root_.Review.Combined.primes_one_mod_64_two hT ShortKhale.khaleThm11

theorem four_doublings (hT : _root_.Review.Lemma1.TeravainenThm11) :
    Exists fun d : Real => And (0 < d) <|
      Filter.Eventually (fun x : Nat => d * x <= (oddOrders16 x).card) atTop :=
  Review.four_doublings_two_theorems hT ShortKhale.khaleThm11

end Young.Published
