import WithBV.AfterYoung
import Main

#print DirichletLNonvanishingRightOfHalf
#print Review.Lemma1.TeravainenThm11

#check LFunction_ne_zero_of_half_lt_re
#print axioms LFunction_ne_zero_of_half_lt_re
#check ShortKhale.khaleThm11
#print axioms ShortKhale.khaleThm11
#check Young.Published.six_doublings
#print axioms Young.Published.six_doublings
#check Young.Published.prime_targets
#print axioms Young.Published.prime_targets
#check Young.Published.primes_one_mod_64
#print axioms Young.Published.primes_one_mod_64
#check Young.Published.four_doublings
#print axioms Young.Published.four_doublings

section Statements
open Filter Finset
open scoped Classical

variable (hT : Review.Lemma1.TeravainenThm11)
include hT

example : Exists fun d : Real => And (0 < d) <| Filter.Eventually (fun x : Nat =>
    d * x <= ((Icc 1 x).filter fun m => And (Odd m) <|
      Exists fun A : Matrix (Fin (16*m)) (Fin (16*m)) Real => A.IsHadamard).card) atTop :=
  Young.Published.four_doublings hT

example : forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
    (((Icc 1 x).filter fun m => And (Odd m) <| Not <|
      Exists fun A : Matrix (Fin (64*m)) (Fin (64*m)) Real => A.IsHadamard).card : Real)
      <= eps * x) atTop :=
  Young.Published.six_doublings hT

example : forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
    ((((Icc 1 x).filter Nat.Prime).filter fun p => Not <|
      Exists fun A : Matrix (Fin (4096*p)) (Fin (4096*p)) Real => A.IsHadamard).card : Real)
      <= eps * (x / Real.log x)) atTop :=
  Young.Published.prime_targets hT

example : forall eps : Real, 0 < eps -> Filter.Eventually (fun x : Nat =>
    let P := ((Icc 1 x).filter Nat.Prime).filter fun p => Dvd.dvd 64 (p-1)
    ((P.filter fun p => Not <|
      Exists fun A : Matrix (Fin (4*p)) (Fin (4*p)) Real => A.IsHadamard).card : Real)
      <= eps * P.card) atTop :=
  Young.Published.primes_one_mod_64 hT

end Statements
