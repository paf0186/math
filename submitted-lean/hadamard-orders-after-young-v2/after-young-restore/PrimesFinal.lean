import WithBV.PrimesClosed
import Young.Three.Top

/-! 2612.09452, Appendix A, item B, rows 7 and 8. -/

open Young.Results Filter
open scoped Classical
namespace Young.PrimesReview

theorem prime_targets_final (width : AlmostWidth) :
    forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
      (((primes x).filter fun p => Not (H (4096 * p))).card : Real) <=
        e * (x / Real.log x)) atTop :=
  prime_targets_closed Young.threeLogSmooth width

theorem primes_one_mod_64_final (width : AlmostWidth) :
    forall e : Real, 0 < e -> Filter.Eventually (fun x : Nat =>
      (((progression x).filter fun p => Not (H (4 * p))).card : Real) <=
        e * (progression x).card) atTop :=
  primes_one_mod_64_closed Young.threeLogSmooth width

end Young.PrimesReview
