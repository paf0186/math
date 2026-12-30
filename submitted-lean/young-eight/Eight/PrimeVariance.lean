import Eight.PrimeSupply

/- Young 2612.10047, Section 11. Count only pairs whose product
belongs to the exceptional set. -/
namespace Young.Eight.Primes
open Finset
open scoped Classical

theorem hits_le {F P : Finset Nat} {b : Real}
    (pairs : forall r : Nat, Membership.mem P r ->
      ((F.filter fun m => Dvd.dvd r m).card : Real) <= b * (1/(r : Real))) :
    F.sum (hits P) <= b * recip P := by
  unfold hits recip
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro r hr
  rw [sum_boole]
  exact pairs r hr

theorem variance {F P : Finset Nat} {X : Nat} {b : Real}
    (sub : LE.le F (Icc 1 (2*X))) (pr : forall p : Nat, Membership.mem P p -> p.Prime)
    (size : P.card <= X) (mu : 0 < recip P)
    (pairs : forall r : Nat, Membership.mem P r ->
      ((F.filter fun m => Dvd.dvd r m).card : Real) <= b * (1/(r : Real))) :
    (F.card : Real) * recip P <= 4 * X + 2 * b * recip P := by
  have dev := (sum_le_sum_of_subset_of_nonneg sub (fun m _ _ =>
    sq_nonneg (hits P m - recip P))).trans (divisorVariance (2*X) pr)
  have small : (P.card : Real) <= X := by exact_mod_cast size
  push_cast at dev
  apply le_of_mul_le_mul_right _ mu
  calc
    _ = F.sum (fun _ => (recip P)^2) := by rw [sum_const, nsmul_eq_mul]; ring
    _ <= F.sum (fun m => (hits P m - recip P)^2 + 2 * recip P * hits P m) := by
      apply sum_le_sum
      intro m _
      nlinarith only [sq_nonneg (hits P m)]
    _ <= _ := by
      rw [sum_add_distrib, <- mul_sum]
      linarith only [dev, mul_le_mul_of_nonneg_left small mu.le,
        mul_le_mul_of_nonneg_left (hits_le pairs) mu.le]

theorem rare {F P : Finset Nat} {X : Nat} {w : Real}
    (sub : LE.le F (Icc 1 (2*X))) (pr : forall p : Nat, Membership.mem P p -> p.Prime)
    (size : P.card <= X) (wp : 0 < w) (mass : 64 <= recip P * w)
    (pairs : forall r : Nat, Membership.mem P r ->
      ((F.filter fun m => Dvd.dvd r m).card : Real) <=
        (X * w / 4) * (1/(r : Real))) :
    (F.card : Real) <= X * w := by
  have mu : 0 < recip P := pos_of_mul_pos_left (by linarith : 0 < recip P * w) wp.le
  apply le_of_mul_le_mul_right _ mu
  apply (variance sub pr size mu pairs).trans
  linarith only [mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg X), (show (0 : Real) <= X by positivity)]

end Young.Eight.Primes
