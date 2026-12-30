import TeraSieve.Depth
import TeraSieve.Euler
import Teravainen.Count

/-! Untwisted version of arXiv:2610.03707v2, Lemma 6.2,
with an explicit common factor and exponential error. -/

open Finset Real
noncomputable section
namespace Teravainen.Sieve

variable {k N : Nat} {x : Int} {e X w z : Real} {t : Vertex k -> Real}

def geomCost (k : Nat) : Real := ((k : Real)+1) * 2^k * ((k : Real)+1)^(k+1)

def sieveCost (k : Nat) : Real := 2 + geomCost k

lemma sieveCost_pos (k : Nat) : 0 < sieveCost k := by unfold sieveCost geomCost; positivity

lemma edge_le (k : Nat) (x : Int) (N : Nat) :
    N * edge k N <= geomCost k * (region k x N).card := by
  have h := mul_le_mul_of_nonneg_left (cubes_lower k x N)
    (show 0 <= geomCost k by unfold geomCost; positivity)
  apply le_trans _ h
  unfold geomCost edge
  rw [div_pow, mul_pow]
  exact le_of_eq (by field_simp; ring)

lemma sieve_error (hL : threshold k (size k) <= rootLog X)
    (hN : exp (rootLog X ^ 10 / 2) <= N) (x : Int) :
    cutoff X ^ size k * (2 * (region k x N).card *
      tail ((size k : Real) * (1 + log (cutoff X))) (depth (rootLog X)) +
        remainder k N (depth (rootLog X)) (cutoff X)) <=
    sieveCost k * exp (-(rootLog X ^ 8)) * (region k x N).card := by
  let L := rootLog X
  let K := depth L
  let R := exp L
  let D := exp (-(L^8))
  let M : Real := (region k x N).card
  have hd : 0 <= D := (exp_pos _).le
  have hm : 0 <= M := Nat.cast_nonneg _
  have first : R ^ size k * (2 * M * tail ((size k : Real) * (1 + log R)) K) <= 2 * D * M := by
    rw [mul_left_comm, mul_right_comm 2 D M]
    exact mul_le_mul_of_nonneg_left (tail_est hL) (by positivity)
  have second : R ^ size k * remainder k N K R <= geomCost k * D * M := by
    unfold remainder
    rw [<- mul_assoc]
    refine (mul_le_mul_of_nonneg_right (depth_est hL hN) (edge_nonneg _ _)).trans ?_
    rw [mul_assoc, mul_comm (geomCost k), mul_assoc]
    exact mul_le_mul_of_nonneg_left (edge_le k x N) hd
  rw [mul_add, sieveCost, add_mul, add_mul]
  exact add_le_add first second

/-- The untwisted product in (6.9) for arbitrary real levels in [1,z]. -/
theorem local_estimate (hX : start k (size k) <= X) (hx : 0 <= x)
    (he : 0 < e) (hN : X ^ (1/2 + e) <= (N : Real))
    (hz : 1 <= z) (hzc : z <= cutoff X) (ht : forall v, 1 <= t v)
    (htz : forall v, t v <= z) :
    |mix (Ioc x (x + N)) (fun v => model (t v)) - (region k x N).card * localProd z t| <=
      sieveCost k * exp (-(log X ^ (4/5 : Real))) * (region k x N).card := by
  have h1 : 1 <= X := by linarith [(start_three k (size k)).trans hX]
  rw [<- error_pow h1]
  exact (model_est hx N (depth (rootLog X)) hz hzc ht htz).trans
    (sieve_error (ge_threshold hX) (length_ge he h1 hN) x)

/-- Equation (6.7) at equal cutoffs, without a term of order 1/w. -/
theorem equal_cutoffs (hX : start k (size k) <= X) (hx : 0 <= x)
    (he : 0 < e) (hN : X ^ (1/2 + e) <= (N : Real))
    (hw : 1 <= w) (hwc : w <= cutoff X) :
    |mix (Ioc x (x + N)) (fun _ : Vertex k => model w) - (region k x N).card * common k w| <=
      sieveCost k * exp (-(log X ^ (4/5 : Real))) * (region k x N).card := by
  rw [<- constant_prod]
  exact local_estimate hX hx he hN hw hwc (fun _ => hw) (fun _ => le_rfl)

/-- Equation (6.7) with q = 1. The common factor is nonnegative by
`common_nonneg` and bounded in terms of k alone by `common_bound`. -/
theorem untwisted (hX : start k (size k) <= X) (hx : 0 <= x)
    (he : 0 < e) (hN : X ^ (1/2 + e) <= (N : Real))
    (hw : 1 <= w) (hwz : w <= z) (hzc : z <= cutoff X)
    (hwt : forall v, w <= t v) (htz : forall v, t v <= z) :
    |mix (Ioc x (x + N)) (fun v => model (t v)) - (region k x N).card * common k w| <=
      (sieveCost k * exp (-(log X ^ (4/5 : Real))) + eulerCost k * (common k w / w)) *
        (region k x N).card := by
  have hl := local_estimate hX hx he hN (hw.trans hwz) hzc (fun v => hw.trans (hwt v)) htz
  rw [add_mul]
  refine (abs_sub_le _ ((region k x N).card * localProd z t) _).trans (add_le_add hl ?_)
  rw [<- mul_sub, abs_mul, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (euler_est hw hwz hwt) (Nat.cast_nonneg _)

end Teravainen.Sieve
