import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic

/- Young 2612.10047, Lemma 9.1. Unnormalized Fourier transform. -/
open Finset ZMod
noncomputable section
namespace Young.PrimeOrders.Removal

variable {m : Nat} [NeZero m]

def conv (a d : ZMod m -> Complex) (t : ZMod m) : Complex :=
  univ.sum fun i => a i * d (t-i)

theorem transform_conv (a d : ZMod m -> Complex) (k : ZMod m) :
    dft (conv a d) k = dft a k * dft d k := by
  simp only [dft_apply, conv, smul_eq_mul]
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  apply Fintype.sum_equiv (Equiv.addRight (-i))
  intro t
  change _ = _ * (stdAddChar (-((t + -i)*k)) * d (t + -i))
  rw [show -(t*k) = -(i*k) + -((t + -i)*k) by ring, AddChar.map_add_eq_mul]
  rw [sub_eq_add_neg]
  ring

private theorem inversion (a : ZMod m -> Complex) (j : ZMod m) :
    univ.sum (fun k => dft a k * (starRingEnd Complex) (stdAddChar (-(j*k)))) =
      (m : Complex) * a j := by
  have h := congrFun (dft_dft a) (-j)
  rw [neg_neg, smul_eq_mul] at h
  refine Eq.trans ?_ h
  rw [dft_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_eq_mul, <- AddChar.map_neg_eq_conj, mul_neg, neg_neg, neg_neg, mul_comm j,
    mul_comm]

private theorem sq_cast (z : Complex) :
    ((Norm.norm z ^ 2 : Real) : Complex) = z * (starRingEnd Complex) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem parseval (a : ZMod m -> Complex) :
    univ.sum (fun k => Norm.norm (dft a k) ^ 2) =
      (m : Real) * univ.sum (fun i => Norm.norm (a i) ^ 2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp only [sq_cast]
  have aux (k : ZMod m) :
      (starRingEnd Complex) (dft a k) =
        univ.sum (fun j => (starRingEnd Complex) (stdAddChar (-(j*k))) *
          (starRingEnd Complex) (a j)) := by
    simp only [dft_apply, smul_eq_mul, map_sum, map_mul]
  simp only [aux, mul_sum, <- mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [<- sum_mul, inversion]

theorem conv_energy (a d : ZMod m -> Complex) :
    (univ.sum (fun t => Norm.norm (conv a d t)^2))^2 <=
      (univ.sum (fun i => Norm.norm (a i)^2))^2 *
        univ.sum (fun k => Norm.norm (dft d k)^4) := by
  have data := exists_max_image univ (fun k => Norm.norm (dft d k)^2) univ_nonempty
  refine data.elim fun k hs => ?_
  have hk := hs.1
  have high := hs.2
  have step : univ.sum (fun t => Norm.norm (conv a d t)^2) <=
      univ.sum (fun i => Norm.norm (a i)^2) * Norm.norm (dft d k)^2 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos m) : (0 : Real) < m)
    rw [<- mul_assoc, <- parseval, <- parseval, sum_mul]
    apply sum_le_sum
    intro j hj
    rw [transform_conv, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (high j hj) (sq_nonneg _)
  have t := mul_self_le_mul_self (sum_nonneg fun _ _ => sq_nonneg _) step
  rw [<- sq, <- sq] at t
  refine t.trans ?_
  rw [mul_pow, <- pow_mul]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => Norm.norm (dft d j)^4)
    (fun j _ => by positivity) hk) (sq_nonneg _)

end Young.PrimeOrders.Removal
