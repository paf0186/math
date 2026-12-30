import OddPart.Seed
import ButsonTowers.ShortIntervalPacketCorrelations
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/- Young 2612.10047, Sections 6.1 and 7.2. -/
noncomputable section
namespace Young.Eight.Rows
open OddPart Finset Matrix ButsonTowers.ShortIntervalPacket

variable {I : Type} {l m : Nat} [NeZero l]
  (V : ZMod l -> Matrix I I Rat) (r : ZMod m)

def shifted : Matrix (Prod (ZMod m) I) (Prod (ZMod m) I) Rat :=
  univ.sum fun t : ZMod l => Matrix.of fun i j =>
    if j.1 = i.1 + r + (t.val : ZMod m) then V t j.2 i.2 else 0

theorem shifted_at (le : l <= m) (x : ZMod m) (i : I) (t : ZMod l) (j : I) :
    shifted V r (x,i) (x+r+t.val,j) = V t j i := by
  rw [shifted, Matrix.sum_apply, sum_eq_single t]
  . simp
  . intro u _ ne
    have diff : Ne (t.val : ZMod m) (u.val : ZMod m) := by
      intro e
      have h := congrArg ZMod.val e
      rw [ZMod.val_natCast_of_lt ((ZMod.val_lt t).trans_le le),
        ZMod.val_natCast_of_lt ((ZMod.val_lt u).trans_le le)] at h
      exact ne (ZMod.val_injective l h.symm)
    simp only [Matrix.of_apply, add_right_inj, ite_eq_right diff]
  . simp

theorem shifted_ne_iff (le : l <= m) (x : ZMod m) (i : I) (y : ZMod m) (j : I) :
    Ne (shifted V r (x,i) (y,j)) 0 <->
      Exists fun t : ZMod l => y = x+r+t.val /\ Ne (V t j i) 0 := by
  constructor
  . intro nz
    by_contra none
    apply nz
    rw [shifted, Matrix.sum_apply]
    apply sum_eq_zero
    intro t _
    by_cases e : y = x+r+t.val
    . have z : V t j i = 0 := by
        by_contra ne
        exact none (Exists.intro t (And.intro e ne))
      simp [z]
    . simp only [Matrix.of_apply, ite_eq_right e]
  . rintro h
    cases h with | intro t p =>
    rw [p.1, shifted_at V r le]
    exact p.2

variable [Fintype I] [DecidableEq I]

private theorem lag (d : ZMod m)
    (energy : univ.sum (fun t => (V t)^T * V t) = (2*(l:Rat)) .* (1 : Matrix I I Rat))
    (lags : forall t, Ne t 0 -> forward V t = 0) :
    (univ.sum fun t : ZMod l => univ.sum fun u : ZMod l =>
      if d = -(t.val : ZMod m) + u.val then (V t)^T * V u else 0) =
      if d = 0 then (2*(l:Rat)) .* (1 : Matrix I I Rat) else 0 := by
  let f := AddMonoidAlgebra.mapDomainRingHom (Matrix I I Rat)
    (Int.castRingHom (ZMod m)).toAddMonoidHom
  have e := congrArg (fun p => (f p).coeff d) (series_gram_of_lags V _ energy lags)
  simp only [adjointSeries, series, Finset.sum_mul, Finset.mul_sum,
    AddMonoidAlgebra.single_mul_single, map_sum] at e
  rw [sum_comm]
  simpa [f, AddMonoidAlgebra.mapDomainRingHom, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.single_apply] using e

theorem shifted_gram [NeZero m]
    (energy : univ.sum (fun t => (V t)^T * V t) = (2*(l:Rat)) .* (1 : Matrix I I Rat))
    (lags : forall t, Ne t 0 -> forward V t = 0) :
    shifted V r * (shifted V r)^T = (2*(l:Rat)) .* (1 : Matrix (Prod (ZMod m) I) _ Rat) := by
  apply Matrix.ext
  intro (x,i) (y,j)
  have e := congrArg (fun M : Matrix I I Rat => M i j) (lag V (x-y) energy lags)
  rw [shifted, Matrix.transpose_sum, Finset.sum_mul, Matrix.sum_apply]
  simp only [Matrix.sum_apply] at e
  refine Eq.trans ?_ (e.trans ?last)
  case last =>
    by_cases he : x = y
    . subst y; simp [Matrix.one_apply]
    . simp [he, sub_ne_zero.mpr he]
  apply sum_congr rfl
  intro t _
  rw [Finset.mul_sum, Matrix.sum_apply]
  apply sum_congr rfl
  intro u _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [sum_eq_single (x+r+t.val)]
  . have iff : x+r+t.val = y+r+u.val <-> x-y = -(t.val : ZMod m)+u.val := by
      constructor
      . intro eq
        calc
          _ = (x+r+t.val) - (y+r+t.val) := by abel
          _ = _ := by rw [eq]; abel
      . intro eq
        calc
          _ = (x-y) + (y+r+t.val) := by abel
          _ = _ := by rw [eq]; abel
    by_cases he : x-y = -(t.val : ZMod m)+u.val
    . simp only [ite_true, iff, he, Matrix.mul_apply, Matrix.transpose_apply]
    . simp only [ite_true, iff, he, ite_false, mul_zero, sum_const_zero, Matrix.zero_apply]
  . intro z _ ne
    simp only [ite_eq_right ne, zero_mul, sum_const_zero]
  . simp

end Young.Eight.Rows
