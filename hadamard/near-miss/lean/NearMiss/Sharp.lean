module

public import NearMiss.Bounds
public import NearMiss.Invariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Int

/-! Two-sided bounds on the Gram error at a specified Hamming distance. -/
public section
namespace NearMiss
namespace Sharp

open Finset
variable {n : Nat} {X H : Mat n}

private def err (X H : Mat n) : Mat n :=
  Matrix.of fun i p => if X i p = H i p then 0 else X i p

private def mix (A B : Mat n) (i j : Fin n) : Int :=
  univ.sum fun p => A i p * B j p

private theorem err_eq (hx : IsSign X) (hh : IsSign H) (i p : Fin n) :
    X i p = H i p + 2 * err X H i p := by
  have he : err X H i p = if X i p = H i p then 0 else X i p := rfl
  rw [he]
  rcases hx i p with h | h <;> rcases hh i p with t | t <;> simp [h,t]

private theorem sum_sq (hx : IsSign X) (H : Mat n) (i : Fin n) :
    mix (err X H) (err X H) i i = k X H i := by
  unfold mix k changed
  rw [<- sum_boole (R := Int) (fun p => Ne (X i p) (H i p)) univ]
  apply sum_congr rfl
  intro p _
  by_cases h : X i p = H i p
  case pos => simp [err,h]
  case neg =>
    have hsq : X i p * X i p = 1 := by rcases hx i p with t | t <;> simp [t]
    simp [err,h,hsq]

private theorem parseval (hh : IsHadamard H) (D : Mat n) (i : Fin n) :
    (univ.sum fun j => mix D H i j ^ 2) = n * mix D D i i := by
  have h : (D * H.transpose) * (D * H.transpose).transpose =
      HSMul.hSMul (n : Int) (D * D.transpose) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      <- Matrix.mul_assoc H.transpose H, hh.transpose_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  have he := congrArg (fun M : Mat n => M i i) h
  simpa only [mix, pow_two, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul] using he

private def cross (X H : Mat n) (i j : Fin n) : Int :=
  let D := err X H
  mix D X i j * mix D X j i - 2 * mix D D i j ^ 2

private theorem expand (hx : IsSign X) (hh : IsSign H) (i j : Fin n) :
    (rowDot X i j - rowDot H i j) ^ 2 =
      4 * mix (err X H) H i j ^ 2 + 4 * mix (err X H) H j i ^ 2 +
      8 * cross X H i j := by
  let D := err X H
  have a : rowDot X i j - rowDot H i j =
      2 * mix D H i j + 2 * mix D H j i + 4 * mix D D i j := by
    simp only [rowDot, mix, mul_sum, <- sum_add_distrib, <- sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    change X i p * X j p - H i p * H j p =
      2 * (D i p * H j p) + 2 * (D j p * H i p) + 4 * (D i p * D j p)
    have hi : X i p = H i p + 2 * D i p := err_eq hx hh i p
    have hj : X j p = H j p + 2 * D j p := err_eq hx hh j p
    rw [hi,hj]
    ring
  have b (u v : Fin n) : mix D X u v = mix D H u v + 2 * mix D D u v := by
    simp only [mix, mul_sum, <- sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hv : X v p = H v p + 2 * D v p := err_eq hx hh v p
    rw [hv]
    ring
  have c : mix D D j i = mix D D i j := rowDot_comm D j i
  change _ = 4 * mix D H i j ^ 2 + 4 * mix D H j i ^ 2 +
    8 * (mix D X i j * mix D X j i - 2 * mix D D i j ^ 2)
  rw [a,b,b,c]
  ring

/-- Subtracting the overlap term negates exactly the summands for
which both column indices lie in both error sets. -/
private theorem cross_bound (hx : IsSign X) (H : Mat n) (i j : Fin n) :
    |cross X H i j| <= k X H i * k X H j := by
  have aux (p q : Fin n) :
      |(err X H i p * X j p) * (err X H j q * X i q) -
        2 * ((err X H i p * err X H j p) * (err X H i q * err X H j q))| =
      (err X H i p * err X H i p) * (err X H j q * err X H j q) := by
    by_cases hp : X i p = H i p
    case pos => simp [err,hp]
    by_cases hq : X j q = H j q
    case pos => simp [err,hq]
    have unit (u v : Fin n) : |X u v| = 1 := by
      rcases hx u v with h | h <;> simp [h]
    have square (u v : Fin n) : X u v * X u v = 1 := by
      rcases hx u v with h | h <;> simp [h]
    simp only [err,Matrix.of_apply,ite_eq_right hp,ite_eq_right hq,square,one_mul]
    by_cases hr : X j p = H j p
    case pos => simp only [ite_eq_left hr, mul_zero, zero_mul, sub_zero, abs_mul, unit, one_mul]
    by_cases hs : X i q = H i q
    case pos => simp only [ite_eq_left hs, mul_zero, zero_mul, sub_zero, abs_mul, unit, one_mul]
    simp only [ite_eq_right hr,ite_eq_right hs]
    rw [mul_comm (X i q) (X j q), show forall a : Int, a - 2*a = -a by intro a; ring]
    simp [abs_mul,unit]
  rw [<- sum_sq hx H i, <- sum_sq hx H j]
  simp only [cross,mix,pow_two,sum_mul,mul_sum, <- sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  apply sum_le_sum
  intro p _
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  exact le_of_eq (sum_congr rfl fun q _ => aux q p)

private theorem cross_self (hx : IsSign X) (H : Mat n) (i : Fin n) :
    cross X H i i = -(k X H i ^ 2) := by
  have he : mix (err X H) X i i = mix (err X H) (err X H) i i := by
    apply sum_congr rfl
    intro p _
    by_cases hp : X i p = H i p <;> simp [err,hp]
  unfold cross
  dsimp only
  rw [he,sum_sq hx]
  ring

private theorem total (hx : IsSign X) (hh : IsHadamard H) :
    E X = 8 * (n : Int) * d X H + 8 * (univ.sum fun i => univ.sum (cross X H i)) := by
  have ee : E X = univ.sum (fun i => univ.sum fun j =>
      (rowDot X i j - rowDot H i j) ^ 2) := by
    unfold E offDiag
    apply sum_congr rfl
    intro i _
    rw [<- sum_erase_add _ _ (mem_univ i)]
    simp only [hx.rowDot_self,hh.1.rowDot_self,sub_self,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [hh.rowDot_eq, ite_eq_right (mem_erase.mp hj).1.symm, sub_zero]
  let A := mix (err X H) H
  have hsum : (univ.sum fun i => univ.sum fun j => A i j ^ 2) =
      (n : Int) * d X H := by
    unfold d
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [parseval hh, sum_sq hx]
  have hrev : (univ.sum fun i => univ.sum fun j => A j i ^ 2) =
      (n : Int) * d X H := by rw [sum_comm]; exact hsum
  rw [ee]
  simp only [expand hx hh.1,sum_add_distrib, <- mul_sum]
  unfold A at hsum hrev
  rw [hsum,hrev]
  ring

/-- A refinement records the entire second moment of the row counts. -/
theorem row_bounds (hx : IsSign X) (hh : IsHadamard H) :
    And (8 * d X H * ((n : Int) - d X H) <= E X)
      (E X <= 8 * ((n : Int) * d X H + d X H ^ 2 -
        2 * univ.sum (fun i => k X H i ^ 2))) := by
  have h := fun i j => abs_le.mp (cross_bound hx H i j)
  have upper : offDiag (cross X H) <= offDiag (fun i j => k X H i * k X H j) :=
    offDiag_mono fun i j _ => (h i j).2
  have lower : (univ.sum fun i => univ.sum fun j => -(k X H i * k X H j)) <=
      univ.sum (fun i => univ.sum (cross X H i)) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => (h i j).1
  have hp : (univ.sum fun i => univ.sum fun j => k X H i * k X H j) =
      d X H ^ 2 := by simp only [d,pow_two, <- mul_sum, <- sum_mul]
  rw [offDiag_eq,offDiag_eq] at upper
  simp only [cross_self hx, sum_neg_distrib,hp] at lower upper
  simp only [<- pow_two] at upper
  rw [total hx hh]
  constructor <;> linarith

/-- Energy bounds at the distance to any particular Hadamard matrix. -/
theorem bounds (hx : IsSign X) (hh : IsHadamard H) :
    And (8 * d X H * ((n : Int) - d X H) <= E X)
        (E X <= 8 * d X H * ((n : Int) + d X H - 2)) := by
  have h : d X H <= univ.sum (fun i => k X H i ^ 2) := by
    apply sum_le_sum
    intro i _
    rcases eq_or_ne (k X H i) 0 with he|he
    case inl => simp [he]
    case inr =>
      have h1 : 1 <= k X H i := by have := k_nonneg X H i; omega
      nlinarith
  exact And.intro (row_bounds hx hh).1 (by linarith [(row_bounds hx hh).2])

/-- The minimum is taken over all labelled Hadamard matrices. -/
theorem nearest (hx : IsSign X) (hex : Exists (fun Y : Mat n => IsHadamard Y)) :
    And (8 * minDist X * ((n : Int) - minDist X) <= gramError X)
        (gramError X <= 8 * minDist X * ((n : Int) + minDist X - 2)) := by
  cases (minDist_spec X hex).1 with
  | intro Y hY =>
    rw [<- hY.2, <- E_eq_gramError hx]
    exact bounds hx hY.1

end Sharp
end NearMiss
