module

public import Levels.Adjacent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

/-! The distance bound for a square with matching Gram defects.
The square expansion is the one used in Farrell 2612.11970, Theorem 4.2. -/
@[expose] public section
namespace NearMiss.Levels.Peak

open Finset Cutoff
variable {n : Nat} {X Y : Mat n}

private def edit (X Y : Mat n) : Mat n :=
  Matrix.of fun i c => if X i c = Y i c then 0 else Y i c

private def mix (A B : Mat n) (i j : Fin n) : Int :=
  univ.sum fun c => A i c * B j c

private def inner (A B : Mat n) : Int :=
  univ.sum fun i => univ.sum fun c => A i c * B i c

private theorem sign_abs (hx : IsSign X) (i c : Fin n) : |X i c| = 1 := by
  rcases hx i c with h | h <;> simp [h]

private theorem edit_entry (hx : IsSign X) (hy : IsSign Y) (i c : Fin n) :
    Y i c = X i c + 2 * edit X Y i c := by
  rcases hx i c with h | h <;> rcases hy i c with t | t <;> simp [edit, h, t]

private theorem edit_sq (hy : IsSign Y) (i : Fin n) :
    mix (edit X Y) (edit X Y) i i = k X Y i := by
  unfold mix k changed
  rw [<- sum_boole (R := Int) (fun c => Ne (X i c) (Y i c)) univ]
  apply sum_congr rfl
  intro c _
  by_cases hc : X i c = Y i c
  . simp [edit, hc]
  simp only [edit, Matrix.of_apply, ite_eq_right hc, ite_eq_left (show Ne (X i c) (Y i c) from hc)]
  rcases hy i c with h | h <;> simp [h]

private theorem mix_mul (A B : Mat n) (i j : Fin n) :
    mix A B i j = (A * B.transpose) i j := by
  rfl

private theorem mix_symm (A : Mat n) (i j : Fin n) : mix A A i j = mix A A j i := by
  apply sum_congr rfl
  intro c _
  exact mul_comm _ _

private def cross (X Y : Mat n) (i j : Fin n) : Int :=
  mix (edit X Y) Y i j * mix (edit X Y) Y j i - 2 * mix (edit X Y) (edit X Y) i j ^ 2

private theorem expand (hx : IsSign X) (hy : IsSign Y) (i j : Fin n) :
    defect Y i j ^ 2 =
      defect X i j ^ 2 + 4 * mix (edit X Y) X i j ^ 2 + 4 * mix (edit X Y) X j i ^ 2 +
        8 * cross X Y i j + 4 * (defect X i j * mix (edit X Y) X i j) +
        4 * (defect X i j * mix (edit X Y) X j i) +
        8 * (defect X i j * mix (edit X Y) (edit X Y) i j) := by
  let D : Mat n := edit X Y
  have h : defect Y i j = defect X i j +
      (2 * mix D X i j + 2 * mix D X j i + 4 * mix D D i j) := by
    simp only [defect_eq]
    suffices rowDot Y i j = rowDot X i j +
        (2 * mix D X i j + 2 * mix D X j i + 4 * mix D D i j) by linarith only [this]
    simp only [rowDot, mix, mul_sum, <- sum_add_distrib]
    apply sum_congr rfl
    intro c _
    change Y i c * Y j c = X i c * X j c +
      (2 * (D i c * X j c) + 2 * (D j c * X i c) + 4 * (D i c * D j c))
    have hi : Y i c = X i c + 2 * D i c := edit_entry hx hy i c
    have hj : Y j c = X j c + 2 * D j c := edit_entry hx hy j c
    rw [hi, hj]
    ring
  have v (a b : Fin n) : mix D Y a b = mix D X a b + 2 * mix D D a b := by
    simp only [mix, mul_sum, <- sum_add_distrib]
    apply sum_congr rfl
    intro c _
    have hb : Y b c = X b c + 2 * D b c := edit_entry hx hy b c
    rw [hb]
    ring
  change _ = _ + _ + _ + 8 * (mix D Y i j * mix D Y j i - 2 * mix D D i j ^ 2) +
    _ + _ + _
  rw [h, v i j, v j i, mix_symm D j i]
  ring

private theorem cross_bound (hy : IsSign Y) (i j : Fin n) :
    -(k X Y i * k X Y j) <= cross X Y i j := by
  let D : Mat n := edit X Y
  have aux (c f : Fin n) :
      |(D i c * Y j c) * (D j f * Y i f) -
        2 * ((D i c * D j c) * (D i f * D j f))| =
      (D i c * D i c) * (D j f * D j f) := by
    by_cases hc : X i c = Y i c
    . simp [D, edit, hc]
    by_cases hf : X j f = Y j f
    . simp [D, edit, hf]
    have sq (a b : Fin n) : Y a b * Y a b = 1 := by
      rcases hy a b with h | h <;> simp [h]
    simp only [D, edit, Matrix.of_apply, ite_eq_right hc, ite_eq_right hf, sq, one_mul]
    by_cases h : X j c = Y j c
    . simp [h, abs_mul, sign_abs hy]
    by_cases h' : X i f = Y i f
    . simp [h', abs_mul, sign_abs hy]
    simp only [ite_eq_right h, ite_eq_right h']
    rw [mul_comm (Y i f) (Y j f), show forall a : Int, a - 2*a = -a by intro a; ring]
    simp [abs_mul, sign_abs hy]
  apply (abs_le.mp ?_).1
  rw [<- edit_sq hy i, <- edit_sq hy j]
  simp only [cross, mix, pow_two, sum_mul, mul_sum, <- sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro f _
  exact aux f c

private theorem parseval (hy : IsSign Y) :
    (univ.sum fun i => univ.sum fun j => mix (edit X Y) X i j ^ 2) =
      (n:Int) * d X Y + inner (edit X Y) (edit X Y * defect X.transpose) := by
  let D : Mat n := edit X Y
  have hB : X.transpose * X = defect X.transpose + HSMul.hSMul (n : Int) (1 : Mat n) := by
    rw [defect, Matrix.transpose_transpose, sub_add_cancel]
  have h : (D * X.transpose) * (D * X.transpose).transpose =
      HSMul.hSMul (n : Int) (D * D.transpose) + (D * defect X.transpose) * D.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      <- Matrix.mul_assoc X.transpose X, hB, <- Matrix.mul_assoc D, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul]
    exact add_comm _ _
  simp only [d, mul_sum, inner, <- sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi := congrArg (fun M : Mat n => M i i) h
  rw [<- edit_sq hy i, mix_mul]
  change _ = _ + univ.sum (fun j => D i j * (D * defect X.transpose) i j)
  simp_rw [show forall j, D i j * (D * defect X.transpose) i j =
    (D * defect X.transpose) i j * D i j from fun j => mul_comm _ _]
  simpa only [mix_mul, pow_two, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hi

private theorem dot_mix (A D Z : Mat n) :
    (univ.sum fun i => univ.sum fun j => A i j * mix D Z j i) =
      inner D (A.transpose * Z) := by
  unfold mix inner
  simp only [mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro i _
  ring

private theorem energy_identity (hx : IsSign X) (hy : IsSign Y) :
    E Y = E X + 8 * ((n:Int) * d X Y +
      (univ.sum fun i => univ.sum (cross X Y i))) +
        4 * inner (edit X Y) (defect X * Y + Y * defect X.transpose) := by
  let D : Mat n := edit X Y
  let A := defect X
  let B := defect X.transpose
  have hs : A.transpose = A := Matrix.ext fun i j => defect_comm X j i
  have hY : Y = X + HSMul.hSMul (2 : Int) D := Matrix.ext fun i c => edit_entry hx hy i c
  have hfield : A * Y + Y * B =
      HSMul.hSMul (2 : Int) (A * X + A * D + D * B) := by
    have hAXB : A * X = X * B := intertwine X
    rw [hY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, <- hAXB]
    ext i c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hc : inner D (A * Y + Y * B) =
      2 * (inner D (A * X) + inner D (A * D) + inner D (D * B)) := by
    rw [hfield]
    have he (i c : Fin n) : D i c *
        (HSMul.hSMul (2 : Int) (A * X + A * D + D * B) : Mat n) i c =
        2*(D i c * (A * X) i c + D i c * (A * D) i c + D i c * (D * B) i c) := by
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    simp only [inner, he, <- mul_sum, sum_add_distrib]
  have hlinX : (univ.sum fun i => univ.sum fun j => A i j * mix D X i j) =
      inner D (A * X) := by
    rw [sum_comm]
    simp only [show forall i j, A j i = A i j from fun i j => defect_comm X j i]
    rw [dot_mix, hs]
  have hlinD : (univ.sum fun i => univ.sum fun j => A i j * mix D D i j) =
      inner D (A * D) := by
    rw [sum_comm]
    simp only [show forall i j, A j i = A i j from fun i j => defect_comm X j i]
    rw [dot_mix, hs]
  rw [E_defect hx, E_defect hy]
  simp only [expand hx hy, sum_add_distrib, <- mul_sum]
  change _ = _ + _ + 4 * inner D (A * Y + Y * B)
  rw [hc, hlinX, hlinD, dot_mix, hs, sum_comm (f := fun i j => mix D X j i ^ 2)]
  rw [parseval hy]
  ring

private theorem partner_mul (p : Perfect X) (hy : IsSign Y) (i c : Fin n) :
    |(defect X * Y) i c| = 4 := by
  cases p i with | intro j hj
  obtain hz := hj.2.2
  obtain hj := hj.2.1
  rw [Matrix.mul_apply, sum_eq_single j, abs_mul, hj, sign_abs hy, mul_one]
  . intro a _ ha
    rw [hz a ha, zero_mul]
  . simp

private theorem matching_energy (hx : IsSign X) (hr : Perfect X) :
    E X = 16 * (n:Int) := by
  rw [E_defect hx]
  have h (i : Fin n) : (univ.sum fun j => defect X i j ^ 2) = 16 := by
    cases hr i with | intro j hj
    obtain hz := hj.2.2
    obtain hj := hj.2.1
    rw [sum_eq_single j, <- sq_abs, hj]
    . decide
    . intro a _ ha
      simp [hz a ha]
    . simp
  simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The error bound at any specified Hamming distance from a two-axis matching. -/
theorem distance_lower (hx : IsSign X) (hy : IsSign Y)
    (hr : Perfect X) (hc : Perfect X.transpose) :
    16*(n:Int) + 8*d X Y*((n:Int)-4-d X Y) <= E Y := by
  have hc' (i j : Fin n) : |(Y * defect X.transpose) i j| = 4 := by
    convert partner_mul hc hy.transpose j i using 2
    rw [Matrix.mul_apply, Matrix.mul_apply]
    apply sum_congr rfl
    intro c _
    rw [defect_comm X.transpose c j]
    exact mul_comm _ _
  have hbound (i j : Fin n) :
      |(defect X * Y + Y * defect X.transpose) i j| <= 8 := by
    rw [Matrix.add_apply]
    calc
      _ <= |(defect X * Y) i j| + |(Y * defect X.transpose) i j| := abs_add_le _ _
      _ = 8 := by rw [partner_mul hr hy, hc']; decide
  have hinner :
      -8 * d X Y <= inner (edit X Y) (defect X * Y + Y * defect X.transpose) := by
    rw [d_sum, inner, mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro c _
    by_cases h : X i c = Y i c
    . simp [edit, h]
    have hi := abs_le.mp (hbound i c)
    rw [ite_eq_left (show Ne (X i c) (Y i c) from h)]
    change -8 * 1 <= (if X i c = Y i c then 0 else Y i c) *
      (defect X * Y + Y * defect X.transpose) i c
    rw [ite_eq_right h]
    rcases hy i c with e | e <;> rw [e] <;> omega
  have hcross : -(d X Y)^2 <= univ.sum (fun i => univ.sum (cross X Y i)) := by
    rw [d, pow_two, sum_mul, <- sum_neg_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_sum, <- sum_neg_distrib]
    exact sum_le_sum fun j _ => cross_bound hy i j
  rw [energy_identity hx hy, matching_energy hx hr]
  nlinarith only [hinner, hcross]

end NearMiss.Levels.Peak
