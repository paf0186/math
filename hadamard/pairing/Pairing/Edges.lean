import Pairing.Fill

open Matrix
namespace Young.Matching

variable {J L : Type} [Fintype L] [DecidableEq L] {S : J -> Finset L}
  {p : Matching S} (u : Orientation p)

def reverse : Orientation p :=
  Subtype.mk (fun i => !(u.val i)) (fun i => congrArg Bool.not (u.property i))

theorem reverse_sign (i : J) : sign (reverse u) i = -sign u i := by
  refine Eq.trans ?_ (sign_flip u i)
  exact congrArg (fun b : Bool => if b then (-1 : Real) else 1) (u.property i).symm

theorem reverse_signed [DecidableEq J] : signed (reverse u) = -signed u := by
  ext i j
  by_cases h : p.val i = j <;> simp [signed, reverse_sign, h]

end Young.Matching

namespace Young.Witness

open Matching

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {N b : Nat} {S : J -> Finset L} {w : Witness N S} {U V : Matrix J J Real}
  {p : Matching S} (u : Orientation p)

theorem reverse_iff (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) :
    (w.fill (reverse u) U V).IsHadamard <-> (w.fill u U V).IsHadamard := by
  rw [fill_iff _ pos rows a d, fill_iff _ pos rows a d]
  simp only [K, reverse_signed, neg_mul, mul_neg, neg_inj]

/-- The only unknown for this edge is the product of the two row signs. -/
def edge (w : Witness N S) (p : Matching S) (U V : Matrix J J Real)
    (i j : J) (t : Real) : Prop :=
  let X := w.W * U
  let Y := w.W * V
  And ((X * X.transpose) i j + t * (Y * Y.transpose) (p.val i) (p.val j) =
    if i = j then (Fintype.card J : Real) else 0)
    ((X * Y.transpose) i (p.val j) + t * (X * Y.transpose) j (p.val i) = 0)

private theorem dot (w : Witness N S) (U V : Matrix J J Real) (i j : J) :
    let X := w.W * U
    let Y := w.W * V
    let A := w.fill u U V
    (A * A.transpose) i j = (X * X.transpose) i j +
      sign u i * sign u j * (Y * Y.transpose) (p.val i) (p.val j) +
      (sign u j * (X * Y.transpose) i (p.val j) +
       sign u i * (X * Y.transpose) j (p.val i)) := by
  dsimp only
  have outer (A B : Matrix J J Real) (a b : J) : (A * B.transpose) a b =
      Finset.univ.sum (fun k => A a k * B b k) := rfl
  simp only [outer, Finset.mul_sum, <- Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [fill, Matrix.add_apply, Matrix.add_apply, Matrix.mul_assoc, act, act]
  ring

private theorem split_signs (x y a d s t z : Real) (ht : t * t = 1) :
    And (x + s * t * y + (t * a + s * d) = z)
        (x + -s * -t * y + (-t * a + -s * d) = z) <->
    And (x + s * t * y = z) (a + s * t * d = 0) := by
  have eq : t * (a + s * t * d) = t * a + s * d := by
    calc
      _ = t * a + s * d * (t * t) := by ring
      _ = _ := by rw [ht, mul_one]
  have nt : Not (t = 0) := by intro h; simp [h] at ht
  constructor
  case mp =>
    intro h
    refine And.intro (by linarith [h.1, h.2]) ?_
    apply (mul_eq_zero.mp (show t * (a + s * t * d) = 0 by rw [eq]; linarith [h.1, h.2])).resolve_left nt
  case mpr =>
    intro h
    rw [h.2, mul_zero] at eq
    constructor <;> linarith [h.1]

private theorem row_test (a : w.Blocks U) (d : w.Blocks V) :
    (w.fill u U V).IsHadamard <->
      forall i j, (w.fill u U V * (w.fill u U V).transpose) i j =
        if i = j then (Fintype.card J : Real) else 0 := by
  let A := w.fill u U V
  have s (i j : J) : Membership.mem (unitary Real) (A.transpose i j) := fill_sign u a d j i
  rw [<- isHadamard_transpose_iff, hadamard_columns s, transpose_transpose, <- Matrix.ext_iff]
  simp [A, Matrix.one_apply]

theorem edge_iff (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) :
    (w.fill u U V).IsHadamard <->
      forall i j, w.edge p U V i j (sign u i * sign u j) := by
  have both : (w.fill u U V).IsHadamard <->
      And (w.fill u U V).IsHadamard (w.fill (reverse u) U V).IsHadamard :=
    Iff.intro (fun h => And.intro h ((reverse_iff u pos rows a d).mpr h)) And.left
  rw [both, row_test u a d, row_test (reverse u) a d, <- forall_and]
  apply forall_congr'
  intro i
  rw [<- forall_and]
  apply forall_congr'
  intro j
  rw [dot, dot, reverse_sign, reverse_sign]
  exact split_signs _ _ _ _ _ _ _ (by simpa using (sign_unit u j).1)

end Young.Witness
