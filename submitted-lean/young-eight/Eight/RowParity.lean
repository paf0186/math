import Eight.RowTools

/- Young 2612.10047, Sections 4.5 and 7.1. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

variable {I X : Type} [Fintype I]

private def TwiceInt (x : Real) := Exists fun z : Int => x = z + (z : Real)

private theorem twice_sum {f : I -> Real} (h : forall i, TwiceInt (f i)) :
    TwiceInt (univ.sum f) := by
  refine Exists.intro (univ.sum fun i => (h i).choose) ?_
  rw [Int.cast_sum, <- sum_add_distrib]
  exact sum_congr rfl fun i _ => (h i).choose_spec

private theorem twice_sq {a : Real} (ha : Second.Entry a) : TwiceInt (a^2-a) := by
  rcases ha with h | h
  . exact Exists.intro 0 (by simp [h])
  have sq1 : a^2 = 1 := by simpa [pow_two] using h.1
  rcases sq_eq_one_iff.mp sq1 with eq | eq
  . exact Exists.intro 0 (by simp [eq])
  . exact Exists.intro 1 (by norm_num [eq])

private theorem overlap {A B : I -> Real} (a : forall i, Second.Entry (A i))
    (b : forall i, Second.Entry (B i)) (h : (univ.sum fun i => A i * B i) = 0) :
    TwiceInt (univ.sum fun i => A i ^ 2 * B i ^ 2) := by
  have t := twice_sum (fun i => twice_sq ((a i).mul (b i)))
  simpa only [sum_sub_distrib, h, sub_zero, mul_pow] using t

variable [DecidableEq I] [DecidableEq X] {n : Nat} {f : I -> X -> Prop}

theorem even_hits (hn : 0 < n) (pat : Pattern n f) {x y : X} (hne : Ne x y) :
    Even (univ.sum fun i => if f i x /\ f i y then (1 : Int) else 0) := by
  cases pat with | intro W h =>
  cases h with | intro lab h =>
  have gram := columnGram (Nat.cast_ne_zero.mpr hn.ne') h.1
  have sign := h.2.1
  have inc := h.2.2
  let a (i j : I) := if lab j = x then W i j ^ 2 else 0
  let b (i j : I) := if lab j = y then W i j ^ 2 else 0
  have col (j k : I) : TwiceInt (univ.sum fun i => a i j * b i k) := by
    by_cases e : lab j = x
    . by_cases d : lab k = y
      . have ne : Ne j k := fun eq => hne (e.symm.trans ((congrArg lab eq).trans d))
        have g : (univ.sum fun i => W i j * W i k) = 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply, ne] using
            congrArg (fun M : Matrix I I Real => M j k) gram
        simp only [a, b, e, d, ite_true]
        exact overlap (fun i => sign i j) (fun i => sign i k) g
      . exact Exists.intro 0 (by simp [b,d])
    . exact Exists.intro 0 (by simp [a,e])
  have t := twice_sum (fun j => twice_sum (col j))
  have eq : (Int.cast (univ.sum fun i => if f i x /\ f i y then (1 : Int) else 0) : Real) =
      univ.sum fun j => univ.sum fun k => univ.sum fun i => a i j * b i k := by
    rw [Int.cast_sum]
    calc
      _ = univ.sum fun i => (univ.sum (a i)) * (univ.sum (b i)) := by
        apply sum_congr rfl
        intro i _
        unfold a b
        rw [inc, inc]
        by_cases hx : f i x <;> by_cases hy : f i y <;> simp [hx,hy]
      _ = _ := by
        simp only [sum_mul, mul_sum]
        conv_rhs => rw [sum_comm]
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
  cases t with | intro z hz =>
  exact Exists.intro z (by exact_mod_cast eq.trans hz)

end Young.Eight.Rows
