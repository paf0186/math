import Young.Widths
import NearMiss.Cutoff

/-! Pass from the integral certificate to the after-Young definition. -/
namespace NearMiss
open Finset

theorem real_order {n : Nat} {H : Mat n} (hn : 0 < n) (hh : IsHadamard H) :
    Young.H n := by
  let A : Matrix (Fin n) (Fin n) Real := Matrix.of fun i j => (H i j : Real)
  refine Exists.intro A ?_
  apply Matrix.IsHadamard.of_mul_conjTranspose
  case hentry =>
    intro i j
    rcases hh.1 i j with h|h <;> simp [A,h,Unitary.mem_iff]
  case hmul =>
    ext i j
    have he := hh.rowDot_eq i j
    unfold rowDot at he
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_apply,
      Matrix.transpose_apply,A,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Fintype.card_fin]
    have h := congrArg (fun x : Int => (x : Real)) he
    by_cases hij : i = j <;> simpa [hij] using h
  case hcard =>
    apply IsRegular.of_ne_zero
    simp [Nat.ne_of_gt hn]

theorem order_of_low_error {n : Nat} {X : Mat n} (hx : IsSign X)
    (hn : 16 <= n) (h4 : Dvd.dvd 4 n) (he : gramError X < 16*(n:Int)) :
    Young.H n := by
  rw [<- E_eq_gramError hx] at he
  by_cases hz : E X = 0
  case pos => exact real_order (by omega) ((Cutoff.zero_iff hx).mp hz)
  cases Cutoff.close hx hn h4 (by have := Cutoff.E_nonneg hx; omega) he with
  | intro H hH => exact real_order (by omega) hH.1

end NearMiss
