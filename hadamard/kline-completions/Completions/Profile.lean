import Completions.Truncation

namespace Completions
open Matrix PartialHad

variable {n r : Nat}

theorem corner_pair (X : Matrix (Fin n) (Fin n) Int)
    (B : Matrix (Fin n) (Fin r) Int) (hb : IsSignMat B)
    (rows : forall i j, Ne i j -> dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0)
    (i j : Fin n) (hij : Ne i j) :
    dotProduct (X i) (X j) = -dotProduct (B i) (B j) /\
    dotProduct (X i) (X j)^2 <= (r:Int)^2 := by
  have e := eq_neg_of_add_eq_zero_left (rows i j hij)
  refine And.intro e ?_
  rw [e, neg_sq]
  have h : dotProduct (B i) (B j)^2 <= dotProduct (B i) (B i) * dotProduct (B j) (B j) := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (B i) (B j)
  simpa only [dot_self_sign_fin (hb i), dot_self_sign_fin (hb j), sq] using h

theorem corner_profile (X : Matrix (Fin n) (Fin n) Int)
    (B : Matrix (Fin n) (Fin r) Int) (C : Matrix (Fin r) (Fin r) Int)
    (hb : IsSignMat B)
    (rows : forall i j, Ne i j -> dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0)
    (cols : B.transpose * B + C.transpose * C =
      HSMul.hSMul ((n:Int)+r) (1 : Matrix (Fin r) (Fin r) Int))
    (i : Fin n) :
    (Finset.univ.sum fun j => if i = j then 0 else dotProduct (X i) (X j)^2) =
      (n:Int)*r - sqn (C.mulVec (B i)) := by
  have normId {m : Nat} (A : Matrix (Fin m) (Fin r) Int) :
      sqn (A.mulVec (B i)) = dotProduct ((A.transpose * A).mulVec (B i)) (B i) := by
    rw [sqn, Matrix.dotProduct_mulVec, <- Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
  have h : sqn (B.mulVec (B i)) + sqn (C.mulVec (B i)) = ((n:Int)+r)*r := by
    rw [normId, normId, <- add_dotProduct, <- Matrix.add_mulVec, cols, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, dot_self_sign_fin (hb i)]
  have diag : (r:Int)^2 = Finset.univ.sum fun j : Fin n => if i = j then (r:Int)^2 else 0 := by
    simp
  have he : (Finset.univ.sum fun j => if i = j then 0 else dotProduct (X i) (X j)^2) +
      (r:Int)^2 = sqn (B.mulVec (B i)) := by
    rw [diag, <- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = dotProduct (B j) (B i) * dotProduct (B j) (B i)
    rw [<- sq, dotProduct_comm (B j) (B i)]
    by_cases hij : i = j
    case pos => subst j; simp [dot_self_sign_fin (hb i)]
    case neg => simp [hij, eq_neg_of_add_eq_zero_left (rows i j hij)]
  linarith

theorem corner_row_bound (C : Matrix (Fin r) (Fin r) Int)
    (hc : IsSignMat C) {b : Fin r -> Int} (hb : IsSignVec b) :
    sqn (C.mulVec b) <= (r:Int)^3 := by
  have h : sqn (C.mulVec b) <= Finset.univ.sum (fun _ : Fin r => (r:Int)^2) := by
    unfold sqn dotProduct
    refine Finset.sum_le_sum fun i _ => ?_
    have he : dotProduct (C i) b ^ 2 <= dotProduct (C i) (C i) * dotProduct b b := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) b
    rw [dot_self_sign_fin (hc i), dot_self_sign_fin hb] at he
    simpa only [Matrix.mulVec, sq] using he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

end Completions
