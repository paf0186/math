import Completions.Rows
import Young.Widths

namespace Completions
open Matrix PartialHad
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq K]

def stack (A : Matrix I J Int) (Z : Matrix K J Int) : Matrix (Sum I K) J Int :=
  Matrix.of (Sum.elim (fun i => A i) (fun i => Z i))

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq K] in
lemma stack_sign {A : Matrix I J Int} {Z : Matrix K J Int}
    (ha : IsSignMat A) (hz : IsSignMat Z) : IsSignMat (stack A Z) := by
  rintro (i | k) j
  case _ => exact ha i j
  case _ => exact hz k j

lemma energy_nonneg (A : Matrix I J Int) : 0 <= energy A := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split <;> positivity

lemma energy_orth {A : Matrix I J Int} (ha : orth A) : energy A = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split
  case _ => rfl
  case _ h => simp [ha i j h]

theorem stack_energy {A : Matrix I J Int} (ha : orth A) (Z : Matrix K J Int) :
    energy (stack A Z) =
      2 * (Finset.univ.sum fun k => sqn (A.mulVec (Z k))) + energy Z := by
  have h0 := energy_orth ha
  unfold energy at *
  have l (i : I) : stack A Z (Sum.inl i) = A i := rfl
  have r (k : K) : stack A Z (Sum.inr k) = Z k := rfl
  have swap : (Finset.univ.sum fun i => Finset.univ.sum fun k => dotProduct (A i) (Z k) ^ 2) =
      (Finset.univ.sum fun k => Finset.univ.sum fun i => dotProduct (A i) (Z k) ^ 2) :=
    Finset.sum_comm
  simp only [l, r, Fintype.sum_sum_type,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ite_false, Finset.sum_add_distrib]
  rw [h0, zero_add, swap]
  simp only [show forall k i, dotProduct (Z k) (A i) = dotProduct (A i) (Z k) from
    fun _ _ => dotProduct_comm _ _]
  simp only [sqn, Matrix.mulVec, dotProduct, sq]
  ring

lemma sign_mul {a b : Int} (ha : a = 1 \/ a = -1) (hb : b = 1 \/ b = -1) :
    a*b = 1 \/ a*b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

omit [Fintype I] [Fintype J] [DecidableEq I] in
lemma tensor_sign {D : Nat} {H : Matrix (Fin D) (Fin D) Int}
    (hs : IsSignMat H) {X : Matrix I J Int} (hx : IsSignMat X) :
    IsSignMat (H.kronecker X) := fun i j => sign_mul (hs i.1 j.1) (hx i.2 j.2)

omit [Fintype I] [DecidableEq I] in
lemma tensor_dot {D : Nat} (H : Matrix (Fin D) (Fin D) Int) (X : Matrix I J Int)
    (i j : Fin D) (a b : I) :
    dotProduct (H.kronecker X (i,a)) (H.kronecker X (j,b)) =
      dotProduct (H i) (H j) * dotProduct (X a) (X b) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
  change H i k * X a x * (H j k * X b x) = _
  ring

theorem tensor_energy {D : Nat} {H : Matrix (Fin D) (Fin D) Int}
    (hs : IsSignMat H) (ho : orth H) (X : Matrix I J Int) :
    energy (H.kronecker X) = (D:Int)^3 * energy X := by
  have he (i j : Fin D) (a b : I) :
      (if (i,a) = (j,b) then 0 else
        dotProduct (H.kronecker X (i,a)) (H.kronecker X (j,b)) ^ 2) =
      if i = j then (D:Int)^2 * (if a = b then 0 else dotProduct (X a) (X b) ^ 2)
        else 0 := by
    rw [tensor_dot]
    by_cases hij : i = j
    case pos =>
      subst j
      by_cases hab : a = b <;> simp [hab, dot_self_sign_fin (hs i), mul_pow]
    case neg => simp [hij, ho i j hij]
  simp only [energy, Fintype.sum_prod_type, he]
  simp only [<- Finset.ite_sum_zero, <- Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/- Convert the after-Young real Hadamard convention to integer entries. -/
theorem int_hadamard {n : Nat} (hh : Young.H n) :
    _root_.Exists fun X : Matrix (Fin n) (Fin n) Int =>
      IsSignMat X /\ orth X /\ orth X.transpose := by
  cases hh with
  | intro H hH =>
    let X : Matrix (Fin n) (Fin n) Int := Matrix.of fun i j => if H i j = 1 then 1 else -1
    have hx : IsSignMat X := by
      intro i j
      simp only [X, Matrix.of_apply]
      split <;> simp
    have e (i j : Fin n) : (X i j : Real) = H i j := by
      have hs : H i j * H i j = 1 := by simpa using (hH.apply_mem i j).1
      simp only [X, Matrix.of_apply]
      split
      case _ h => simp [h]
      case _ h =>
        have hh : H i j = -1 := by
          apply sub_eq_zero.mp
          exact (mul_eq_zero.mp (show (H i j - 1) * (H i j - -1) = 0 by nlinarith)).resolve_left
            (sub_ne_zero.mpr h)
        simp [hh]
    refine Exists.intro X (And.intro hx (And.intro ?_ ?_))
    case _ =>
      intro i j hij
      have he := congr_fun (congr_fun hH.mul_conjTranspose i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_zero] at he
      simp_rw [<- e] at he
      unfold dotProduct
      exact_mod_cast he
    case _ =>
      intro i j hij
      have he := congr_fun (congr_fun hH.conjTranspose_mul i) j
      simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.smul_apply,
        Matrix.one_apply_ne hij, smul_zero] at he
      simp_rw [<- e] at he
      simp only [dotProduct, Matrix.transpose_apply]
      exact_mod_cast he

end Completions
