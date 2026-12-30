import Completions.Energy

/-! The unrestricted comparison, with no prescribed rows. -/
namespace Completions
open Matrix PartialHad

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def full (B : Matrix I J Int) : Int :=
  Finset.univ.sum fun i => Finset.univ.sum fun j => dotProduct (B i) (B j) ^ 2

omit [DecidableEq I] [DecidableEq J] in
lemma full_transpose (B : Matrix I J Int) : full B = full B.transpose := by
  have expand {R C : Type} [Fintype R] [Fintype C] (M : Matrix R C Int) :
      full M = Finset.univ.sum fun p : Prod R R => Finset.univ.sum fun q : Prod C C =>
        M p.1 q.1 * M p.2 q.1 * (M p.1 q.2 * M p.2 q.2) := by
    simp only [full, Fintype.sum_prod_type, sq, dotProduct, Finset.sum_mul]
    simp only [Finset.mul_sum]
  rw [expand, expand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [transpose_apply]
  ring

omit [DecidableEq J] in
lemma full_energy {B : Matrix I J Int} (hb : IsSignMat B) :
    full B = energy B + (Fintype.card I : Int) * (Fintype.card J : Int)^2 := by
  have splitRow (i : I) : (Finset.univ.sum fun j => dotProduct (B i) (B j)^2) =
      (Finset.univ.sum fun j => if i = j then 0 else dotProduct (B i) (B j)^2)
      + (Fintype.card J : Int)^2 := by
    have diag : (Fintype.card J : Int)^2 =
        Finset.univ.sum fun j : I => if i = j then (Fintype.card J : Int)^2 else 0 := by
      simp
    rw [diag, <- Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    case pos => subst j; simp [dot_self_sign (hb i)]
    case neg => simp [hij]
  simp only [full, splitRow, Finset.sum_add_distrib, energy, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem rectangular_error {B : Matrix I J Int} (hb : IsSignMat B) :
    energy B = energy B.transpose +
      (Fintype.card I : Int) * Fintype.card J * ((Fintype.card I : Int) - Fintype.card J) := by
  have e := full_transpose B
  rw [full_energy hb, full_energy (show IsSignMat B.transpose from fun i j => hb j i)] at e
  linarith

omit [DecidableEq J] in
lemma complement {K : Type} [Fintype K] (X : Matrix I J Int) (B : Matrix I K Int)
    (ho : forall i j, Ne i j -> dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0) :
    energy X = energy B := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split
  case _ => rfl
  case _ h => rw [eq_neg_of_add_eq_zero_left (ho i j h), neg_sq]

theorem corner_error {n r : Nat}
    (X : Matrix (Fin n) (Fin n) Int) (B : Matrix (Fin n) (Fin r) Int)
    (C : Matrix (Fin r) (Fin r) Int) (hb : IsSignMat B) (hc : IsSignMat C)
    (rows : forall i j, Ne i j -> dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0)
    (cols : forall i j, Ne i j -> dotProduct (B.transpose i) (B.transpose j) +
      dotProduct (C.transpose i) (C.transpose j) = 0) :
    energy X = (n:Int)*r*((n:Int)-r) + energy C := by
  rw [complement X B rows, rectangular_error hb, complement B.transpose C.transpose cols,
    rectangular_error hc, Fintype.card_fin, Fintype.card_fin]
  ring

lemma square_bound {r : Nat} {C : Matrix (Fin r) (Fin r) Int} (hc : IsSignMat C) :
    energy C <= (r:Int)^4 := by
  have he : full C <= Finset.univ.sum (fun _ : Fin r =>
      Finset.univ.sum fun _ : Fin r => (r:Int)^2) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C i) (C j)
    have hd : dotProduct (C i) (C j)^2 <= dotProduct (C i) (C i) * dotProduct (C j) (C j) := by
      simpa [dotProduct, sq] using h
    simpa [dot_self_sign_fin (hc i), dot_self_sign_fin (hc j), sq] using hd
  rw [full_energy hc] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  linarith [show 0 <= (r:Int)^3 by positivity]

theorem truncate {n r : Nat} (hh : Young.H (n+r)) (hr : r^2 <= n) :
    _root_.Exists fun X : Matrix (Fin n) (Fin n) Int =>
      IsSignMat X /\ energy X <= (n:Int)^2*r := by
  cases int_hadamard hh with
  | intro H hH =>
    let e : Sum (Fin n) (Fin r) -> Fin (n+r) := finSumFinEquiv
    let l (i : Fin n) := e (Sum.inl i)
    let k (j : Fin r) := e (Sum.inr j)
    let X := H.submatrix l l
    let B := H.submatrix l k
    let C := H.submatrix k k
    have hC : IsSignMat C := fun i j => hH.1 _ _
    have ht : forall (f g : Fin (n+r) -> Int),
        dotProduct (fun i => f (l i)) (fun i => g (l i)) +
        dotProduct (fun j => f (k j)) (fun j => g (k j)) = dotProduct f g := by
      intro f g
      simpa only [dotProduct, Fintype.sum_sum_type, l, k, e] using
        (Equiv.sum_comp (finSumFinEquiv (m := n) (n := r)) (fun a => f a * g a))
    have hrows (i j : Fin n) (hne : Ne i j) :
        dotProduct (X i) (X j) + dotProduct (B i) (B j) = 0 :=
      (ht (H (l i)) (H (l j))).trans
        (hH.2.1 _ _ (finSumFinEquiv.injective.ne (Sum.inl_injective.ne hne)))
    have hcols (i j : Fin r) (hne : Ne i j) : dotProduct (B.transpose i) (B.transpose j)
        + dotProduct (C.transpose i) (C.transpose j) = 0 :=
      (ht (H.transpose (k i)) (H.transpose (k j))).trans
        (hH.2.2 _ _ (finSumFinEquiv.injective.ne (Sum.inr_injective.ne hne)))
    refine Exists.intro X (And.intro (fun i j => hH.1 _ _) ?_)
    rw [corner_error X B C (fun i j => hH.1 _ _) hC hrows hcols]
    have hr' : (r:Int)^2 <= n := by exact_mod_cast hr
    linarith [square_bound hC, mul_le_mul_of_nonneg_right hr' (sq_nonneg (r:Int))]

end Completions
