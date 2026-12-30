module
public import OddPart.Weighing

/-! Binary weights and the two small tensor factors from
Young 2612.10047, Lemma 3.1(ii), "Choosing the weight". -/
@[expose] public section
namespace OddPart
open Matrix

def J2 : Sq (Fin 2) := !![0, 1; -1, 0]
def W2 : Sq (Fin 2) := !![1, 1; 1, -1]

theorem skewJ : Skew J2 1 := by
  refine Skew.mk (Weight.mk ?_ ?_) ?_
  . intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  . ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  . ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem symW : Sym W2 2 := by
  refine Sym.mk (Weight.mk ?_ ?_) ?_
  . intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  . ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  . ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem antiJW : Anti J2 W2 := by
  unfold Anti
  ext i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem apartJ : Apart (1 : Sq (Fin 2)) J2 := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

theorem hadW : W2.IsHadamard := by
  have h : Signed W2 := by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel
  constructor
  . exact h.unit
  . rw [conjTranspose_eq_transpose_of_trivial, symW.gram, Fintype.card_fin]
  . rw [conjTranspose_eq_transpose_of_trivial, symW.tr]
    simpa only [symW.tr, Fintype.card_fin] using symW.gram

variable {I : Type} [Fintype I] [DecidableEq I] {R W : Sq I} {c h : Nat}

theorem Pair.symWeight (p : Pair R W c) (n : Fintype.card I = h) : Sym W h := by
  refine Sym.mk (Weight.mk ?_ ?_) p.sym
  . intro i j
    have sq : W i j * W i j = 1 := by simpa using (p.had.apply_mem i j).1
    rcases sq_eq_one_iff.mp (by rw [pow_two]; exact sq : W i j ^ 2 = 1) with e | e
    . exact Or.inr (Or.inl e)
    . exact Or.inr (Or.inr e)
  . simpa only [conjTranspose_eq_transpose_of_trivial, n] using p.had.mul_conjTranspose

theorem Pair.low (p : Pair R W c) :
    Pair ((1 : Sq (Fin 2)) *K R) (W2 *K W) c := by
  refine Pair.mk (by simpa using symOne.kronSkew (I:=Fin 2) p.skew)
    (hadW.kronecker p.had) ?_ (p.anti.kronR (by rw [one_mul, mul_one]))
  rw [kTr, symW.tr, p.sym]

theorem Pair.high (p : Pair R W c) (n : Fintype.card I = h) :
    Pair ((1 : Sq (Fin 2)) *K R + J2 *K W) (W2 *K W) (c+h) := by
  have extra : Skew (J2 *K W) h := by simpa using skewJ.kron (p.symWeight n)
  exact Pair.mk (p.low.skew.add extra (apartJ.kron _ _)
    (p.anti.kronR (by rw [one_mul, mul_one]))) p.low.had p.low.sym
    (p.low.anti.addL (antiJW.kronL rfl))

theorem dyadic (k c : Nat) (hc : c < 2^k) : HasPair (2^k) c := by
  induction k generalizing c with
  | zero =>
    rw [pow_zero] at hc
    rw [show c = 0 by omega, pow_zero]
    have p : Pair (0 : Sq (Fin 1)) 1 0 := by
      refine Pair.mk (Skew.mk (Weight.mk ?_ ?_) ?_) ?_ transpose_one ?_
      . intro i j; left; rfl
      . simp
      . simp
      . have h : Signed (1 : Sq (Fin 1)) := by
          intro i j
          left; rw [Subsingleton.elim i j]; exact Matrix.one_apply_eq _
        constructor
        . exact h.unit
        . simp
        . simp
      . simp [Anti]
    exact Exists.intro _ (Exists.intro _ p)
  | succ k ih =>
    rw [pow_succ'] at hc
    by_cases small : c < 2^k
    . cases ih c small with | intro R h =>
      cases h with | intro W p =>
      exact p.low.exists_fin (by simp [pow_succ'])
    . cases ih (c-2^k) (by omega) with | intro R h =>
      cases h with | intro W p =>
      have high := p.high (Fintype.card_fin _)
      rw [Nat.sub_add_cancel (by omega)] at high
      exact high.exists_fin (by simp [pow_succ'])

/-- The two extra coordinates let one weight both selected mask groups
differently while keeping the small summand on the diagonal blocks. -/
structure Factors (Z Y V : Sq I) (c G : Nat) : Prop where
  small : Skew Z c
  two : Sym Y 2
  full : Sym V G
  had : V.IsHadamard
  zy : Anti Z Y
  zv : Anti Z V
  yv : Y * V = V * Y

theorem factors (p : Pair R W c) (n : Fintype.card I = h) :
    Factors ((J2 *K J2) *K R)
      ((W2 *K (1 : Sq (Fin 2))) *K (1 : Sq I)) ((W2 *K W2) *K W) c (4*h) := by
  have jw : (J2 *K J2) * (W2 *K W2) = (W2 *K W2) * (J2 *K J2) := by
    rw [<- mul_kronecker_mul, <- mul_kronecker_mul, show J2 * W2 = -(W2 * J2) from antiJW,
      kNegL, kNegR, neg_neg]
  refine Factors.mk ?_ ?_ ?_ ((hadW.kronecker hadW).kronecker p.had) ?_
    (p.anti.kronR jw) ?_
  . simpa using (skewJ.kronSkew skewJ).kronSkew p.skew
  . simpa using (symW.kron (symOne (I:=Fin 2))).kron (symOne (I:=I))
  . exact (symW.kron symW).kron (p.symWeight n)
  . exact (antiJW.kronL (by rw [one_mul, mul_one])).kronL (by rw [one_mul, mul_one])
  . simp only [<- mul_kronecker_mul, one_mul, mul_one]

end OddPart
