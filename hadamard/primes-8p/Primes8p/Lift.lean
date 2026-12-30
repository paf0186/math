import Primes8p.Basic
import Young.Auxiliary

/-!
Kline, Zenodo 24597897 v0.1.0, Theorem 1 and Definition 3, in the odd
prime case. The construction follows Burdette and Nicoara,
arXiv:2612.25699v3, Section 5, "Lifting the rectangle".
-/

open Matrix

namespace Young.Primes8p

set_option autoImplicit false

private noncomputable def walsh : Matrix Bool Bool Real :=
  Matrix.of fun a b => if a && b then -1 else 1

private theorem walsh_unit (a b : Bool) : Membership.mem (unitary Real) (walsh a b) := by
  cases a <;> cases b <;> constructor <;> norm_num [walsh]

private theorem walsh_symm : transpose walsh = walsh := by
  ext a b
  cases a <;> cases b <;> rfl

private theorem walsh_sq :
    walsh * walsh = HSMul.hSMul (2 : Real) (1 : Matrix Bool Bool Real) := by
  ext a b
  cases a <;> cases b <;>
    norm_num [walsh, Matrix.mul_apply, Fintype.sum_bool, Matrix.smul_apply, Matrix.one_apply]

private theorem tensorGram {A : Type} [Fintype A] [DecidableEq A]
    {P : Matrix A A Real} {w : Real}
    (h : P * transpose P = HSMul.hSMul w (1 : Matrix A A Real)) :
    kronecker P walsh * transpose (kronecker P walsh) =
      HSMul.hSMul (w * 2) (1 : Matrix (Prod A Bool) (Prod A Bool) Real) := by
  simp only [kronecker]
  rw [<- kroneckerMap_transpose, <- mul_kronecker_mul, h, walsh_symm, walsh_sq,
    smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]

private noncomputable def diagonalWalsh {A : Type} [DecidableEq A] :
    Matrix (Prod A Bool) (Prod A Bool) Real :=
  kronecker (1 : Matrix A A Real) walsh

private theorem diagonalWalsh_symm {A : Type} [DecidableEq A] :
    transpose (diagonalWalsh (A := A)) = diagonalWalsh := by
  simp only [diagonalWalsh, kronecker]
  rw [<- kroneckerMap_transpose, transpose_one, walsh_symm]

private theorem diagonalWalsh_sq {A : Type} [Fintype A] [DecidableEq A] :
    diagonalWalsh (A := A) * diagonalWalsh =
      HSMul.hSMul (2 : Real) (1 : Matrix (Prod A Bool) (Prod A Bool) Real) := by
  have h : diagonalWalsh (A := A) * transpose diagonalWalsh =
      HSMul.hSMul ((1 : Real) * 2) (1 : Matrix (Prod A Bool) (Prod A Bool) Real) :=
    tensorGram (P := (1 : Matrix A A Real)) (w := 1) (by simp)
  simpa only [diagonalWalsh_symm, one_mul] using h

private theorem diagonalWalsh_left {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Prod A Bool) (Prod A Bool) Real) (i j : A) (a b : Bool) :
    (diagonalWalsh * K : Matrix (Prod A Bool) (Prod A Bool) Real) (i,a) (j,b) =
      Finset.sum Finset.univ (fun c => walsh a c * K (i,c) (j,b)) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [diagonalWalsh, kroneckerMap_apply, Matrix.one_apply, ite_mul, Finset.sum_ite_irrel]

private theorem diagonalWalsh_right {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Prod A Bool) (Prod A Bool) Real) (i j : A) (a b : Bool) :
    (K * diagonalWalsh : Matrix (Prod A Bool) (Prod A Bool) Real) (i,a) (j,b) =
      Finset.sum Finset.univ (fun c => K (i,a) (j,c) * walsh c b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [diagonalWalsh, kroneckerMap_apply, Matrix.one_apply, ite_mul, mul_ite,
    Finset.sum_ite_irrel]

private theorem sign_cases {x : Real} (h : Membership.mem (unitary Real) x) :
    Or (x = 1) (x = -1) :=
  mul_self_eq_one_iff.mp (by simpa using h.1)

/-- A two by two Hadamard tile gives a sign matrix after multiplication
by the Walsh matrix on both sides and division by two. -/
private theorem conjugate_tile_unit (x y z w : Real)
    (hx : Membership.mem (unitary Real) x) (hy : Membership.mem (unitary Real) y)
    (hz : Membership.mem (unitary Real) z) (hw : Membership.mem (unitary Real) w)
    (h : x * y * z * w = -1) (a b : Bool) :
    Membership.mem (unitary Real)
      (-(1/2 : Real) * (walsh a false * x * walsh false b +
        walsh a false * y * walsh true b + walsh a true * z * walsh false b +
        walsh a true * w * walsh true b)) := by
  rcases sign_cases hx with rfl | rfl <;> rcases sign_cases hy with rfl | rfl <;>
    rcases sign_cases hz with rfl | rfl <;> rcases sign_cases hw with rfl | rfl <;>
    norm_num at h
  all_goals
    cases a <;> cases b <;> constructor <;> norm_num [walsh]

private noncomputable def sharp {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Prod A Bool) (Prod A Bool) Real) : Matrix (Prod A Bool) (Prod A Bool) Real :=
  HSMul.hSMul (-(1/2 : Real)) (diagonalWalsh * transpose K * diagonalWalsh)

private theorem sharp_unit {A : Type} [Fintype A] [DecidableEq A]
    {K : Matrix (Prod A Bool) (Prod A Bool) Real}
    (hK : K.IsHadamard)
    (tiles : forall i j, K (i,false) (j,false) * K (i,false) (j,true) *
      K (i,true) (j,false) * K (i,true) (j,true) = -1)
    (i j : A) (a b : Bool) : Membership.mem (unitary Real) (sharp K (i,a) (j,b)) := by
  have h : K (j,false) (i,false) * K (j,true) (i,false) *
      K (j,false) (i,true) * K (j,true) (i,true) = -1 := by
    rw [show K (j,false) (i,false) * K (j,true) (i,false) *
        K (j,false) (i,true) * K (j,true) (i,true) =
        K (j,false) (i,false) * K (j,false) (i,true) *
        K (j,true) (i,false) * K (j,true) (i,true) by ring]
    exact tiles j i
  simp only [sharp, Matrix.smul_apply, smul_eq_mul, diagonalWalsh_right, diagonalWalsh_left,
    Fintype.sum_bool, transpose_apply]
  convert conjugate_tile_unit _ _ _ _ (hK.apply_mem (j,false) (i,false))
    (hK.apply_mem (j,true) (i,false)) (hK.apply_mem (j,false) (i,true))
    (hK.apply_mem (j,true) (i,true)) h a b using 2
  ring

/-- The completion in Section 5 with its two row blocks interchanged
to use the row pairing of Young's auxiliary construction. -/
private noncomputable def core {A : Type} [Fintype A] [DecidableEq A]
    (K : Matrix (Prod A Bool) (Prod A Bool) Real) :=
  fromBlocks K diagonalWalsh diagonalWalsh (sharp K)

private theorem coreGram {A : Type} [Fintype A] [DecidableEq A]
    {K : Matrix (Prod A Bool) (Prod A Bool) Real} {v : Real}
    (hv : Ne v 0)
    (kg : K * transpose K = HSMul.hSMul v (1 : Matrix (Prod A Bool) (Prod A Bool) Real)) :
    core K * transpose (core K) =
      HSMul.hSMul (v + 2) (1 : Matrix (Sum (Prod A Bool) (Prod A Bool))
        (Sum (Prod A Bool) (Prod A Bool)) Real) := by
  let E := diagonalWalsh (A := A)
  have et : transpose E = E := diagonalWalsh_symm
  have ee : E * E = HSMul.hSMul (2 : Real) (1 : Matrix (Prod A Bool) (Prod A Bool) Real) :=
    diagonalWalsh_sq
  have st : transpose (sharp K) = HSMul.hSMul (-(1/2 : Real)) (E * K * E) := by
    change transpose (HSMul.hSMul (-(1/2 : Real)) (E * transpose K * E)) = _
    simp [transpose_mul, et, mul_assoc]
  have sg : sharp K * transpose (sharp K) =
      HSMul.hSMul v (1 : Matrix (Prod A Bool) (Prod A Bool) Real) := by
    rw [st]
    change HSMul.hSMul (-(1/2 : Real)) (E * transpose K * E) *
      HSMul.hSMul (-(1/2 : Real)) (E * K * E) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show E * transpose K * E * (E * K * E) =
      E * (transpose K * ((E * E) * K)) * E by simp only [mul_assoc]]
    rw [ee, Matrix.smul_mul, one_mul, Matrix.mul_smul, columnGram hv kg]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, ee, smul_smul]
    congr 1
    ring
  have cross : K * E + E * transpose (sharp K) = 0 := by
    simp only [st, Matrix.mul_smul, mul_assoc]
    rw [<- mul_assoc E E, ee, Matrix.smul_mul, one_mul, smul_smul]
    norm_num
  have cross' : E * transpose K + sharp K * E = 0 := by
    simpa [transpose_add, transpose_mul, et, add_comm] using congrArg transpose cross
  change fromBlocks K E E (sharp K) * transpose (fromBlocks K E E (sharp K)) = _
  simp only [fromBlocks_transpose, fromBlocks_multiply, kg, sg, cross, cross', et, ee,
    add_comm (HSMul.hSMul (2 : Real) (1 : Matrix (Prod A Bool) (Prod A Bool) Real))
      (HSMul.hSMul v (1 : Matrix (Prod A Bool) (Prod A Bool) Real)), <- add_smul]
  rw [<- fromBlocks_one, fromBlocks_smul, smul_zero]

private abbrev ConferenceIndex (A : Type) := Prod (Sum A Bool) Bool
private abbrev CoreIndex (A : Type) := Sum (Prod A Bool) (Prod A Bool)
private abbrev LiftIndex (A : Type) :=
  Sum (Sum (ConferenceIndex A) (ConferenceIndex A)) (CoreIndex A)

/-- Apply Young's arrangement to the outer mix bit, leaving the tile bit
in its original position. -/
private def arrange {A : Type} (flip : Bool) :
    Equiv (Prod (Prod (Aux.Label A) Bool) Bool) (LiftIndex A) :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (((Aux.arrange flip).prodCongr (Equiv.refl _)).trans
          ((Equiv.sumProdDistrib _ _ _).trans
            ((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _))))))

private noncomputable def liftMatrix {A : Type} [Fintype A] [DecidableEq A] {p : Nat}
    (C : Conference (Sum A Bool) p) (K : Matrix (Prod A Bool) (Prod A Bool) Real) :
    Matrix (LiftIndex A) (LiftIndex A) Real :=
  Aux.direct (Aux.direct (kronecker C.mat walsh) (kronecker C.mat walsh)) (core K)

/-- The four entries seen by the outer mix have disjoint supports. On either
outer list the Walsh diagonal fills the conference holes. On the middle list
the row swap exchanges the diagonal and off-diagonal positions. -/
private theorem liftBalanced {A : Type} [Fintype A] [DecidableEq A] {p : Nat}
    (C : Conference (Sum A Bool) p) (K : Matrix (Prod A Bool) (Prod A Bool) Real)
    (hk : K.IsHadamard)
    (tiles : forall i j, K (i,false) (j,false) * K (i,false) (j,true) *
      K (i,true) (j,false) * K (i,true) (j,true) = -1) :
    Balanced (liftMatrix C K) (arrange true) (arrange false) := by
  have csign (i j : Sum A Bool) (a b : Bool) (h : Ne i j) :
      Membership.mem (unitary Real) (C.mat i j * walsh a b) :=
    mul_mem (C.sign i j h) (walsh_unit a b)
  have negSign (x : Real) (h : Membership.mem (unitary Real) x) :
      Membership.mem (unitary Real) (-x) := by
    constructor <;> simpa using h.1
  intro i j r s
  cases i with
  | mk i a =>
    cases j with
    | mk j b =>
      rcases i with (i | i) | i <;> rcases j with (j | j) | j
      all_goals try cases i
      all_goals try cases j
      all_goals
        try by_cases h : i = j
        try subst j
      all_goals
        cases r <;> cases s <;>
          simp [arrange, Aux.arrange, liftMatrix, Aux.direct, core, diagonalWalsh,
            kroneckerMap_apply, mix, C.diag, *]
      all_goals
        first
        | exact hk.apply_mem _ _
        | exact negSign _ (hk.apply_mem _ _)
        | exact sharp_unit hk tiles _ _ _ _
        | exact negSign _ (sharp_unit hk tiles _ _ _ _)
        | exact walsh_unit _ _
        | exact negSign _ (walsh_unit _ _)

/-- A paired-block Hadamard matrix of order 2(p-1) gives a real Hadamard
matrix of order 8p for each odd prime p. -/
theorem lift {p : Nat} (hp : p.Prime) (ho : Odd p) (h : Tiled (p-1)) : H (8*p) := by
  cases h with
  | intro K hK =>
    have hp2 := hp.two_le
    have hcard : Fintype.card (Sum (Fin (p-1)) Bool) = p+1 := by simp; omega
    have cv := primeConference hp ho (Sum (Fin (p-1)) Bool) hcard
    cases cv with
    | intro C =>
      have cg : C.mat * transpose C.mat =
          HSMul.hSMul (p : Real) (1 : Matrix (Sum (Fin (p-1)) Bool) (Sum (Fin (p-1)) Bool) Real) := by
        ext i j
        by_cases h : i = j <;> simp [Matrix.mul_apply, Matrix.smul_apply, C.gram, h]
      have kg : K * transpose K =
          HSMul.hSMul (((p-1 : Nat) : Real) * 2)
            (1 : Matrix (Prod (Fin (p-1)) Bool) (Prod (Fin (p-1)) Bool) Real) := by
        simpa using hK.1.mul_conjTranspose
      have kv : Ne (((p-1 : Nat) : Real) * 2) 0 := by
        exact mul_ne_zero (by exact_mod_cast (show Ne (p-1) 0 by omega)) (by norm_num)
      have wt : (((p-1 : Nat) : Real) * 2) + 2 = (p : Real) * 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have gram : liftMatrix C K * transpose (liftMatrix C K) =
          HSMul.hSMul ((2*p : Nat) : Real)
            (1 : Matrix (LiftIndex (Fin (p-1))) (LiftIndex (Fin (p-1))) Real) := by
        have kc := coreGram kv kg
        rw [wt] at kc
        simpa [liftMatrix, Nat.cast_mul, mul_comm] using
          Aux.directGram (Aux.directGram (tensorGram cg) (tensorGram cg)) kc
      have card : Fintype.card (Prod (Prod (Aux.Label (Fin (p-1))) Bool) Bool) = 4*(2*p) := by
        simp [Aux.Label]
        omega
      rw [show 8*p = 4*(2*p) by ring]
      exact mixOrder (by omega) _ _ _ card gram (liftBalanced C K hK.1 hK.2)

end Young.Primes8p
