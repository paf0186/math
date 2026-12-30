import Primes8p.Fill

open Matrix
noncomputable section
namespace Young.Primes8p

local infixr:73 " .* " => HSMul.hSMul
local postfix:1024 "^T" => Matrix.transpose
local notation:73 A:73 " *K " B:74 => Matrix.kroneckerMap (fun x y => x * y) A B

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

private def changeBasis (L : Type) [DecidableEq L] :=
  (1 : Matrix L L Real) *K walsh

private theorem basisGram :
    changeBasis L * (changeBasis L)^T =
    (2 : Real) .* (1 : Matrix (Prod L Bool) (Prod L Bool) Real) := by
  have w : walsh * walsh^T = (2 : Real) .* (1 : Matrix Bool Bool Real) := by
    simpa using walshHad.mul_conjTranspose
  unfold changeBasis
  rw [<- kroneckerMap_transpose, <- mul_kronecker_mul, transpose_one,
    one_mul, w, kronecker_smul, one_kronecker_one]

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
def mixed (W : Matrix I I Real) (r c : Equiv (Prod L Bool) I) :=
  Matrix.of fun i j : Prod L Bool =>
    mix j.2 (mix i.2 (W (r (i.1,false)) (c (j.1,false)))
                     (W (r (i.1,true)) (c (j.1,false))))
            (mix i.2 (W (r (i.1,false)) (c (j.1,true)))
                     (W (r (i.1,true)) (c (j.1,true))))

/-- Expose the particular output of the Walsh operations in Young.mixOrder. -/
theorem mixedHad {p : Nat} (hp : 0 < p) (W : Matrix I I Real)
    (r c : Equiv (Prod L Bool) I) (card : Fintype.card (Prod L Bool) = 4*p)
    (gram : W * W^T = (p : Real) .* (1 : Matrix I I Real)) (bal : Balanced W r c) :
    (mixed W r c).IsHadamard := by
  let S := changeBasis L
  let A := W.submatrix r c
  have sg : S * S^T = (2 : Real) .* (1 : Matrix (Prod L Bool) (Prod L Bool) Real) := basisGram
  have ag : A * A^T = (p : Real) .* (1 : Matrix (Prod L Bool) (Prod L Bool) Real) := by
    simp [A, transpose_submatrix, submatrix_mul_equiv, gram, submatrix_smul]
  have formula : mixed W r c = S * A * S^T := by
    ext i j
    cases i with | mk i a =>
    cases j with | mk j b =>
    cases a <;> cases b <;>
      simp [Matrix.mul_apply, S, changeBasis, walsh, A, Fintype.sum_prod_type,
        Matrix.one_apply, Finset.sum_add_distrib, mixed, mix, ite_mul, mul_ite] <;> ring
  refine IsHadamard.of_mul_conjTranspose (fun i j => bal i.1 j.1 i.2 j.2) ?_ ?_
  . rw [formula, conjTranspose_eq_transpose_of_trivial,
      transpose_mul, transpose_mul, transpose_transpose,
      <- Matrix.mul_assoc, Matrix.mul_assoc (S*A), columnGram (by norm_num) sg,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc,
      <- Matrix.mul_assoc A, ag, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      sg, smul_smul, smul_smul, card]
    push_cast
    congr 1
    ring
  . apply IsRegular.of_ne_zero
    rw [card]
    positivity

end Young.Primes8p
