import Young.ConferenceBlocks
import OddPart.Weighing

/- Young 2612.10047, Sections 4.3 and 4.4. -/
noncomputable section
namespace Young.Eight.Second
open Matrix OddPart

abbrev Mat (I : Type) := Matrix I I Real

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B C D : Mat I} {p k : Real}

def realPart (A C : Mat I) := fromBlocks A C (-C) A
def imagPart (B D : Mat I) := fromBlocks B D D (-B)

structure Joint (X Y : Mat I) (k : Real) : Prop where
  row : X*X^T + Y*Y^T = k .* (1 : Mat I)
  col : X^T*X + Y^T*Y = k .* (1 : Mat I)
  rowMixed : X*Y^T = Y*X^T
  colMixed : X^T*Y = Y^T*X

theorem four (ha : A^T = A) (hb : B^T = B) (hc : C^T = C) (hd : D^T = D)
    (ab : A*B = B*A) (ac : A*C = C*A) (ad : A*D = D*A)
    (bc : B*C = C*B) (bd : B*D = D*B) (cd : C*D = D*C)
    (squares : A*A+B*B+C*C+D*D = k .* (1 : Mat I)) :
    Joint (realPart A C) (imagPart B D) k := by
  constructor
  all_goals
    simp only [realPart, imagPart, fromBlocks_transpose, transpose_neg,
      ha, hb, hc, hd, fromBlocks_multiply, fromBlocks_add, neg_mul, mul_neg,
      neg_neg, ab, ac, ad, bc, bd, cd]
  all_goals try rw [<- fromBlocks_one, fromBlocks_smul, smul_zero, <- squares]
  all_goals apply fromBlocks_inj.mpr; refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  all_goals abel

def swap (I : Type) [DecidableEq I] : Mat (Sum I I) := fromBlocks 0 1 (-1) 0

structure PaleyPair (C P : Mat I) (p : Real) : Prop where
  symm : C^T = C
  square : C*C = p .* (1 : Mat I)
  skew : P^T = -P
  orth : P*P^T = 1
  anti : C*P = -(P*C)

theorem paleyPair (h : ConferenceBlocks p A B) : PaleyPair (imagPart A B) (swap I) p := by
  constructor
  . simp [imagPart, fromBlocks_transpose, h.symmA, h.symmB]
  . unfold imagPart
    rw [fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
    simp [h.comm, h.energy, add_comm (B*B) (A*A)]
  . simp [swap, fromBlocks_transpose, fromBlocks_neg]
  . unfold swap
    rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one]
    simp
  . simp [swap, imagPart, fromBlocks_multiply, fromBlocks_neg]

def sparse (P : Mat I) (X Y : Mat J) :=
  (1 : Mat I) *K X + P *K Y

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem tensorNeg (A : Mat I) (X : Mat J) : (-A) *K X = -(A *K X) := by
  ext i j
  simp

variable {P : Mat I} {X Y : Mat J}

theorem sparseGram (h : PaleyPair C P p)
    (row : X*X^T + Y*Y^T = k .* (1 : Mat J)) (mixed : X*Y^T = Y*X^T) :
    sparse P X Y * (sparse P X Y)^T = k .* (1 : Mat (Prod I J)) := by
  unfold sparse
  simp only [transpose_add, <- kroneckerMap_transpose, transpose_one,
    add_mul, mul_add, <- mul_kronecker_mul, one_mul, mul_one, h.orth]
  rw [h.skew, tensorNeg, mixed]
  rw [show k .* (1 : Mat (Prod I J)) = (1 : Mat I) *K (X*X^T + Y*Y^T) by
    rw [row, kronecker_smul, one_kronecker_one], kronecker_add]
  abel

def matrix (C P : Mat I) (X Y : Mat J) :=
  let U := C *K (1 : Mat J)
  fromBlocks U (sparse P X Y) (sparse P X^T Y^T) (-U)

theorem gram (h : PaleyPair C P p) (j : Joint X Y k) :
    matrix C P X Y * (matrix C P X Y)^T =
      (p+k) .* (1 : Mat (Sum (Prod I J) (Prod I J))) := by
  let U := C *K (1 : Mat J)
  let V := sparse P X Y
  let W := sparse P X^T Y^T
  have a : U^T = U := by simp only [U, <- kroneckerMap_transpose, h.symm, transpose_one]
  have b : U*U = p .* (1 : Mat (Prod I J)) := by
    unfold U
    rw [<- mul_kronecker_mul, h.square, smul_kronecker, one_mul, one_kronecker_one]
  have c : V*V^T = k .* (1 : Mat (Prod I J)) := sparseGram h j.row j.rowMixed
  have d : W*W^T = k .* (1 : Mat (Prod I J)) :=
    sparseGram h (by simpa using j.col) (by simpa using j.colMixed)
  have e : U*W^T = V*U := by
    simp only [U, V, W, sparse, transpose_add, <- kroneckerMap_transpose,
      transpose_transpose, transpose_one, add_mul, mul_add, <- mul_kronecker_mul,
      mul_one, one_mul, h.skew, mul_neg, h.anti, neg_neg]
  have f := congrArg Matrix.transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, a] at f
  change fromBlocks U V W (-U) * (fromBlocks U V W (-U))^T = _
  rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
  simp only [transpose_neg, a, neg_mul, mul_neg, neg_neg, b, c, d, e, f,
    add_neg_cancel, smul_zero, add_smul, add_comm (k .* (1 : Mat (Prod I J)))]

end Young.Eight.Second
