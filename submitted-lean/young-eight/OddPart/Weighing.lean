module
public import OddPart.Support

/-! Weighing matrices as used in Young 2612.10047, Sections 2 and 3. -/
@[expose] public section
namespace OddPart
open Matrix

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A B : Sq I} {P Q : Sq J} {w v : Nat}

structure Weight (A : Sq I) (w : Nat) : Prop where
  entries : Ternary A
  gram : A * A^T = (w : Int) .* (1 : Sq I)

structure Skew (A : Sq I) (w : Nat) : Prop extends Weight A w where
  tr : A^T = -A

structure Sym (A : Sq I) (w : Nat) : Prop extends Weight A w where
  tr : A^T = A

structure Pair (A B : Sq I) (w : Nat) : Prop where
  skew : Skew A w
  had : B.IsHadamard
  sym : B^T = B
  anti : Anti A B

def HasPair (n w : Nat) : Prop := Exists fun A : Sq (Fin n) => Exists fun B => Pair A B w

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Apart.kron (h : Apart A B) (P Q : Sq J) : Apart (A *K P) (B *K Q) := by
  intro (i,x) (j,y)
  rcases h i j with e | e <;> simp [e]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem Apart.kronR (h : Apart P Q) (A B : Sq I) : Apart (A *K P) (B *K Q) := by
  intro (i,x) (j,y)
  rcases h x y with e | e <;> simp [e]

omit [Fintype I] [DecidableEq I] in
theorem Apart.add {C : Sq I} (a : Apart A C) (b : Apart B C) : Apart (A+B) C := by
  intro i j
  rcases a i j with h | h
  . simpa [h] using b i j
  . exact Or.inr h

theorem Weight.kron (a : Weight A w) (b : Weight P v) : Weight (A *K P) (w*v) := by
  constructor
  . intro (i,x) (j,y)
    rcases a.entries i j with e | e
    . simp [e]
    rcases b.entries x y with f | f
    . simp [f]
    exact Or.inr (signedMul e f)
  . rw [kTr, <- mul_kronecker_mul, a.gram, b.gram, smul_kronecker, kronecker_smul,
      one_kronecker_one, smul_smul, Nat.cast_mul]

theorem Skew.kron (a : Skew A w) (b : Sym P v) : Skew (A *K P) (w*v) := by
  refine Skew.mk (a.toWeight.kron b.toWeight) ?_
  rw [kTr, a.tr, b.tr, kNegL]

theorem Sym.kronSkew (a : Sym A w) (b : Skew P v) : Skew (A *K P) (w*v) := by
  refine Skew.mk (a.toWeight.kron b.toWeight) ?_
  rw [kTr, a.tr, b.tr, kNegR]

theorem Skew.kronSkew (a : Skew A w) (b : Skew P v) : Sym (A *K P) (w*v) := by
  refine Sym.mk (a.toWeight.kron b.toWeight) ?_
  rw [kTr, a.tr, b.tr, kNegL, kNegR, neg_neg]

theorem Sym.kron (a : Sym A w) (b : Sym P v) : Sym (A *K P) (w*v) := by
  refine Sym.mk (a.toWeight.kron b.toWeight) ?_
  rw [kTr, a.tr, b.tr]

theorem Skew.add (a : Skew A w) (b : Skew B v) (d : Apart A B) (p : Anti A B) :
    Skew (A+B) (w+v) := by
  have t : (A+B)^T = -(A+B) := by rw [transpose_add, a.tr, b.tr, neg_add]
  refine Skew.mk (Weight.mk ?_ ?_) t
  . intro i j
    rcases d i j with h | h
    . simpa [h] using b.entries i j
    . simpa [h] using a.entries i j
  . rw [t, mul_neg, p.squareAdd, neg_add, <- mul_neg, <- mul_neg, <- a.tr, <- b.tr,
      a.gram, b.gram, Nat.cast_add, add_smul]

theorem symOne : Sym (1 : Sq I) 1 := by
  refine Sym.mk (Weight.mk ?_ ?_) transpose_one
  . intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  . simp

theorem Pair.reindex (h : Pair A B w) (e : Equiv I J) :
    Pair (reindex e e A) (reindex e e B) w := by
  refine Pair.mk (Skew.mk (Weight.mk ?_ ?_) ?_) (h.had.reindex e e) ?_ ?_
  . exact fun i j => h.skew.entries (e.symm i) (e.symm j)
  . rw [transpose_reindex]
    simp only [reindex_apply, submatrix_mul_equiv, h.skew.gram]
    change (w : Int) .* ((1 : Sq I).submatrix e.symm e.symm) = _
    rw [submatrix_one_equiv]
  . rw [transpose_reindex, h.skew.tr]; rfl
  . rw [transpose_reindex, h.sym]
  . unfold Anti
    simp only [reindex_apply, submatrix_mul_equiv, show A*B = -(B*A) from h.anti]
    rfl

theorem Pair.exists_fin {n : Nat} (h : Pair A B w) (card : Fintype.card I = n) :
    HasPair n w := by
  let e := Fintype.equivFinOfCardEq card
  exact Exists.intro _ (Exists.intro _ (h.reindex e))

theorem Masks.skew {a r : Nat} (m : Masks a r) (s : Family I r)
    (S : Finset (Fin r)) {d : Nat}
    (h : (S.sum fun i => m.b i * (m.b i)^T) = (d:Int) .* (1 : Sq (Cycle a))) :
    Skew (m.K s S) (2*16^r*d) := by
  refine Skew.mk (Weight.mk (m.K_ternary s S) ?_) (m.K_skew s S)
  rw [m.K_gram s S h]
  push_cast
  rfl

end OddPart
