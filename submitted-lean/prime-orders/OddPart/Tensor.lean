module
/- Adapted from Harshit Verma, arXiv:2612.27940, Section 3,
   anc/lean/OddPart/Tensor.lean. Ported to Lean 4.38.0-rc2. -/
public import OddPart.Seed

/-! Building the anticommuting family, one tensor factor at a time. -/
@[expose] public section

namespace OddPart
open Matrix
open scoped Kronecker
variable {Idx Idx2 : Type}

theorem signedMul {x y : Int} (hx : x = 1 \/ x = -1) (hy : y = 1 \/ y = -1) :
    x*y = 1 \/ x*y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

theorem Signed.kron {A : Sq Idx} {B : Sq Idx2} (a : Signed A) (b : Signed B) :
    Signed (A *K B) := by
  intro (i, u) (j, v)
  exact signedMul (a i j) (b u v)

theorem skewKron [DecidableEq Idx] [DecidableEq Idx2] {A P : Sq Idx} {B : Sq Idx2}
    (a : SkewEntries A) (p : Signed P) (b : SkewEntries B) :
    SkewEntries (A *K (1 : Sq Idx2) + P *K B) := by
  intro (i, u) (j, v)
  have ha := a i j
  have hb := b u v
  by_cases h : u = v
  . subst v
    by_cases h' : i = j
    . subst j
      simp at ha hb
      simp [ha, hb]
    . simp [h'] at ha
      simp at hb
      simpa [kronecker_apply, h', hb] using ha
  . simp [h] at hb
    simpa [kronecker_apply, one_apply, h] using signedMul (p i j) hb

theorem kTr (A : Sq Idx) (B : Sq Idx2) : (A *K B)^T = A^T *K B^T := rfl
theorem kNegL (A : Sq Idx) (B : Sq Idx2) : (-A) *K B = -(A *K B) := by
  ext p q; cases p; cases q
  simp
theorem kNegR (A : Sq Idx) (B : Sq Idx2) : A *K (-B) = -(A *K B) := by
  ext p q; cases p; cases q
  simp

variable [Fintype Idx] [Fintype Idx2] {A B C : Sq Idx} {M N : Sq Idx2}

theorem Anti.symm (ab : Anti A B) : Anti B A := by
  unfold Anti at *
  rw [ab, neg_neg]

theorem Anti.tr (ab : Anti A B) : Anti A^T B^T := by
  have h := congrArg Matrix.transpose ab.symm
  simpa only [Anti, transpose_mul, transpose_neg] using h

theorem Anti.addL (a : Anti A C) (b : Anti B C) : Anti (A+B) C := by
  unfold Anti at *
  rw [add_mul, mul_add, a, b, neg_add]

theorem Anti.addR (a : Anti A B) (b : Anti A C) : Anti A (B+C) :=
  (a.symm.addL b.symm).symm

theorem Anti.kronL (ab : Anti A B) (mn : M * N = N * M) : Anti (A *K M) (B *K N) := by
  unfold Anti at *
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, ab, mn, kNegL]
theorem Anti.kronR (mn : Anti M N) (ab : A * B = B * A) : Anti (A *K M) (B *K N) := by
  unfold Anti at *
  rw [<- mul_kronecker_mul, <- mul_kronecker_mul, ab, mn, kNegR]

theorem Anti.squareAdd (ab : Anti A B) : (A+B)*(A+B) = A*A + B*B := by
  unfold Anti at ab
  rw [add_mul, mul_add, mul_add, ab]
  abel

/-- Two fixed matrices and one pair of opposite orientations per shift. -/
structure Family (Idx : Type) [Fintype Idx] [DecidableEq Idx] (r : Nat) where
  u : Sq Idx
  c : Sq Idx
  l : Fin r -> Sq Idx
  size : Fintype.card Idx = 16^r
  uEntry : SkewEntries u
  cEntry : Signed c
  lEntry : forall i, Signed (l i)
  ut : u^T = -u
  ct : c^T = c
  uu : u * u = (1-(16:Int)^r) .* (1 : Sq Idx)
  cc : c * c = (16:Int)^r .* (1 : Sq Idx)
  uc : Anti u c
  ll : forall i, l i * l i = 0
  lt : forall i, l i * (l i)^T + (l i)^T * l i = (2*(16:Int)^r) .* (1 : Sq Idx)
  ul : forall i, Anti u (l i)
  cl : forall i, Anti c (l i)
  pair : forall i j, i <> j -> Anti (l i) (l j)
  pairT : forall i j, i <> j -> Anti (l i) (l j)^T

namespace Family
def start : Family Unit 0 where
  u := 0
  c := 1
  l := Fin.elim0
  size := by simp
  uEntry := by intro i j; simp [Subsingleton.elim i j]
  cEntry := by intro i j; simp
  lEntry := by intro i; exact Fin.elim0 i
  ut := by simp
  ct := by simp
  uu := by simp
  cc := by simp
  uc := by simp [Anti]
  ll := by intro i; exact Fin.elim0 i
  lt := by intro i; exact Fin.elim0 i
  ul := by intro i; exact Fin.elim0 i
  cl := by intro i; exact Fin.elim0 i
  pair := by intro i; exact Fin.elim0 i
  pairT := by intro i; exact Fin.elim0 i

open Seed
variable [DecidableEq Idx] {r : Nat} (s : Family Idx r)

def growL : Fin (r+1) -> Sq (Prod Seed.B Idx) :=
  Fin.cons (F *K s.c) (fun i => P *K s.l i)

@[simp] theorem growL_zero : s.growL 0 = F *K s.c := Fin.cons_zero _ _
@[simp] theorem growL_succ (i : Fin r) : s.growL i.succ = P *K s.l i :=
  Fin.cons_succ _ _ _

set_option maxHeartbeats 800000
def grow : Family (Prod Seed.B Idx) (r+1) where
  u := U *K (1 : Sq Idx) + P *K s.u
  c := Seed.C *K s.c
  l := s.growL
  size := by simp [Seed.B, s.size, pow_succ, Nat.mul_comm]
  uEntry := skewKron uEntries pEntries s.uEntry
  cEntry := cEntries.kron s.cEntry
  lEntry := by
    intro i
    cases i using Fin.cases with
    | zero => rw [growL_zero]; exact fEntries.kron s.cEntry
    | succ j => rw [growL_succ]; exact pEntries.kron (s.lEntry j)
  ut := by rw [transpose_add, kTr, kTr, Seed.ut, transpose_one, Seed.pt, s.ut, kNegL, kNegR, neg_add]
  ct := by rw [kTr, Seed.ct, s.ct]
  uu := by
    have h : Anti (U *K (1 : Sq Idx)) (P *K s.u) :=
      Anti.kronL Seed.up (by rw [one_mul, mul_one])
    rw [h.squareAdd, <- mul_kronecker_mul, <- mul_kronecker_mul,
        Seed.uu, Seed.pp, s.uu, one_mul, smul_kronecker, smul_kronecker, kronecker_smul,
        one_kronecker_one, smul_smul, <- add_smul]
    congr 1
    ring
  cc := by
    rw [<- mul_kronecker_mul, Seed.cc, s.cc, smul_kronecker, kronecker_smul,
        one_kronecker_one, smul_smul, pow_succ']
  uc := Anti.addL (Anti.kronL Seed.uc (by rw [one_mul,mul_one])) (s.uc.kronR Seed.pc)
  ll := by
    intro i
    cases i using Fin.cases with
    | zero => rw [growL_zero, <- mul_kronecker_mul, Seed.ff, zero_kronecker]
    | succ j => rw [growL_succ, <- mul_kronecker_mul, s.ll, kronecker_zero]
  lt := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [growL_zero, kTr, s.ct, <- mul_kronecker_mul, <- mul_kronecker_mul, <- add_kronecker,
          Seed.ft, s.cc, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul]
      congr 1
      ring
    | succ j =>
      rw [growL_succ, kTr, Seed.pt, <- mul_kronecker_mul, <- mul_kronecker_mul,
          <- kronecker_add, Seed.pp, s.lt, smul_kronecker, kronecker_smul,
          one_kronecker_one, smul_smul]
      congr 1
      ring
  ul := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [growL_zero]
      exact Anti.addL (Anti.kronL Seed.uf (by rw [one_mul,mul_one])) (s.uc.kronR Seed.pf)
    | succ j =>
      rw [growL_succ]
      exact Anti.addL (Anti.kronL Seed.up (by rw [one_mul,mul_one])) ((s.ul j).kronR rfl)
  cl := by
    intro i
    cases i using Fin.cases with
    | zero => rw [growL_zero]; exact Anti.kronL Seed.cf rfl
    | succ j => rw [growL_succ]; exact (s.cl j).kronR Seed.pc.symm
  pair := by
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    . exact (ne rfl).elim
    . simp only [growL_zero, growL_succ]
      exact (s.cl _).kronR Seed.pf.symm
    . simp only [growL_zero, growL_succ]
      exact (s.cl _).symm.kronR Seed.pf
    . simp only [growL_succ]
      exact (s.pair _ _ (fun h => ne (congrArg Fin.succ h))).kronR rfl
  pairT := by
    intro i j ne
    cases i using Fin.cases <;> cases j using Fin.cases
    . exact (ne rfl).elim
    . simp only [growL_zero, growL_succ, kTr, Seed.pt]
      apply Anti.kronR _ Seed.pf.symm
      rw [<- s.ct]
      exact (s.cl _).tr
    . simp only [growL_zero, growL_succ, kTr, s.ct]
      apply Anti.kronR (s.cl _).symm
      simpa only [transpose_mul, Seed.pt] using (congrArg Matrix.transpose Seed.pf).symm
    . simp only [growL_succ, kTr, Seed.pt]
      exact (s.pairT _ _ (fun h => ne (congrArg Fin.succ h))).kronR rfl

end Family
end OddPart
