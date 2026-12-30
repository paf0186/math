module
public import OddPart.Mask

/-! Separate groups of shifts in Young 2612.10047, Lemma 3.1.
The sign and support assertions are in Support. -/
@[expose] public section
namespace OddPart
open Matrix

variable {I D : Type} [Fintype I] {A B : Sq I}

theorem Anti.negL (h : Anti A B) : Anti (-A) B := by
  unfold Anti at *
  rw [neg_mul, mul_neg, h]

theorem Anti.subL {C : Sq I} (h : Anti A C) (k : Anti B C) :
    Anti (A-B) C := by
  rw [sub_eq_add_neg]
  exact h.addL k.negL

theorem Anti.sumR {J : Finset D} {f : D -> Sq I}
    (h : forall i, Membership.mem J i -> Anti A (f i)) : Anti A (J.sum f) := by
  unfold Anti at *
  rw [Matrix.mul_sum, Matrix.sum_mul, <- Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl h

theorem Anti.sumL {J : Finset D} {f : D -> Sq I}
    (h : forall i, Membership.mem J i -> Anti (f i) A) : Anti (J.sum f) A :=
  (Anti.sumR (fun i hi => (h i hi).symm)).symm

theorem squareSum (J : Finset D) (f : D -> Sq I)
    (h : forall i j, i <> j -> Anti (f i) (f j)) :
    J.sum f * J.sum f = J.sum (fun i => f i * f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert i J hi ih =>
    have anti : Anti (f i) (J.sum f) :=
      Anti.sumR fun j hj => h i j (fun e => hi (by subst j; exact hj))
    rw [Finset.sum_insert hi, Finset.sum_insert hi, anti.squareAdd, ih]

namespace Masks

variable {a r : Nat} [DecidableEq I] (m : Masks a r) (s : Family I r)
  (J L : Finset (Fin r))

def YJ : Family.Full I a := J.sum (m.term s)
def K : Family.Full I a := m.YJ s J - (m.YJ s J)^T
def H : Family.Full I a := C s + (m.Y s + (m.Y s)^T)
def minus (i : Fin r) := m.term s i - (m.term s i)^T
def plus (i : Fin r) := m.term s i + (m.term s i)^T

theorem K_eq : m.K s J = J.sum (m.minus s) := by
  rw [K, YJ, Matrix.transpose_sum, <- Finset.sum_sub_distrib]
  rfl

theorem H_eq : m.H s = C s + Finset.univ.sum (m.plus s) := by
  rw [H, Y, Matrix.transpose_sum, <- Finset.sum_add_distrib]
  rfl

theorem K_skew : (m.K s J)^T = -m.K s J := by
  rw [K, transpose_sub, transpose_transpose, neg_sub]

theorem H_symm : (m.H s)^T = m.H s := by
  rw [H, C, transpose_add, kTr, s.ct, transpose_one, transpose_add,
    transpose_transpose, add_comm (m.Y s)^T]

theorem term_nil (i : Fin r) : m.term s i * m.term s i = 0 := by
  rw [term, <- mul_kronecker_mul, s.ll, zero_kronecker]

theorem term_pair {i j : Fin r} (h : i <> j) : Anti (m.term s i) (m.term s j) :=
  (s.pair i j h).kronL ((m.circ i).comm (m.circ j))

theorem term_pairT {i j : Fin r} (h : i <> j) :
    Anti (m.term s i) (m.term s j)^T := by
  rw [term, term, kTr]
  exact (s.pairT i j h).kronL ((m.circ i).comm (m.circ j).tr)

theorem minus_pair {i j : Fin r} (h : i <> j) :
    Anti (m.minus s i) (m.minus s j) := by
  have p := m.term_pair s h
  exact ((p.subL (m.term_pairT s (Ne.symm h)).symm).symm.subL
    ((m.term_pairT s h).subL p.tr).symm).symm

theorem plus_pair {i j : Fin r} (h : i <> j) :
    Anti (m.plus s i) (m.plus s j) := by
  have p := m.term_pair s h
  exact (p.addL (m.term_pairT s (Ne.symm h)).symm).addR ((m.term_pairT s h).addL p.tr)

theorem mixed (i j : Fin r) : Anti (m.minus s i) (m.plus s j) := by
  by_cases h : i = j
  . subst j
    have t : (m.term s i)^T * (m.term s i)^T = 0 := by
      rw [<- transpose_mul, m.term_nil, transpose_zero]
    unfold minus plus Anti
    simp only [sub_mul, mul_sub, mul_add, add_mul, m.term_nil s, t]
    abel
  . have p := m.term_pair s h
    exact (p.subL (m.term_pairT s (Ne.symm h)).symm).addR ((m.term_pairT s h).subL p.tr)

theorem K_anti (d : Disjoint J L) : Anti (m.K s J) (m.K s L) := by
  rw [K_eq, K_eq]
  exact Anti.sumL fun i hi => Anti.sumR fun j hj =>
    m.minus_pair s (fun e => Finset.disjoint_left.mp d hi (by subst j; exact hj))

theorem C_term (i : Fin r) : Anti (C s) (m.term s i) :=
  (s.cl i).kronL (by rw [one_mul, mul_one])

theorem C_termT (i : Fin r) : Anti (C s) (m.term s i)^T := by
  have h := (m.C_term s i).tr
  rw [C, kTr, s.ct, transpose_one] at h
  exact h

theorem K_anti_H : Anti (m.K s J) (m.H s) := by
  rw [K_eq, H_eq]
  apply Anti.sumL
  intro i _
  exact ((m.C_term s i).symm.subL (m.C_termT s i).symm).addR
    (Anti.sumR fun j _ => m.mixed s i j)

theorem term_gram (i : Fin r) :
    m.term s i * (m.term s i)^T + (m.term s i)^T * m.term s i =
      ((2*(16:Int)^r) .* (1 : Sq I)) *K (m.b i * (m.b i)^T) := by
  rw [term, kTr, <- mul_kronecker_mul, <- mul_kronecker_mul,
      (m.circ i).tr.comm (m.circ i), <- add_kronecker, s.lt]

theorem K_gram_raw :
    m.K s J * (m.K s J)^T =
      ((2*(16:Int)^r) .* (1 : Sq I)) *K (J.sum fun i => m.b i * (m.b i)^T) := by
  rw [K_skew, mul_neg, K_eq, squareSum _ _ (fun _ _ => m.minus_pair s),
    <- Finset.sum_neg_distrib]
  have h (i : Fin r) : -(m.minus s i * m.minus s i) =
      ((2*(16:Int)^r) .* (1 : Sq I)) *K (m.b i * (m.b i)^T) := by
    rw [<- m.term_gram s i, minus, sub_mul, mul_sub, mul_sub,
      <- transpose_mul, term_nil, transpose_zero]
    abel
  simp_rw [h]
  ext p q
  simp [Matrix.sum_apply, Finset.mul_sum]

theorem K_gram {w : Int}
    (norm : (J.sum fun i => m.b i * (m.b i)^T) = w .* (1 : Sq (Cycle a))) :
    m.K s J * (m.K s J)^T = (2*(16:Int)^r*w) .* (1 : Family.Full I a) := by
  rw [K_gram_raw, norm, smul_kronecker, kronecker_smul,
    one_kronecker_one, smul_smul]

theorem K_empty : m.K s {} = 0 := by simp [K_eq]

theorem K_full : m.K s Finset.univ * (m.K s Finset.univ)^T =
    (2*(16:Int)^r*a) .* (1 : Family.Full I a) := m.K_gram s _ m.norm

theorem H_square : m.H s * m.H s =
    (Fintype.card (Prod I (Cycle a)) : Int) .* (1 : Family.Full I a) := by
  have p : Anti (C s) (Finset.univ.sum (m.plus s)) :=
    Anti.sumR fun i _ => (m.C_term s i).addR (m.C_termT s i)
  have q : C s * C s = (16:Int)^r .* (1 : Family.Full I a) := by
    rw [C, <- mul_kronecker_mul, one_mul, s.cc, smul_kronecker, one_kronecker_one]
  have eq (i : Fin r) : m.plus s i * m.plus s i = -(m.minus s i * m.minus s i) := by
    unfold plus minus
    rw [add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub, <- transpose_mul,
      m.term_nil, transpose_zero]
    abel
  have gram := m.K_full s
  rw [K_skew, mul_neg, K_eq, squareSum _ _ (fun _ _ => m.minus_pair s)] at gram
  rw [H_eq, p.squareAdd, q, squareSum _ _ (fun _ _ => m.plus_pair s)]
  simp_rw [eq]
  rw [Finset.sum_neg_distrib, gram, <- add_smul]
  congr 1
  simp only [Fintype.card_prod, Cycle, Fintype.card_fin, s.size]
  push_cast
  ring

end Masks
end OddPart
