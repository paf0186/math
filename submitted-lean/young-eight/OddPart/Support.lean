module
public import OddPart.Weights

/-! The support partition and the symmetric Hadamard matrix in
Young 2612.10047, Lemma 3.1. -/
@[expose] public section
namespace OddPart
open Matrix

variable {I : Type}

def Ternary (A : Sq I) : Prop := forall i j, A i j = 0 \/ A i j = 1 \/ A i j = -1
def Apart (A B : Sq I) : Prop := forall i j, A i j = 0 \/ B i j = 0

theorem Signed.unit {A : Sq I} (h : Signed A) (i j : I) :
    Membership.mem (unitary Int) (A i j) := by
  rcases h i j with e | e <;> simp [e, Unitary.mem_iff]

namespace Masks
variable {a r : Nat} [Fintype I] [DecidableEq I] (m : Masks a r) (s : Family I r)
  (J L : Finset (Fin r))

theorem absent (i j : I) {x y : Cycle a} (h : Blank (fun k => m.b k x y)) :
    m.YJ s J (i,x) (j,y) = 0 := by
  simp [YJ, term, Matrix.sum_apply, show forall k, m.b k x y = 0 from h]

theorem K_same (i j : I) (x : Cycle a) : m.K s J (i,x) (j,x) = 0 := by
  rw [K, Matrix.sub_apply, transpose_apply, m.absent s J i j (m.hole x),
    m.absent s J j i (m.hole x), sub_self]

theorem oriented (i j : I) {x y : Cycle a} (ne : x <> y)
    (p : Active (fun k => m.b k x y)) (z : Blank (fun k => m.b k y x)) :
    (m.H s (i,x) (j,y) = 1 \/ m.H s (i,x) (j,y) = -1) /\
    Exists fun k => forall S : Finset (Fin r),
      m.K s S (i,x) (j,y) = if Membership.mem S k then m.H s (i,x) (j,y) else 0 := by
  cases p with | intro k hk =>
  have pick (S : Finset (Fin r)) : m.YJ s S (i,x) (j,y) =
      if Membership.mem S k then s.l k i j * m.b k x y else 0 := by
    rw [YJ, Matrix.sum_apply]
    by_cases mem : Membership.mem S k
    . rw [ite_eq_left mem, Finset.sum_eq_single_of_mem k mem]
      . rfl
      . intro l _ hl
        simp [term, hk.2 l hl]
    . rw [ite_eq_right mem]
      apply Finset.sum_eq_zero
      intro l hl
      simp [term, hk.2 l (by intro e; subst l; exact mem hl)]
  have value : m.H s (i,x) (j,y) = s.l k i j * m.b k x y := by
    change (C (a:=a) s + (m.YJ s Finset.univ + (m.YJ s Finset.univ)^T)) (i,x) (j,y) = _
    simp [C, ne, pick, m.absent s Finset.univ j i z]
  rw [value]
  refine And.intro (signedMul (s.lEntry k i j) hk.1) (Exists.intro k ?_)
  intro S
  rw [K, Matrix.sub_apply, transpose_apply, m.absent s S j i z, sub_zero, pick]

theorem cell (p q : Prod I (Cycle a)) :
    (m.H s p q = 1 \/ m.H s p q = -1) /\
    (forall S : Finset (Fin r), m.K s S p q = 0) \/
    (m.H s p q = 1 \/ m.H s p q = -1) /\
      Exists fun k => Exists fun v : Int => (v = 1 \/ v = -1) /\
        forall S : Finset (Fin r), m.K s S p q = if Membership.mem S k then v else 0 := by
  cases p with | mk i x =>
  cases q with | mk j y =>
  by_cases e : x = y
  . subst y
    left
    refine And.intro ?_ (fun S => m.K_same s S i j x)
    have h : m.H s (i,x) (j,x) = s.c i j := by
      change (C (a:=a) s + (m.YJ s Finset.univ + (m.YJ s Finset.univ)^T)) (i,x) (j,x) = _
      simp [C, m.absent s Finset.univ i j (m.hole x), m.absent s Finset.univ j i (m.hole x)]
    rw [h]
    exact s.cEntry i j
  right
  rcases m.partition x y e with hp | hp
  . have h := m.oriented s i j e hp.1 hp.2
    cases h.2 with | intro k hk =>
    exact And.intro h.1 (Exists.intro k (Exists.intro _ (And.intro h.1 hk)))
  . have h := m.oriented s j i (Ne.symm e) hp.2 hp.1
    cases h.2 with | intro k hk =>
    have sym : m.H s (i,x) (j,y) = m.H s (j,y) (i,x) :=
      congrArg (fun M : Family.Full I a => M (j,y) (i,x)) (m.H_symm s)
    rw [sym]
    refine And.intro h.1 (Exists.intro k (Exists.intro (-m.H s (j,y) (i,x))
      (And.intro (by rcases h.1 with t | t <;> simp [t]) ?_)))
    intro S
    have sk : m.K s S (i,x) (j,y) = -m.K s S (j,y) (i,x) :=
      congrArg (fun M : Family.Full I a => M (j,y) (i,x)) (m.K_skew s S)
    rw [sk, hk]
    split <;> simp

theorem H_signed : Signed (m.H s) := by
  intro p q
  rcases m.cell s p q with h | h <;> exact h.1

theorem H_hadamard : (m.H s).IsHadamard := by
  constructor
  . exact (m.H_signed s).unit
  . rw [conjTranspose_eq_transpose_of_trivial, H_symm, H_square]
  . rw [conjTranspose_eq_transpose_of_trivial, H_symm, H_square]

theorem K_ternary : Ternary (m.K s J) := by
  intro p q
  rcases m.cell s p q with h | h
  . exact Or.inl (h.2 J)
  cases h.2 with | intro k hv =>
  cases hv with | intro v hv =>
  rw [hv.2]
  split
  . exact Or.inr hv.1
  . exact Or.inl rfl

theorem K_apart (d : Disjoint J L) : Apart (m.K s J) (m.K s L) := by
  intro p q
  rcases m.cell s p q with h | h
  . exact Or.inl (h.2 J)
  cases h.2 with | intro k hv =>
  cases hv with | intro v hv =>
  rw [hv.2, hv.2]
  by_cases e : Membership.mem J k
  . exact Or.inr (ite_eq_right (Finset.disjoint_left.mp d e))
  . exact Or.inl (ite_eq_right e)

theorem term_swap (k : Fin r) :
    Matrix.reindex (Equiv.prodComm I (Cycle a)) (Equiv.prodComm I (Cycle a))
      (m.term s k) = (m.b k *K s.l k) := by
  ext p q
  exact mul_comm _ _

end Masks
end OddPart
