import Eight.TwoSkew

/- Young 2612.10047, Section 4.2. Group the tensor indices before
multiplying by W2 so a missing pair has a common first index. -/
namespace Young.Eight
open OddPart Matrix

variable {I : Type} [DecidableEq I] [Fintype I] {P : Sq I} {w : Nat}

def bordered (A : Sq I) : Sq (Sum I I) := fromBlocks A 1 1 A

theorem borderedWeight (p : Skew P w) : Weight (bordered P) (w+1) := by
  constructor
  . intro i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact p.entries i j
      | inr j => exact symOne.entries i j
    | inr i =>
      cases j with
      | inl j => exact symOne.entries i j
      | inr j => exact p.entries i j
  . have e : P + P^T = 0 := by rw [p.tr, add_neg_cancel]
    unfold bordered
    rw [fromBlocks_transpose, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
    simp only [transpose_one, one_mul, mul_one, p.gram, e, smul_zero,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm P^T P, add_comm (1 : Sq I)]

theorem missingPair (p : Skew P w) (i : I) (x y : Fin 2) :
    (P *K W2) (i,x) (i,y) = 0 := by
  have z := (p.apartOne i i).resolve_left (by simp)
  simp [z]

variable {Q l u n x k e start : Nat}

structure First (Q l u : Nat) where
  C : Sq (Fin Q)
  T : Sq (Fin l)
  H : Sq (Fin l)
  conf : Skew C (Q-1)
  pair : Pair T H ((2*l-u-1)/2)

def First.core (f : First Q l u) :=
  (1 : Sq (Fin Q)) *K f.T + f.C *K f.H

theorem First.skew (f : First Q l u) :
    Skew f.core (1*((2*l-u-1)/2)+(Q-1)*l) :=
  ((symOne (I := Fin Q)).kronSkew f.pair.skew).add
    (f.conf.kron (f.pair.symWeight (Fintype.card_fin _)))
    (f.conf.apartOne.kron f.T f.H) (f.pair.anti.kronR (by rw [one_mul, mul_one]))

theorem Dimensions.half (_h : Dimensions x k start n e u Q) :
    2*(D k*e/2) = D k*e := by
  rw [show D k*e = 2*(g k*G k*e) by unfold D; ring, Nat.mul_div_cancel_left _ (by decide)]

theorem Dimensions.first (h : Dimensions x k start n e u Q) (P : Packets x k) :
    Nonempty (First Q (D k*e/2) u) := by
  have size : Q*(D k*e) <= x := h.order.trans_le h.limit
  have room := h.room
  have Lx := (Nat.le_mul_of_pos_left _ h.positive).trans size
  have Qx := (Nat.le_mul_of_pos_right _ (show 0 < D k*e by omega)).trans size
  cases P.skew h.positive Qx h.multiple with | intro C a =>
  cases a with | intro H c =>
  have low : 2*g k*(G k)^2 <= u :=
    le_trans (by gcongr; norm_num) h.small
  cases P.weighted h.oddE Lx (v:=D k*e-u) (by omega) low with | intro T a =>
  cases a with | intro W t =>
  refine Nonempty.intro (First.mk C T W c.skew ?_)
  rw [h.half]
  exact t

theorem Dimensions.firstWeight (h : Dimensions x k start n e u Q)
    (f : First Q (D k*e/2) u) : Weight (bordered (f.core *K W2)) n := by
  have hn := borderedWeight (f.skew.kron symW)
  have ord := h.order
  have le : D k*e <= n+u := (Nat.le_mul_of_pos_left _ h.positive).trans_eq ord
  have room := h.room
  have half := h.half
  have odd := h.oddU
  rw [Nat.odd_iff] at odd
  have eq : (Q-1)*(D k*e/2)*2 = n+u-D k*e := by
    rw [mul_assoc, mul_comm (D k*e/2), half, Nat.sub_mul, ord, one_mul]
  rw [one_mul, add_mul, eq, half] at hn
  convert hn using 1
  omega

end Young.Eight
