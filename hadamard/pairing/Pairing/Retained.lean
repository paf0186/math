import Pairing.Signed

open Matrix
namespace Young

variable {J L : Type} [Fintype J] [DecidableEq J] [DecidableEq L]

/-- The data inside Pattern, kept so that a later fill uses the same matrix. -/
structure Witness (N : Nat) (S : J -> Finset L) where
  W : Matrix J J Real
  lab : J -> L
  gram : W * W.transpose = HSMul.hSMul (N : Real) (1 : Matrix J J Real)
  unit : forall i j, Or (W i j = 0) (Membership.mem (unitary Real) (W i j))
  inc : forall i l, Finset.univ.sum (fun j => if lab j = l then (W i j)^2 else 0) =
    @ite Real (Membership.mem (S i) l) (Classical.propDecidable _) 1 0

namespace Witness

variable {N b : Nat} {S : J -> Finset L} (w : Witness N S)

theorem iff_pattern : Nonempty (Witness N S) <-> Pattern N (fun i l => Membership.mem (S i) l) := by
  constructor
  case mp =>
    exact fun a => a.elim fun d => Exists.intro d.W (Exists.intro d.lab
      (And.intro d.gram (And.intro d.unit d.inc)))
  case mpr =>
    intro h
    cases h with
    | intro W h =>
      cases h with
      | intro lab h => exact Nonempty.intro (Witness.mk W lab h.1 h.2.1 h.2.2)

theorem absent {i j : J} (h : Not (Membership.mem (S i) (w.lab j))) : w.W i j = 0 := by
  have inc := w.inc i (w.lab j)
  rw [ite_eq_right h, Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => by split <;> positivity)] at inc
  simpa using inc j (Finset.mem_univ _)

theorem columns (pos : 0 < N) : w.W.transpose * w.W = HSMul.hSMul (N : Real) (1 : Matrix J J Real) :=
  columnGram (by exact_mod_cast pos.ne') w.gram

variable [Fintype L] {p : Matching S} (u : Matching.Orientation p)

open Matching

theorem width (pos : 0 < N) (rows : Fintype.card J = 2 * N * b) (h : BalancedCounts S)
    (l : L) : Fintype.card {j // w.lab j = l} = b := by
  cases h.exists_pairs l (rows.trans (Nat.mul_assoc _ _ _)) with
  | intro e he =>
    have total : Finset.univ.sum (fun i =>
        Finset.univ.sum (fun j => if w.lab j = l then (w.W i j)^2 else 0)) = (N : Real) * b := by
      rw [<- e.sum_comp]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, w.inc]
      simp [(fun i => (he i).2), (fun i => (he i).1)]
    have col (j : J) : Finset.univ.sum (fun i => (w.W i j)^2) = (N : Real) := by
      simpa [Matrix.mul_apply, pow_two] using
        congrArg (fun M : Matrix J J Real => M j j) (w.columns pos)
    have subtotal (j : J) : Finset.univ.sum (fun i =>
        if w.lab j = l then (w.W i j)^2 else 0) = if w.lab j = l then (N : Real) else 0 := by
      split <;> simp [col]
    rw [Finset.sum_comm] at total
    simp_rw [subtotal] at total
    rw [<- Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm] at total
    rw [Fintype.card_subtype]
    have hN : 0 < (N : Real) := by exact_mod_cast pos
    exact_mod_cast (mul_left_cancel_iff_of_pos hN).mp total

noncomputable def K : Matrix J J Real := w.W.transpose * (signed u * w.W)

theorem K_skew : (w.K u).transpose = -w.K u := by
  simp only [K, transpose_mul, transpose_transpose, skew, mul_neg, neg_mul, Matrix.mul_assoc]

theorem K_gram (pos : 0 < N) :
    (w.K u).transpose * w.K u = HSMul.hSMul ((N : Real) ^ 2) (1 : Matrix J J Real) := by
  calc
    _ = w.W.transpose * ((signed u).transpose * (w.W * w.W.transpose) * signed u) * w.W := by
      simp only [K, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = _ := by
      rw [w.gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, orthogonal,
        Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, w.columns pos, smul_smul, pow_two]

theorem K_zero {a b : J} (h : w.lab a = w.lab b) : w.K u a b = 0 := by
  rw [K, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [transpose_apply, act]
  by_cases seen : Membership.mem (S i) (w.lab a)
  case neg => rw [w.absent seen, zero_mul]
  case pos =>
    have missing : Not (Membership.mem (S (p.val i)) (w.lab b)) := by
      rw [p.property.2, <- h, Finset.mem_compl]
      exact not_not.mpr seen
    rw [w.absent missing, mul_zero, mul_zero]

end Witness
end Young
