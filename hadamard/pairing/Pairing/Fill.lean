import Pairing.Retained
import Young.Dyadic

open Matrix
namespace Young.Witness

variable {J L : Type} [Fintype J] [DecidableEq J] [DecidableEq L]
  {N b : Nat} {S : J -> Finset L} (w : Witness N S)

/-- One square sign block for each label, on the original columns. -/
structure Blocks (U : Matrix J J Real) : Prop where
  hit : forall i j, w.lab i = w.lab j -> Membership.mem (unitary Real) (U i j)
  miss : forall i j, Not (w.lab i = w.lab j) -> U i j = 0

variable {w} {U V : Matrix J J Real}

theorem block_miss (a : w.Blocks U) {i j : J}
    (h : Not (Membership.mem (S i) (w.lab j))) : (w.W * U) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : w.lab k = w.lab j
  case pos => rw [w.absent (i := i) (j := k) (by rwa [hk]), zero_mul]
  case neg => rw [a.miss k j hk, mul_zero]

private theorem block_hit (a : w.Blocks U) {i j : J} (h : Membership.mem (S i) (w.lab j)) :
    Membership.mem (unitary Real) ((w.W * U) i j) := by
  have inc := w.inc i (w.lab j)
  rw [ite_eq_left h] at inc
  cases Finset.exists_ne_zero_of_sum_ne_zero (inc.trans_ne one_ne_zero) with
  | intro c hc =>
    have hc' : w.lab c = w.lab j := by
      by_contra hn
      exact hc.2 (ite_eq_right hn)
    have unit := (w.unit i c).resolve_left fun he => hc.2 (by simp [he])
    suffices eq : (w.W * U) i j = w.W i c * U c j by
      rw [eq]
      exact Submonoid.mul_mem _ unit (a.hit c j hc')
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single c ?_ (fun hn => (hn hc.1).elim)
    intro k _ hne
    by_cases hk : w.lab k = w.lab j
    case neg => rw [a.miss k j hk, mul_zero]
    case pos =>
      have le := Finset.add_le_sum (s := Finset.univ)
        (f := fun k => if w.lab k = w.lab j then (w.W i k)^2 else 0)
        (fun _ _ => by split <;> positivity) (Finset.mem_univ k) hc.1 hne
      rw [inc, ite_eq_left hk, ite_eq_left hc'] at le
      have sq : w.W i c * w.W i c = 1 := by simpa using unit.1
      have zero : w.W i k = 0 := by nlinarith
      rw [zero, zero_mul]

variable [Fintype L] {p : Matching S} (u : Matching.Orientation p)

open Matching

noncomputable def fill (w : Witness N S) (u : Orientation p) (U V : Matrix J J Real) :=
  w.W * U + signed u * w.W * V

theorem fill_sign (a : w.Blocks U) (d : w.Blocks V) (i j : J) :
    Membership.mem (unitary Real) (w.fill u U V i j) := by
  rw [fill, Matrix.add_apply, Matrix.mul_assoc, act]
  have step : Membership.mem (S (p.val i)) (w.lab j) <-> Not (Membership.mem (S i) (w.lab j)) :=
    by rw [p.property.2, Finset.mem_compl]
  by_cases h : Membership.mem (S i) (w.lab j)
  case pos =>
    rw [block_miss d (mt step.mp (not_not.mpr h)), mul_zero, add_zero]
    exact block_hit a h
  case neg =>
    rw [block_miss a h, zero_add]
    exact Submonoid.mul_mem _ (sign_unit u i) (block_hit d (step.mpr h))

theorem fill_gram (w : Witness N S) (pos : 0 < N) (U V : Matrix J J Real) :
    (w.fill u U V).transpose * w.fill u U V =
      HSMul.hSMul (N : Real) (U.transpose * U + V.transpose * V) +
        (U.transpose * (w.K u * V) - V.transpose * (w.K u * U)) := by
  let B := signed u * w.W
  have bg : B.transpose * B = w.W.transpose * w.W := by
    unfold B
    rw [transpose_mul, Matrix.mul_assoc, <- Matrix.mul_assoc (signed u).transpose,
      orthogonal, Matrix.one_mul]
  have bw : B.transpose * w.W = -w.K u := by
    rw [<- w.K_skew u, K, transpose_mul w.W.transpose, transpose_transpose]
  have part (X Y A C : Matrix J J Real) :
      (X * A).transpose * (Y * C) = A.transpose * ((X.transpose * Y) * C) := by
    simp only [transpose_mul, Matrix.mul_assoc]
  change (w.W * U + B * V).transpose * (w.W * U + B * V) = _
  rw [transpose_add, add_mul, mul_add, mul_add, part, part, part, part, bg, bw,
    show w.W.transpose * B = w.K u from rfl, w.columns pos]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, neg_mul, mul_neg, smul_add]
  abel

private theorem cross_zero (a : w.Blocks U) (d : w.Blocks V) {i j : J}
    (h : w.lab i = w.lab j) : (U.transpose * (w.K u * V)) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [transpose_apply]
  by_cases hx : w.lab x = w.lab i
  case neg => rw [a.miss x i hx, zero_mul]
  case pos =>
    suffices eq : (w.K u * V) x j = 0 by rw [eq, mul_zero]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : w.lab y = w.lab j
    case neg => rw [d.miss y j hy, mul_zero]
    case pos => rw [w.K_zero u (hx.trans (h.trans hy.symm)), zero_mul]

omit [Fintype L] in
private theorem same_zero (a : w.Blocks U) {i j : J} (h : Not (w.lab i = w.lab j)) :
    (U.transpose * U) i j = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro x _
  rw [transpose_apply]
  by_cases hx : w.lab x = w.lab i
  case neg => rw [a.miss x i hx, zero_mul]
  case pos => rw [a.miss x j (fun hy => h (hx.symm.trans hy)), mul_zero]

theorem hadamard_columns {A : Matrix J J Real}
    (s : forall i j, Membership.mem (unitary Real) (A i j)) :
    A.IsHadamard <-> A.transpose * A = HSMul.hSMul (Fintype.card J : Real)
      (1 : Matrix J J Real) := by
  constructor
  case mp =>
    intro ha
    simpa only [conjTranspose_eq_transpose_of_trivial] using ha.conjTranspose_mul
  case mpr =>
    intro h
    refine Matrix.IsHadamard.mk s ?_ ?_ <;> rw [conjTranspose_eq_transpose_of_trivial]
    case refine_2 => exact h
    cases isEmpty_or_nonempty J with
    | inl empty => exact Subsingleton.elim _ _
    | inr ne =>
      have pos : Not ((Fintype.card J : Real) = 0) := by exact_mod_cast Fintype.card_pos.ne'
      have hh := columnGram pos (P := A.transpose) (by rwa [transpose_transpose])
      rwa [transpose_transpose] at hh

/-- Farrell 2612.10590, Section 4, with arbitrary width b. -/
theorem fill_iff (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) :
    (w.fill u U V).IsHadamard <->
      And (U.transpose * U + V.transpose * V =
        HSMul.hSMul (2 * (b : Real)) (1 : Matrix J J Real))
        (U.transpose * (w.K u * V) = V.transpose * (w.K u * U)) := by
  have target : HSMul.hSMul (Fintype.card J : Real) (1 : Matrix J J Real) =
      HSMul.hSMul (N : Real) (HSMul.hSMul (2 * (b : Real)) (1 : Matrix J J Real)) := by
    rw [smul_smul, rows]
    push_cast
    ring_nf
  rw [hadamard_columns (fill_sign u a d), fill_gram u w pos, target]
  constructor
  case mpr =>
    intro h
    rw [h.1, h.2, sub_self, add_zero]
  case mp =>
    intro h
    have diag : U.transpose * U + V.transpose * V =
        HSMul.hSMul (2 * (b : Real)) (1 : Matrix J J Real) := by
      ext i j
      by_cases he : w.lab i = w.lab j
      case neg =>
        have ne : Not (i = j) := fun e => he (congrArg w.lab e)
        simp [same_zero a he, same_zero d he, ne]
      case pos =>
        have eq := congrArg (fun M : Matrix J J Real => M i j) h
        have hN : 0 < (N : Real) := by exact_mod_cast pos
        apply (mul_left_cancel_iff_of_pos hN).mp
        simpa only [Matrix.add_apply, Matrix.sub_apply, cross_zero u a d he,
          cross_zero u d a he, sub_zero, add_zero, Matrix.smul_apply, smul_eq_mul] using eq
    rw [diag, add_eq_left, sub_eq_zero] at h
    exact And.intro diag h

end Young.Witness
