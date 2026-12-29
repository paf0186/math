module
public import OddPart.Interval

/-! Put aperiodic sequences on any sufficiently long cycle.
Different sequences can start at different offsets. -/
@[expose] public section
namespace OddPart
open Matrix
variable {q n : Nat} [NeZero q] [NeZero n] {I : Type} [Fintype I]

def residue (n : Nat) [NeZero n] (t : Nat) := Fin.ofNat n t

theorem residue_add (x y : Nat) :
    residue n (x+y) = residue n x + residue n y := by
  apply Fin.ext
  rw [residue, residue, residue, Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_ofNat,
    <- Nat.add_mod]

def inner (f : ZMod q -> I -> Int) (x y : ZMod q) : Int :=
  Finset.univ.sum fun i => f x i * f y i

structure Correlation (f : ZMod q -> I -> Int) : Prop where
  energy : (Finset.univ.sum fun x => inner f x x) = 2*(q:Int)
  lags : forall k : ZMod q, k <> 0 ->
    (Finset.univ.sum fun x : ZMod q =>
      if x.val < (x+k).val then inner f x (x+k) else 0) = 0

def termAt (n : Nat) [NeZero n] (f : ZMod q -> I -> Int) (x y : ZMod q) : Sq (Fin n) :=
  inner f x y .* shift (residue n x.val - residue n y.val)

theorem Correlation.upper {f : ZMod q -> I -> Int} (h : Correlation f) :
    (Finset.univ.sum fun x : ZMod q => Finset.univ.sum fun y : ZMod q =>
      if x.val < y.val then termAt n f x y else 0) = 0 := by
  have move (x : ZMod q) :
      (Finset.univ.sum fun y : ZMod q => if x.val < y.val then termAt n f x y else 0) =
      Finset.univ.sum fun k : ZMod q =>
        if x.val < (x+k).val then termAt n f x (x+k) else 0 :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun y : ZMod q => if x.val < y.val then termAt n f x y else 0)).symm
  simp_rw [move]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : k = 0
  . simp [e]
  have lag (x : ZMod q) (lt : x.val < (x+k).val) : (x+k).val = x.val + k.val := by
    by_cases le : q <= x.val + k.val
    . have := ZMod.val_add_val_of_le le
      have := k.val_lt
      omega
    exact ZMod.val_add_of_lt (by omega)
  conv_rhs => rw [<- zero_smul Int (shift (-residue n k.val)), <- h.lags k e, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases lt : x.val < (x+k).val
  . rw [ite_eq_left lt, ite_eq_left lt, termAt, lag x lt, residue_add, sub_add_cancel_left]
  . simp [lt]

theorem Correlation.cyclic {f : ZMod q -> I -> Int} (h : Correlation f) :
    (Finset.univ.sum fun x => Finset.univ.sum fun y => termAt n f x y) =
      (2*(q:Int)) .* (1 : Sq (Fin n)) := by
  let F (x y : ZMod q) : Sq (Fin n) := if x.val < y.val then termAt n f x y else 0
  have upper : (Finset.univ.sum fun x => Finset.univ.sum (F x)) = 0 := h.upper
  have lower : (Finset.univ.sum fun x => Finset.univ.sum fun y => (F y x)^T) = 0 := by
    rw [Finset.sum_comm]
    simpa only [Matrix.transpose_sum, transpose_zero] using congrArg Matrix.transpose upper
  have split (x y : ZMod q) : termAt n f x y =
      F x y + (F y x)^T + if x = y then inner f x x .* (1 : Sq (Fin n)) else 0 := by
    have rev : (termAt n f y x)^T = termAt n f x y := by
      have sym : inner f y x = inner f x y :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      rw [termAt, termAt, transpose_smul, sh_tr, neg_sub, sym]
    by_cases e : x = y
    . subst y
      simp [termAt, F, sh_zero]
    rcases lt_or_gt_of_ne (fun eq => e (ZMod.val_injective _ eq)) with lt | gt
    . simp [F, lt, lt.not_gt, e]
    . simp [F, gt, gt.not_gt, rev, e]
  simp_rw [split, Finset.sum_add_distrib]
  rw [upper, lower, zero_add, zero_add]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [<- Finset.sum_smul, h.energy]

def embedSeq (n : Nat) [NeZero n] (f : ZMod q -> I -> Int) (d : I -> Nat)
    (i : I) : Sq (Fin n) :=
  Finset.univ.sum fun t : ZMod q => f t i .* shift (residue n (d i + t.val))

theorem Correlation.gram {f : ZMod q -> I -> Int} (h : Correlation f) (d : I -> Nat) :
    (Finset.univ.sum fun i => embedSeq n f d i * (embedSeq n f d i)^T) =
      ((2*q:Nat):Int) .* (1 : Sq (Fin n)) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, <- h.cyclic]
  simp only [embedSeq, Matrix.transpose_sum, Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [termAt, inner, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sh_tr, sh_mul,
    residue_add, residue_add, <- sub_eq_add_neg, add_sub_add_left_eq_sub]

end OddPart
