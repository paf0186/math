import Teravainen.Faces
import Teravainen.Count

/-! Counting block assignments of a cube, T Section 7, p. 52. -/

open Finset Review.Lemma1
noncomputable section
namespace Teravainen

variable {k B : Nat} {X L : Real}

def start (X L : Real) (a : Fin B) := X + (a.val : Real) * L

def Fits (X L : Real) (j : Vertex k -> Fin B) : Prop :=
  exists p : Cube k, forall v, vtx p.1 p.2 v IN seg (start X L (j v)) L

private def origin (j : Vertex k -> Fin B) : Fin B := j (fun _ => false)
private def unitLabel (j : Vertex k -> Fin B) (i : Fin k) : Fin B := j (Pi.single i true)

private def step (j : Vertex k -> Fin B) (i : Fin k) : Int :=
  ((unitLabel j i).val : Int) - (origin j).val

private def residual (j : Vertex k -> Fin B) (v : Vertex k) : Int :=
  ((j v).val : Int) - vtx ((origin j).val : Int) (step j) v

private theorem residual_le (hL : 0 < L) {j : Vertex k -> Fin B}
    (hj : Fits X L j) (v : Vertex k) :
    |residual j v| <= (k : Int) + 1 := by
  cases hj with | intro p hp =>
  have inside (u : Vertex k) := mem_seg.mp (hp u)
  have base : X + ((origin j).val : Real) * L < (p.1 : Real) /\
      (p.1 : Real) <= X + ((origin j).val : Real) * L + L := by
    simpa only [start, origin, vtx_zero] using inside (fun _ => false)
  have each (i : Fin k) :
      |(p.2 i : Real) - (step j i : Real) * L| <= L := by
    have t := inside (Pi.single i true)
    rw [vtx_single, Int.cast_add] at t
    unfold step unitLabel
    push_cast
    unfold start at t
    rw [abs_le]
    constructor <;> linarith
  let s (i : Fin k) := if v i then p.2 i else 0
  let t (i : Fin k) := if v i then step j i else 0
  have err : |((univ.sum s : Int) : Real) - ((univ.sum t : Int) : Real) * L| <= k * L := by
    rw [Int.cast_sum, Int.cast_sum, sum_mul, <- sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have q : (k : Real) * L = univ.sum (fun _ : Fin k => L) := by simp
    rw [q]
    refine sum_le_sum fun i _ => ?_
    split
    next => exact each i
    next => simp [hL.le]
  have whole := inside v
  unfold start vtx at whole
  simp only [Int.cast_add] at whole
  rw [abs_le] at err
  have claim : |(residual j v : Real)| * L <= ((k : Real) + 1) * L := by
    rw [<- abs_of_pos hL, <- abs_mul, abs_le]
    simp only [abs_of_pos hL, residual, vtx, Int.cast_sub, Int.cast_add, Int.cast_natCast]
    unfold s t at err
    constructor <;> linarith
  have q : |(residual j v : Real)| <= (k : Real) + 1 := by
    by_contra! gt
    exact (not_lt.mpr claim) (mul_lt_mul_of_pos_right gt hL)
  exact_mod_cast q

open Classical in
def labels (k B : Nat) (X L : Real) : Finset (Vertex k -> Fin B) :=
  univ.filter (Fits X L)

def multiplicity (k : Nat) : Nat := (2 * k + 3) ^ (2 ^ k)

/-- Only the origin and the k adjacent vertices need unrestricted labels. -/
theorem labels_card (k B : Nat) (X : Real) (hL : 0 < L) :
    (labels k B X L).card <= B ^ (k+1) * multiplicity k := by
  classical
  let codes := SProd.sprod (univ : Finset (Prod (Fin B) (Fin k -> Fin B)))
    (Fintype.piFinset fun _ : Vertex k => Icc (-((k : Int)+1)) ((k : Int)+1))
  let encode (j : Vertex k -> Fin B) := ((origin j, unitLabel j), residual j)
  have cnt : codes.card = B ^ (k+1) * multiplicity k := by
    have m : (Icc (-((k : Int)+1)) ((k : Int)+1)).card = 2*k+3 := by
      rw [Int.card_Icc]
      omega
    simp only [codes, card_product, card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_piFinset, prod_const, Fintype.card_bool, m,
      multiplicity, pow_succ, Nat.mul_comm B]
  rw [<- cnt]
  refine card_le_card_of_injOn encode ?_ ?_
  next =>
    intro j hj
    exact mem_product.mpr (And.intro (mem_univ _) (Fintype.mem_piFinset.mpr fun v =>
      mem_Icc.mpr (abs_le.mp (residual_le hL (mem_filter.mp hj).2 v))))
  next =>
    intro j _ l _ he
    have ho : origin j = origin l := congrArg (fun u => u.1.1) he
    have hu : unitLabel j = unitLabel l := congrArg (fun u => u.1.2) he
    have hr : residual j = residual l := congrArg Prod.snd he
    funext v
    have r := congrFun hr v
    have hs : step j = step l := by funext i; simp only [step, ho, hu]
    simp only [residual, hs, ho] at r
    exact Fin.ext (by omega)

theorem partition (B : Nat) (X : Real) (hL : 0 < L) (f : Int -> Real) (n : Int) :
    mask (seg X (B * L)) f n = univ.sum fun a : Fin B => mask (seg (start X L a) L) f n := by
  induction B with
  | zero => simp [mask, mem_seg]
  | succ B ih =>
    rw [Fin.sum_univ_castSucc]
    change _ = (univ.sum fun a : Fin B => mask (seg (start X L a) L) f n) +
      mask (seg (X + B * L) L) f n
    rw [<- ih]
    have b0 : 0 <= (B : Real) * L := by positivity
    simp only [mask, mem_seg, Nat.cast_add, Nat.cast_one]
    split_ifs <;> first | ring1 | exfalso; grind

end Teravainen
