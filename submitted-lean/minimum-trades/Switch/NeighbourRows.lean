module

public import Switch.Converse
public import Switch.Relabel

/-! The line operations in Section 3 of Minimum trades in Hadamard matrices.
A pair is an unordered set. Fixing an order once for each set lets two
independent bits record the two signs. -/

@[expose] public section
open Finset Matrix
namespace Switch.Neighbours
noncomputable section
variable {n : Nat} {H Y : Mat n} {i j : Fin n}

abbrev Neighbour (H : Mat n) := {Y : Mat n // Y.IsHadamard /\ dist H Y = n}

def flip (H : Mat n) (D : Fin n -> Finset (Fin n)) : Mat n :=
  Matrix.of fun i j => if Membership.mem (D i) j then -H i j else H i j

theorem flip_signs (h : Signs H) (D : Fin n -> Finset (Fin n)) :
    Signs (flip H D) := by
  intro i j
  rw [flip,of_apply]
  split <;> rcases h i j with e|e <;> simp [e,Sign]

theorem flip_dif (h : Signs H) (D : Fin n -> Finset (Fin n)) (i : Fin n) :
    dif H (flip H D) i = D i := by
  ext j
  by_cases e : Membership.mem (D i) j <;>
    rcases h i j with a|a <;> simp [flip,e,a]

theorem flip_of_dif (h : Signs H) (g : Signs Y) {D : Fin n -> Finset (Fin n)}
    (d : forall i, dif H Y i = D i) : flip H D = Y := by
  ext i j
  rw [flip, of_apply, <- d]
  split
  . next a => exact (changed_sign h g a).symm
  . next a => exact not_ne_iff.mp (mt mem_dif.mpr a)

def block (R C : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  if Membership.mem R i then C else {}

theorem block_mask (h : Signs H) (R C : Finset (Fin n)) :
    Twenty.Masked H (flip H (block R C)) R C := by
  intro i j
  rw [<- mem_dif,flip_dif h]
  by_cases hi : Membership.mem R i <;> simp [block,hi]

theorem mask_rows {R C : Finset (Fin n)} (m : Twenty.Masked H Y R C)
    (c : C.Nonempty) : rows H Y = R := by
  ext i
  rw [mem_rows]
  constructor
  . intro non
    exact ((m i _).mp (mem_dif.mp non.choose_spec)).1
  . intro hi
    exact Exists.intro c.choose (mem_dif.mpr ((m i _).mpr (And.intro hi c.choose_spec)))

def line (H : Mat n) (i : Fin n) := flip H (block {i} univ)

theorem line_rows (h : Signs H) (i : Fin n) : rows H (line H i) = {i} :=
  mask_rows (block_mask h _ _) (Exists.intro i (mem_univ i))

theorem line_ok (h : H.IsHadamard) (i : Fin n) :
    (line H i).IsHadamard /\ dist H (line H i) = n := by
  apply rectangle_ok h (flip_signs (signs h) _)
  refine Exists.intro {i} (Exists.intro univ (And.intro (by simp)
    (And.intro ?_ (block_mask (signs h) _ _))))
  intro u hu v hv p _ q _
  rw [mem_singleton.mp hu,mem_singleton.mp hv,(signs h i p).sq,(signs h i q).sq]

abbrev Pair (n : Nat) := {R : Finset (Fin n) // R.card = 2}

def first (P : Pair n) := (card_eq_two.mp P.property).choose
def second (P : Pair n) := (card_eq_two.mp P.property).choose_spec.choose

theorem pair_spec (P : Pair n) :
    Ne (first P) (second P) /\ P.val = {first P, second P} :=
  (card_eq_two.mp P.property).choose_spec.choose_spec

def unitSign (b : Bool) : Int := if b then 1 else -1

theorem unitSign_mem (b : Bool) : Sign (unitSign b) := by
  cases b <;> simp [unitSign,Sign]

def factor (i j : Fin n) (a b : Bool) (k : Fin n) : Int :=
  if k = i then unitSign a else if k = j then unitSign b else 1

theorem factor_mem (i j : Fin n) (a b : Bool) (k : Fin n) :
    Sign (factor i j a b k) := by
  unfold factor
  split
  . exact unitSign_mem _
  . split
    . exact unitSign_mem _
    . exact .inl rfl

abbrev SwapData (n : Nat) := Prod (Pair n) (Prod Bool Bool)

def swapRows (H : Mat n) (x : SwapData n) : Mat n :=
  Matrix.of fun k t => factor (first x.1) (second x.1) x.2.1 x.2.2 k *
    H (Equiv.swap (first x.1) (second x.1) k) t

theorem swap_spec (H : Mat n) (x : SwapData n) :
    CopyRow H (swapRows H x) (first x.1) (second x.1) /\
    CopyRow H (swapRows H x) (second x.1) (first x.1) /\
    forall k, Ne k (first x.1) -> Ne k (second x.1) -> forall t, swapRows H x k t = H k t := by
  refine And.intro ?_ (And.intro ?_ ?_)
  . exact Exists.intro _ (And.intro (unitSign_mem x.2.1) (by
      intro t
      simp [swapRows,factor]))
  . exact Exists.intro _ (And.intro (unitSign_mem x.2.2) (by
      intro t
      simp [swapRows,factor,Ne.symm (pair_spec x.1).1]))
  . intro k ki kj t
    simp [swapRows,factor,ki,kj,Equiv.swap_apply_of_ne_of_ne ki kj]

theorem swap_ok (h : H.IsHadamard) (x : SwapData n) :
    (swapRows H x).IsHadamard /\ dist H (swapRows H x) = n :=
  exchange_ok h (fun _ _ => (factor_mem _ _ _ _ _).mul (signs h _ _))
    (Exists.intro _ (Exists.intro _ (And.intro (pair_spec x.1).1 (swap_spec H x))))

theorem exchange_rows (h : H.IsHadamard) (ij : Ne i j) (a : CopyRow H Y i j)
    (b : CopyRow H Y j i) (out : forall k, Ne k i -> Ne k j -> forall t, Y k t = H k t) :
    rows H Y = {i,j} := by
  have pos : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hi := copy_count h ij a
  have hj := copy_count h (Ne.symm ij) b
  ext k
  by_cases ki : k = i
  . subst k
    simp [<- card_pos,show 0 < (dif H Y i).card by omega]
  by_cases kj : k = j
  . subst k
    simp [<- card_pos,show 0 < (dif H Y j).card by omega]
  simp [dif,ki,kj,out k ki kj]

theorem swap_rows (h : H.IsHadamard) (x : SwapData n) :
    rows H (swapRows H x) = x.1.val := by
  have a := swap_spec H x
  exact (exchange_rows h (pair_spec x.1).1 a.1 a.2.1 a.2.2).trans (pair_spec x.1).2.symm

theorem bit_unique {x : Int} (hx : Sign x) {a b : Bool}
    (e : unitSign a * x = unitSign b * x) : a = b := by
  cases a <;> cases b <;> rcases hx with t|t <;> simp [unitSign,t] at *

theorem swap_injective (h : H.IsHadamard) : Function.Injective (swapRows H) := by
  intro x y e
  have ep : x.1 = y.1 := Subtype.ext (by rw [<- swap_rows h x,e,swap_rows h])
  apply Prod.ext ep
  apply Prod.ext
  . have t := congrArg (fun M : Mat n => M (first y.1) (first y.1)) e
    simp only [swapRows,of_apply,ep,factor,ite_true,Equiv.swap_apply_left] at t
    exact bit_unique (signs h _ _) t
  . have t := congrArg (fun M : Mat n => M (second y.1) (first y.1)) e
    simp only [swapRows,of_apply,ep,factor,ite_eq_right (Ne.symm (pair_spec y.1).1),
      ite_true,Equiv.swap_apply_right] at t
    exact bit_unique (signs h _ _) t

abbrev RowData (n : Nat) := Sum (Fin n) (SwapData n)

def rowOp (H : Mat n) : RowData n -> Mat n := Sum.elim (line H) (swapRows H)

theorem row_injective (h : H.IsHadamard) : Function.Injective (rowOp H) := by
  refine Function.Injective.sumElim ?_ (swap_injective h) ?_
  . intro i j e
    have eq := congrArg (rows H) e
    simpa only [line_rows (signs h),singleton_inj] using eq
  . intro i x e
    have eq := congrArg (fun M => (rows H M).card) e
    simp only [line_rows (signs h),card_singleton,swap_rows h,x.1.property] at eq
    omega

theorem row_ok (h : H.IsHadamard) (x : RowData n) :
    (rowOp H x).IsHadamard /\ dist H (rowOp H x) = n := by
  cases x
  . exact line_ok h _
  . exact swap_ok h _

theorem row_small (h : H.IsHadamard) (x : RowData n) :
    (rows H (rowOp H x)).card <= 2 := by
  cases x
  . simp [rowOp,line_rows (signs h)]
  . next x => simp [rowOp,swap_rows h,x.1.property]

/-- Each affected row changes at least half its entries. This keeps the
row and column operations disjoint once the order exceeds four. -/
theorem row_wide (h : H.IsHadamard) (big : 4 < n) (x : RowData n) :
    2 < (rows H.transpose (rowOp H x).transpose).card := by
  have ok := row_ok h x
  have non := nonempty_of_dist ok.2 (by omega)
  have area := exact_row h ok.1 ok.2 non.choose_spec
  have le := card_le_card (s := dif H (rowOp H x) non.choose)
    (t := rows H.transpose (rowOp H x).transpose) (fun _ m => col_mem m)
  by_contra! small
  have := Nat.mul_le_mul (row_small h x) (le.trans small)
  omega

theorem unitSign_bit {s : Int} (hs : Sign s) : unitSign (decide (s = 1)) = s := by
  rcases hs with rfl|rfl <;> simp [unitSign]

/-- This also covers two-row rectangles. The two signed copies are
determined by the affected rows, whatever their changed columns are. -/
theorem row_onto (h : H.IsHadamard) (g : Y.IsHadamard) (big : 4 < n)
    (d : dist H Y = n) (small : (rows H Y).card <= 2) :
    Exists fun x => rowOp H x = Y := by
  have pos := card_pos.mpr (nonempty_of_dist d (by omega))
  by_cases one : (rows H Y).card = 1
  . have singleton := card_eq_one.mp one
    let i := singleton.choose
    have eq : rows H Y = {i} := singleton.choose_spec
    refine Exists.intro (.inl i) (flip_of_dif (signs h) (signs g) ?_)
    intro k
    by_cases ki : k = i
    . subst k
      have e := exact_row h g d (show Membership.mem (rows H Y) i by simp [eq])
      rw [one,one_mul] at e
      simpa [block] using eq_univ_of_card (dif H Y i) (by simpa using e)
    . have out := outside (H := H) (Y := Y) (i := k) (by simp [eq,ki])
      simp [dif,block,ki,out]
  have two : (rows H Y).card = 2 := by omega
  let P : Pair n := Subtype.mk (rows H Y) two
  have eq : rows H Y = {first P,second P} := (pair_spec P).2
  have ij := (pair_spec P).1
  have hi : Membership.mem (rows H Y) (first P) := by rw [eq]; simp
  have hj : Membership.mem (rows H Y) (second P) := by rw [eq]; simp
  have a := copy_of_pair h g d two hi hj ij
  have b := copy_of_pair h g d two hj hi (Ne.symm ij)
  refine Exists.intro (.inr (P,decide (a.choose = 1),decide (b.choose = 1))) ?_
  ext k t
  by_cases ki : k = first P
  . subst k
    simp only [rowOp,Sum.elim_inr,swapRows,of_apply,factor,ite_true,Equiv.swap_apply_left]
    rw [unitSign_bit a.choose_spec.1]
    exact (a.choose_spec.2 t).symm
  by_cases kj : k = second P
  . subst k
    simp only [rowOp,Sum.elim_inr,swapRows,of_apply,factor,ite_eq_right (Ne.symm ij),
      ite_true,Equiv.swap_apply_right]
    rw [unitSign_bit b.choose_spec.1]
    exact (b.choose_spec.2 t).symm
  have out := outside (H := H) (Y := Y) (i := k) (by rw [eq]; simp [ki,kj])
  simp [rowOp,swapRows,factor,ki,kj,Equiv.swap_apply_of_ne_of_ne ki kj,out]

theorem row_equivalent (h : H.IsHadamard) (x : RowData n) : Twenty.Equivalent H (rowOp H x) := by
  cases x
  . next i =>
      have m := block_mask (signs h) {i} univ
      exact (m.transpose.lines (signs h.transpose) (signs (line_ok h i).1.transpose)
        rfl).of_transpose
  . next x =>
      refine Exists.intro (Equiv.swap (first x.1) (second x.1)) (Exists.intro 1
        (Exists.intro (factor (first x.1) (second x.1) x.2.1 x.2.2) (Exists.intro (fun _ => 1)
          (And.intro (factor_mem _ _ _ _) (And.intro (fun _ => .inl rfl) ?_)))))
      intro i j
      simp [rowOp,swapRows]

theorem row_card (n : Nat) : Nat.card (RowData n) = n + 4 * n.choose 2 := by
  rw [Nat.card_eq_fintype_card]
  simp only [RowData,SwapData,Pair,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,Fintype.card_finset_len]
  ring

end
end Switch.Neighbours
