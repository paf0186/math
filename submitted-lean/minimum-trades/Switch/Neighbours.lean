module

public import Switch.NeighbourRows

/-! Labelled neighbours in Section 3 of Minimum trades in Hadamard matrices.
The two remaining families are indexed by pairs of sets and by permutations.
The map to matrices is injective before any relabelling. -/

@[expose] public section
open Finset Matrix
namespace Switch.Neighbours
noncomputable section
variable {n : Nat} {H Y : Mat n}

/-- Each pair of sets is counted once. Flat means that each pair of rows
has constant relative sign throughout the column set. -/
abbrev Large (H : Mat n) :=
  {z : Prod (Finset (Fin n)) (Finset (Fin n)) //
    2 < z.1.card /\ 2 < z.2.card /\ z.1.card * z.2.card = n /\
    forall i, Membership.mem z.1 i -> forall j, Membership.mem z.1 j -> Flat H i j z.2}

/-- The skew condition of Diagonal, with one column assigned to each row. -/
abbrev Admissible (H : Mat n) :=
  {p : Equiv.Perm (Fin n) // forall i j, Ne i j ->
    H i (p i) * H j (p i) = -(H i (p j) * H j (p j))}

def q (H : Mat n) : Nat := Nat.card (Large H)
def s (H : Mat n) : Nat := Nat.card (Admissible H)

def rectOp (H : Mat n) (z : Large H) := flip H (block z.val.1 z.val.2)

theorem rect_ok (h : H.IsHadamard) (z : Large H) :
    (rectOp H z).IsHadamard /\ dist H (rectOp H z) = n :=
  rectangle_ok h (flip_signs (signs h) _)
    (Exists.intro z.val.1 (Exists.intro z.val.2
      (And.intro z.property.2.2.1 (And.intro z.property.2.2.2 (block_mask (signs h) _ _)))))

theorem rect_rows (h : Signs H) (z : Large H) : rows H (rectOp H z) = z.val.1 :=
  mask_rows (block_mask h _ _) (card_pos.mp (lt_trans (by decide) z.property.2.1))

theorem rect_cols (h : Signs H) (z : Large H) :
    rows H.transpose (rectOp H z).transpose = z.val.2 :=
  mask_rows (block_mask h _ _).transpose (card_pos.mp (lt_trans (by decide) z.property.1))

theorem rect_injective (h : Signs H) : Function.Injective (rectOp H) := by
  intro x y e
  apply Subtype.ext
  apply Prod.ext
  . rw [<- rect_rows h x,e,rect_rows h]
  . rw [<- rect_cols h x,e,rect_cols h]

def diagOp (H : Mat n) (p : Admissible H) := flip H (fun i => {p.val i})

theorem diag_dif (h : Signs H) (p : Admissible H) (i : Fin n) :
    dif H (diagOp H p) i = {p.val i} := flip_dif h _ i

theorem diag_ok (h : H.IsHadamard) (p : Admissible H) :
    (diagOp H p).IsHadamard /\ dist H (diagOp H p) = n :=
  diagonal_ok h (flip_signs (signs h) _)
    (Exists.intro p.val (And.intro (diag_dif (signs h) p) p.property))

theorem diag_rows (h : Signs H) (p : Admissible H) :
    rows H (diagOp H p) = univ := by
  apply eq_univ_of_forall
  intro i
  simp [diag_dif h]

theorem diag_cols (h : Signs H) (p : Admissible H) :
    rows H.transpose (diagOp H p).transpose = univ := by
  apply eq_univ_of_forall
  intro j
  have e := p.val.surjective j
  exact col_mem (i := e.choose) (by rw [diag_dif h,e.choose_spec]; simp)

theorem diag_injective (h : Signs H) : Function.Injective (diagOp H) := by
  intro p r e
  apply Subtype.ext
  apply Equiv.ext
  intro i
  apply singleton_inj.mp
  rw [<- diag_dif h p i,e,diag_dif h]

abbrev RectOrDiag (H : Mat n) := Sum (Large H) (Admissible H)
def rectOrDiagOp (H : Mat n) := Sum.elim (rectOp H) (diagOp H)

theorem rect_or_diag_injective (h : Signs H) : Function.Injective (rectOrDiagOp H) := by
  refine (rect_injective h).sumElim (diag_injective h) ?_
  intro z p e
  have t := rect_rows h z
  rw [e,diag_rows h] at t
  have a := z.property.2.2.1
  rw [<- t,card_univ,Fintype.card_fin] at a
  have r := z.property.1
  rw [<- t,card_univ,Fintype.card_fin] at r
  nlinarith [z.property.2.1]

theorem rect_or_diag_size (h : Signs H) (big : 4 < n) (z : RectOrDiag H) :
    2 < (rows H (rectOrDiagOp H z)).card /\
    2 < (rows H.transpose (rectOrDiagOp H z).transpose).card := by
  cases z
  . next z =>
      simp only [rectOrDiagOp,Sum.elim_inl,rect_rows h,rect_cols h]
      exact And.intro z.property.1 z.property.2.1
  . simp only [rectOrDiagOp,Sum.elim_inr,diag_rows h,diag_cols h,card_univ,Fintype.card_fin]
    omega

def colOp (H : Mat n) (x : RowData n) := (rowOp H.transpose x).transpose

abbrev Data (H : Mat n) := Sum (RowData n) (Sum (RowData n) (RectOrDiag H))
def applyOp (H : Mat n) := Sum.elim (rowOp H) (Sum.elim (colOp H) (rectOrDiagOp H))

theorem col_small (h : H.IsHadamard) (x : RowData n) :
    (rows H.transpose (colOp H x).transpose).card <= 2 := by
  simpa only [colOp,transpose_transpose] using row_small h.transpose x

theorem op_injective (h : H.IsHadamard) (big : 4 < n) :
    Function.Injective (applyOp H) := by
  have ci : Function.Injective (colOp H) :=
    transpose_injective.comp (row_injective h.transpose)
  refine (row_injective h).sumElim (ci.sumElim (rect_or_diag_injective (signs h)) ?_) ?_
  . intro x z e
    have le := col_small h x
    rw [e] at le
    exact not_lt_of_ge le (rect_or_diag_size (signs h) big z).2
  . intro x y
    cases y
    . next y =>
        intro e
        have gt := row_wide h big x
        rw [e] at gt
        exact not_lt_of_ge (col_small h y) gt
    . next z =>
        intro e
        have le := row_small h x
        rw [e] at le
        exact not_lt_of_ge le (rect_or_diag_size (signs h) big z).1

theorem op_ok (h : H.IsHadamard) (x : Data H) :
    (applyOp H x).IsHadamard /\ dist H (applyOp H x) = n := by
  rcases x with x|x|z|p
  . exact row_ok h x
  . have ok := row_ok h.transpose x
    exact And.intro ok.1.transpose (by
      change dist H (rowOp H.transpose x).transpose = n
      rw [<- dist_transpose,transpose_transpose,ok.2])
  . exact rect_ok h z
  . exact diag_ok h p

theorem exchange_small (h : H.IsHadamard) (e : Exchange H Y) :
    (rows H Y).card <= 2 := by
  have a := e.choose_spec.choose_spec
  rw [exchange_rows h a.1 a.2.1 a.2.2.1 a.2.2.2]
  simp [a.1]

/-- Handle short sides first, so that the rectangle case of minimum_iff
only has to supply rectangles with both lengths greater than two. -/
theorem op_onto (h : H.IsHadamard) (big : 4 < n) (hn : n % 8 = 4)
    (g : Y.IsHadamard) (d : dist H Y = n) : Exists fun x => applyOp H x = Y := by
  by_cases r : (rows H Y).card <= 2
  . have e := row_onto h g big d r
    exact Exists.intro (.inl e.choose) e.choose_spec
  by_cases c : (rows H.transpose Y.transpose).card <= 2
  . have e := row_onto h.transpose g.transpose big (by rw [dist_transpose,d]) c
    refine Exists.intro (.inr (.inl e.choose)) ?_
    change (rowOp H.transpose e.choose).transpose = Y
    rw [e.choose_spec,transpose_transpose]
  rcases (minimum_iff h (signs g) hn).mp (And.intro g d) with rect|e|e|diag
  . let R := rect.choose
    let C := rect.choose_spec.choose
    have a : R.card * C.card = n := rect.choose_spec.choose_spec.1
    have m : Twenty.Masked H Y R C := rect.choose_spec.choose_spec.2.2
    have pos := Nat.pos_of_ne_zero (show Ne (R.card * C.card) 0 by omega)
    have nr : R.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right pos)
    have nc : C.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left pos)
    rw [mask_rows m nc] at r
    rw [mask_rows m.transpose nr] at c
    let z : Large H := Subtype.mk (R,C) (And.intro (lt_of_not_ge r)
      (And.intro (lt_of_not_ge c) (And.intro a rect.choose_spec.choose_spec.2.1)))
    refine Exists.intro (.inr (.inr (.inl z))) (flip_of_dif (signs h) (signs g) ?_)
    intro i
    change dif H Y i = block R C i
    ext j
    by_cases hi : Membership.mem R i <;> simp [block,m i j,hi]
  . exact (r (exchange_small h e)).elim
  . exact (c (exchange_small h.transpose e)).elim
  . let p : Admissible H := Subtype.mk diag.choose diag.choose_spec.2
    exact Exists.intro (.inr (.inr (.inr p)))
      (flip_of_dif (signs h) (signs g) diag.choose_spec.1)

/-- The operations enumerate actual matrices at distance n. -/
theorem bijective (h : H.IsHadamard) (big : 4 < n) (hn : n % 8 = 4) :
    Function.Bijective (fun x : Data H => (Subtype.mk (applyOp H x) (op_ok h x) : Neighbour H)) := by
  constructor
  . intro x y e
    exact op_injective h big (congrArg Subtype.val e)
  . intro Y
    have e := op_onto h big hn Y.property.1 Y.property.2
    exact Exists.intro e.choose (Subtype.ext e.choose_spec)

/-- The labelled count in Section 3, equation (neighbours). -/
theorem count (h : H.IsHadamard) (big : 4 < n) (hn : n % 8 = 4) :
    Nat.card (Neighbour H) = 2 * n + 8 * n.choose 2 + q H + s H := by
  rw [<- Nat.card_congr (Equiv.ofBijective _ (bijective h big hn))]
  unfold Data RectOrDiag q s
  rw [Nat.card_sum,row_card,Nat.card_sum,row_card,Nat.card_sum]
  ring

end
end Switch.Neighbours
