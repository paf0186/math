module

public import Switch.Repair

/-! Recovery of the sides of a rectangular trade from the binary sign matrix. -/

@[expose] public section
open Matrix Finset
namespace Switch.Twenty
open Binary Repair
variable {n : Nat} {H : Mat n} {R C : Finset (Fin n)} {i j : Fin n}

theorem Cut.turn_hadamard (b : Cut H R C) (h : H.IsHadamard) :
    (turn H R C).IsHadamard := by
  apply had_of_dot (turn_sign (signs h) R C)
  intro i j ij
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
  . rw [same H C (iff_of_true hi hj), dot_univ h, ite_eq_right ij]
  . rw [across H C hi hj, b i hi j hj, dot_univ h, ite_eq_right ij, mul_zero, sub_zero]
  . rw [dot_swap, across H C hj hi, b j hj i hi, dot_univ h, ite_eq_right (Ne.symm ij),
        mul_zero, sub_zero]
  . rw [same H C (iff_of_false hi hj), dot_univ h, ite_eq_right ij]

theorem cut_iff_turn (h : H.IsHadamard) : Cut H R C <-> (turn H R C).IsHadamard := by
  refine Iff.intro (fun b => b.turn_hadamard h) ?_
  intro g i hi j hj
  have e := dot_univ g i j
  rw [across H C hi hj, dot_univ h] at e
  omega

theorem Cut.transpose (b : Cut H R C) (h : H.IsHadamard) :
    Cut H.transpose C R := by
  rw [cut_iff_turn h.transpose, <- transpose_turn]
  exact (b.turn_hadamard h).transpose

/-- The binary indicator of a side of a rectangle. -/
def indic (S : Finset (Fin n)) : Vec n := fun p => if Membership.mem S p then 1 else 0

/-- Rows across the cut disagree on half the columns of the rectangle. -/
theorem Cut.cross_parity (b : Cut H R C) (h : H.IsHadamard)
    (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) :
    mulVec (enc H) (indic C) i + mulVec (enc H) (indic C) j =
      ((C.card / 2 : Nat) : F) := by
  have e := b i hi j hj
  rw [dot_count h] at e
  change dotProduct (enc H i) (indic C) + dotProduct (enc H j) (indic C) = _
  rw [add_comm, <- add_dotProduct]
  change dotProduct (D (enc H) j i) (indic C) = _
  simp only [dotProduct, indic, mul_ite, mul_one, mul_zero, <- sum_filter,
    filter_mem_eq_inter, univ_inter, D_entry h, sum_const, nsmul_eq_mul]
  congr 1
  omega

/-- The additive constant is the value on any row outside the cut. -/
theorem Cut.recover_rows (b : Cut H R C) (h : H.IsHadamard)
    (hr : R.Nonempty) (out : (compl R).Nonempty) :
    Exists fun a : F => forall i, mulVec (enc H) (indic C) i =
      ((C.card / 2 : Nat) : F) * indic R i + a := by
  refine Exists.elim hr fun i hi => ?_
  refine Exists.elim out fun j hj => ?_
  have hj' := mem_compl.mp hj
  refine Exists.intro (mulVec (enc H) (indic C) j) ?_
  intro k
  by_cases hk : Membership.mem R k
  . rw [show indic R k = 1 by simp [indic, hk], mul_one, <- b.cross_parity h hk hj',
        add_assoc, twice, add_zero]
  . rw [show indic R k = 0 by simp [indic, hk], mul_zero, zero_add]
    exact add_left_cancel ((b.cross_parity h hi hk).trans (b.cross_parity h hi hj').symm)

/-- Both binary recovery equations modulo the line of constant vectors.
Only the later step of recovering a nonzero coefficient needs the order condition. -/
theorem Cut.recovery (b : Cut H R C) (h : H.IsHadamard)
    (hr : R.Nonempty) (orow : (compl R).Nonempty)
    (hc : C.Nonempty) (ocol : (compl C).Nonempty) :
    And (Exists fun a : F => forall i, mulVec (enc H) (indic C) i =
          ((C.card / 2 : Nat) : F) * indic R i + a)
        (Exists fun d : F => forall j, mulVec (Matrix.transpose (enc H)) (indic R) j =
          ((R.card / 2 : Nat) : F) * indic C j + d) :=
  And.intro (b.recover_rows h hr orow) ((b.transpose h).recover_rows h.transpose hc ocol)

theorem Cut.side_lengths (b : Cut H R C) (h : H.IsHadamard) (hn : n % 8 = 4)
    (hr : R.Nonempty) (orow : (compl R).Nonempty)
    (hc : C.Nonempty) (ocol : (compl C).Nonempty) :
    And (R.card % 4 = 2) (C.card % 4 = 2) :=
  And.intro (cut_width h.transpose hn (b.transpose h) hc ocol hr orow)
    (cut_width h hn b hr orow hc ocol)

/-- For fixed columns, the only other proper nonempty row side is the complement. -/
theorem Cut.unique_rows (b : Cut H R C) (h : H.IsHadamard) (hn : n % 8 = 4)
    (hr : R.Nonempty) (orow : (compl R).Nonempty)
    (hc : C.Nonempty) (ocol : (compl C).Nonempty)
    {S : Finset (Fin n)} (hs : S.Nonempty) (os : (compl S).Nonempty) :
    Cut H S C <-> Or (S = R) (S = compl R) := by
  constructor
  . intro b'
    have len := cut_width h hn b hr orow hc ocol
    have one : ((C.card / 2 : Nat) : F) = 1 := by
      rw [<- ZMod.natCast_mod _ 2, show C.card / 2 % 2 = 1 by omega, Nat.cast_one]
    refine Exists.elim (b.recover_rows h hr orow) fun a ha => ?_
    refine Exists.elim (b'.recover_rows h hs os) fun d hd => ?_
    have eq (i) : indic S i = indic R i + (a + d) := by
      have e := (ha i).symm.trans (hd i)
      rw [one, one_mul, one_mul] at e
      rw [<- add_assoc, e, add_assoc, twice, add_zero]
    rcases (show forall x : F, Or (x = 0) (x = 1) by decide) (a + d) with e|e
    . left
      ext i
      have v := eq i
      by_cases hi : Membership.mem R i <;> simp [indic, e, hi] at v <;> simp [hi, v]
    . right
      ext i
      have v := eq i
      by_cases hi : Membership.mem R i <;> simp [indic, e, hi] at v <;> simp [hi, v]
  . rintro (rfl|rfl)
    . exact b
    . exact b.rows

/-- For fixed rows the same conclusion holds for the columns. -/
theorem Cut.unique_cols (b : Cut H R C) (h : H.IsHadamard) (hn : n % 8 = 4)
    (hr : R.Nonempty) (orow : (compl R).Nonempty)
    (hc : C.Nonempty) (ocol : (compl C).Nonempty)
    {T : Finset (Fin n)} (ht : T.Nonempty) (ot : (compl T).Nonempty) :
    Cut H R T <-> Or (T = C) (T = compl C) := by
  rw [<- (b.transpose h).unique_rows h.transpose hn hc ocol hr orow ht ot]
  exact Iff.intro (fun c => c.transpose h) (fun c => c.transpose h.transpose)

end Switch.Twenty
