module

public import Switch.Neighbours

/-! The prime case of the neighbour count in Section 3 of
Minimum trades in Hadamard matrices. -/

@[expose] public section
open Finset Matrix
namespace Switch.Neighbours
variable {n p : Nat} {H Y : Mat n}

theorem mask_even (h : H.IsHadamard) (g : Y.IsHadamard) {R C : Finset (Fin n)}
    (m : Twenty.Masked H Y R C) (r : 2 < R.card) (c : 2 < C.card)
    (area : R.card * C.card = n) : Dvd.dvd 2 C.card := by
  have small : R.card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    nlinarith
  have i := card_pos.mp (show 0 < R.card by omega)
  have j := exists_mem_notMem_of_card_lt_card small
  exact dot_even h (m.cut h g i.choose i.choose_spec j.choose j.choose_spec.2)

/-- The two even lengths would give a proper factorization of p. -/
theorem no_large {A : Mat (4*p)} (h : A.IsHadamard) (hp : p.Prime) (z : Large A) : False := by
  have r := z.property.1
  have c := z.property.2.1
  have area := z.property.2.2.1
  have g := (rect_ok h z).1
  have m : Twenty.Masked A (rectOp A z) z.val.1 z.val.2 := block_mask (signs h) _ _
  have er := mask_even h.transpose g.transpose m.transpose c r ((mul_comm _ _).trans area)
  have ec := mask_even h g m r c area
  cases er
  next a ea =>
    cases ec
    next b eb =>
      rw [ea,eb] at area
      have ab : p = a * b := by nlinarith
      have ha : 2 <= a := by omega
      have hb : 2 <= b := by omega
      exact (Nat.prime_def_lt'.mp hp).2 a ha (by nlinarith) (Exists.intro b ab)

theorem prime_q {A : Mat (4*p)} (h : A.IsHadamard) (hp : p.Prime) : q A = 0 :=
  Nat.card_eq_zero.mpr (.inl (IsEmpty.mk (no_large h hp)))

/-- Write f for the admissible permutation. The row multiplier at i is
-H(i,f(i)) and the column multiplier at f(k) is H(k,f(k)). -/
theorem diag_equivalent (h : H.IsHadamard) (d : Admissible H) :
    Twenty.Equivalent H.transpose (diagOp H d) := by
  let f := d.val
  refine Exists.intro f (Exists.intro f.symm (Exists.intro (fun i => -H i (f i))
    (Exists.intro (fun j => H (f.symm j) j) (And.intro ?_ (And.intro ?_ ?_)))))
  . intro i
    rcases signs h i (f i) with e|e <;> simp [e,Sign]
  . exact fun _ => signs h _ _
  . intro i j
    have pre := f.surjective j
    cases pre
    next k eq =>
      subst j
      simp only [f.symm_apply_apply,transpose_apply]
      change (if Membership.mem ({f i} : Finset _) (f k) then -H i (f k) else H i (f k)) =
        -H i (f i) * H k (f k) * H k (f i)
      by_cases ik : i = k
      . subst k
        simp [neg_mul,(signs h i (f i)).sq]
      . simp only [mem_singleton,f.injective.eq_iff,ite_eq_right (Ne.symm ik)]
        have skew : H i (f k) * H k (f k) = -(H i (f i) * H k (f i)) := by
          simpa only [neg_neg] using (congrArg Neg.neg (d.property i k ik)).symm
        calc
          _ = H i (f k) * H k (f k) * H k (f k) := by
            rw [mul_assoc,(signs h k (f k)).sq,mul_one]
          _ = _ := by rw [skew]; ring

/-- A minimum neighbour outside the class of A comes from an admissible
diagonal and belongs to the transpose class. -/
theorem prime_neighbour {A B : Mat (4*p)} (hp : p.Prime) (odd : Odd p)
    (h : A.IsHadamard) (g : B.IsHadamard) (d : dist A B = 4*p) :
    Twenty.Equivalent A B \/
      (Twenty.Equivalent A.transpose B /\ Diagonal A B /\ 0 < s A) := by
  have big : 4 < 4*p := by have := hp.one_lt; omega
  have hn : (4*p) % 8 = 4 := by
    cases odd
    next k e => omega
  have x := op_onto h big hn g d
  cases x
  next op e =>
    subst B
    rcases op with x|x|z|f
    . exact .inl (row_equivalent h x)
    . exact .inl (row_equivalent h.transpose x).of_transpose
    . exact (no_large h hp z).elim
    . refine .inr (And.intro (diag_equivalent h f) (And.intro ?_ ?_))
      . exact Exists.intro f.val (And.intro (diag_dif (signs h) f) f.property)
      . exact Nat.card_pos_iff.mpr (And.intro (Nonempty.intro f) inferInstance)

end Switch.Neighbours
