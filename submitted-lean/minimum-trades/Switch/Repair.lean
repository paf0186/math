module

public import Switch.Relabel

/-! Repair of an arbitrary sign matrix by reversing rectangles. -/

@[expose] public section
open Matrix Finset
namespace Switch.Repair
open Twenty

variable {n : Nat} {X : Mat n} {i j : Fin n} {R C : Finset (Fin n)}

def turn (X : Mat n) (R C : Finset (Fin n)) : Mat n :=
  Matrix.of fun i p => (if Membership.mem R i then multiplier C p else 1) * X i p

theorem turn_sign (h : Signs X) (R C) : Signs (turn X R C) := by
  intro i p
  simp only [turn, of_apply]
  split
  . exact (unit_mult C p).mul (h i p)
  . simpa using h i p

theorem same (X : Mat n) (C) (e : Membership.mem R i <-> Membership.mem R j) :
    dot (turn X R C) i j univ = dot X i j univ := by
  apply sum_congr rfl
  intro p _
  by_cases hi : Membership.mem R i
  . by_cases hp : Membership.mem C p <;> simp [turn, multiplier, hi, e.mp hi, hp]
  . simp [turn, hi, mt e.mpr hi]

theorem across (X : Mat n) (C) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) :
    dot (turn X R C) i j univ = dot X i j univ - 2 * dot X i j C := by
  have eq : dot X i j univ - dot (turn X R C) i j univ = 2 * dot X i j C := by
    unfold dot
    rw [<- sum_sub_distrib, <- univ_inter C, <- filter_mem_eq_inter, sum_filter, mul_sum]
    apply sum_congr rfl
    intro p _
    by_cases hp : Membership.mem C p <;> simp [turn, multiplier, hi, hj, hp]
    ring
  omega

theorem col_dot (X : Mat n) (R C : Finset (Fin n)) (p q : Fin n) :
    dot (turn X R C).transpose p q univ =
      multiplier C p * multiplier C q * dot X.transpose p q R + dot X.transpose p q (compl R) := by
  unfold dot
  rw [<- sum_add_sum_compl R (fun i => (turn X R C).transpose p i * (turn X R C).transpose q i), mul_sum]
  congr 1
  . apply sum_congr rfl
    intro i hi
    simp [turn, hi]
    ring
  . apply sum_congr rfl
    intro i hi
    simp [turn, mem_compl.mp hi]

theorem test (h : Signs X) (R C : Finset (Fin n)) :
    (turn X R C).IsHadamard <-> forall p q, Ne p q ->
      multiplier C p * multiplier C q * dot X.transpose p q R + dot X.transpose p q (compl R) = 0 := by
  constructor
  . intro g p q pq
    rw [<- col_dot, dot_univ g.transpose, ite_eq_right pq]
  . intro e
    have s : Signs (turn X R C).transpose := fun p i => turn_sign h R C i p
    have g := had_of_dot s (fun p q pq => (col_dot X R C p q).trans (e p q pq))
    exact g.transpose

theorem no_two (X : Mat n) (u : Fin 5 -> Fin n)
    (clique : forall i j, Ne i j -> Ne (u i) (u j) /\ Ne (dot X (u i) (u j) univ) 0)
    (R C S T : Finset (Fin n)) : Not (turn (turn X R C) S T).IsHadamard := by
  intro h
  let f := fun i => (decide (Membership.mem R (u i)), decide (Membership.mem S (u i)))
  have hf : Function.Injective f := by
    intro i j e
    by_contra ij
    have r : Membership.mem R (u i) <-> Membership.mem R (u j) := by simpa [f] using congrArg Prod.fst e
    have s : Membership.mem S (u i) <-> Membership.mem S (u j) := by simpa [f] using congrArg Prod.snd e
    have z := dot_univ h (u i) (u j)
    rw [same _ T s, same _ C r, ite_eq_right (clique i j ij).1] at z
    exact (clique i j ij).2 z
  have := Fintype.card_le_of_injective f hf
  simp at this

theorem forced (g : (turn X R C).IsHadamard) (ij : Ne i j)
    (e : Membership.mem R i <-> Membership.mem R j) : dot X i j univ = 0 := by
  rw [<- same X C e, dot_univ g, ite_eq_right ij]

theorem no_trade (h : Signs X) (bad : Not X.IsHadamard) (b : Cut X R C) :
    Not (turn X R C).IsHadamard := by
  intro g
  apply bad
  apply had_of_dot h
  have cross (i j) (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) : dot X i j univ = 0 := by
    have ij : Ne i j := fun e => hj (e.subst hi)
    have z := dot_univ g i j
    rwa [across X C hi hj, b i hi j hj, mul_zero, sub_zero, ite_eq_right ij] at z
  intro i j ij
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
  . exact forced g ij (by simp [hi,hj])
  . exact cross i j hi hj
  . rw [dot_swap]
    exact cross j i hj hi
  . exact forced g ij (by simp [hi,hj])

theorem odd_width (g : (turn X R C).IsHadamard) (w : Not (Dvd.dvd 2 C.card))
    (hi : Membership.mem R i) (hj : Not (Membership.mem R j)) : Ne (dot X i j univ) 0 := by
  intro z
  have ij : Ne i j := fun e => hj (e.subst hi)
  have e := dot_univ g i j
  rw [across X C hi hj, ite_eq_right ij] at e
  have t : dot (turn X R C) i j C = -dot X i j C := by
    unfold dot
    rw [<- sum_neg_distrib]
    apply sum_congr rfl
    intro p hp
    simp [turn, multiplier, hi, hj, hp]
  exact w (dot_even g (show dot (turn X R C) i j C = 0 by omega))

theorem find_columns (h : Signs X) (R : Finset (Fin n)) :
    (exists C, (turn X R C).IsHadamard) <->
      exists x : Fin n -> Int, (forall p, Sign (x p)) /\
        forall p q, Ne p q -> x p * x q * dot X.transpose p q R + dot X.transpose p q (compl R) = 0 := by
  constructor
  . intro ex
    refine ex.elim fun C g => ?_
    exact Exists.intro (multiplier C) (And.intro (unit_mult C) ((test h R C).mp g))
  . intro ex
    refine ex.elim fun x v => ?_
    have hx := v.1
    have eq := v.2
    let C := univ.filter fun p => x p = -1
    have m (p) : multiplier C p = x p := by
      rcases hx p with he|he <;> simp [multiplier,C,he]
    refine Exists.intro C ((test h R C).mpr ?_)
    intro p q pq
    rw [m p,m q]
    exact eq p q pq

def neighbours (X : Mat n) (i : Fin n) :=
  univ.filter fun j => Ne i j /\ Ne (dot X i j univ) 0

theorem side_from_row (g : (turn X R C).IsHadamard) (w : Not (Dvd.dvd 2 C.card)) (i) :
    neighbours X i = if Membership.mem R i then (compl R) else R := by
  ext j
  simp only [neighbours, mem_filter, mem_univ, true_and]
  by_cases hi : Membership.mem R i <;> by_cases hj : Membership.mem R j
  . simp only [ite_eq_left hi, mem_compl, hj, not_true, iff_false]
    exact fun e => e.2 (forced g e.1 (by simp [hi,hj]))
  . simp [hi,hj,show Ne i j from fun e => hj (e.subst hi),odd_width g w hi hj]
  . rw [dot_swap]
    simp [hi,hj,show Ne i j from fun e => hi (e.symm.subst hj),odd_width g w hj hi]
  . simp only [ite_eq_right hi, hj, iff_false]
    exact fun e => e.2 (forced g e.1 (by simp [hi,hj]))

theorem transpose_turn (X : Mat n) (R C) : (turn X R C).transpose = turn X.transpose C R := by
  ext p i
  by_cases hi : Membership.mem R i <;> by_cases hp : Membership.mem C p <;> simp [turn,multiplier,hi,hp]

theorem compl_cols (h : Signs X) (g : (turn X R C).IsHadamard) :
    (turn X R (compl C)).IsHadamard := by
  have neg (p) : multiplier (compl C) p = -multiplier C p := by
    by_cases hp : Membership.mem C p <;> simp [multiplier,hp]
  apply (test h R (compl C)).mpr
  intro p q pq
  rw [neg p, neg q, neg_mul_neg]
  exact (test h R C).mp g p q pq

theorem compl_rows (h : Signs X) (g : (turn X R C).IsHadamard) :
    (turn X (compl R) C).IsHadamard := by
  have gt := g.transpose
  rw [transpose_turn] at gt
  have ans := compl_cols (X := X.transpose) (fun i j => h j i) gt
  rw [<- transpose_turn] at ans
  exact ans.transpose

theorem odd_repair (h : Signs X) (g : (turn X R C).IsHadamard)
    (r : Not (Dvd.dvd 2 R.card)) (c : Not (Dvd.dvd 2 C.card)) (i p) :
    (turn X (neighbours X i) (neighbours X.transpose p)).IsHadamard := by
  have gt := g.transpose
  rw [transpose_turn] at gt
  rw [side_from_row g c, side_from_row gt r]
  split <;> split
  . exact compl_rows h (compl_cols h g)
  . exact compl_rows h g
  . exact compl_cols h g
  . exact g

end Switch.Repair
