import Eight.RowSupply
import Eight.RowParity

/- Young 2612.10047, Section 4.5. A row is indexed by its side,
marker and channel. The first matrix uses the channel for its copy. -/
noncomputable section
namespace Young.Eight.Rows.Start
open Finset OddPart
open scoped Classical

variable {X C I : Type} [DecidableEq X] [Fintype X] [Fintype C] [Fintype I]
  {k d : Nat}

abbrev Family (X C : Type) := Bool -> X -> C -> Finset X

def freq (S : C -> Finset X) : Vec X := univ.sum fun c => basis (S c)

def counts (S : Family X C) : Arrays X := fun s b => freq (S s b)

omit [DecidableEq X] in
theorem mass_sum (g : I -> Vec X) :
    mass (univ.sum g) <= univ.sum fun i => mass (g i) := by
  suffices forall t : Finset I, mass (t.sum g) <= t.sum fun i => mass (g i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

omit [DecidableEq X] in
theorem mass_sub (f g : Vec X) : mass (f-g) <= mass f + mass g := by
  rw [sub_eq_add_neg]
  simpa [mass] using mass_add f (-g)

omit [DecidableEq X] [Fintype X] in
theorem pure_sum (g : I -> Vec X) (h : forall i, Pure k (g i)) : Pure k (univ.sum g) := by
  intro s ne
  rw [Finset.sum_apply s univ g] at ne
  cases exists_ne_zero_of_sum_ne_zero ne with | intro i hi =>
  exact h i s hi.2

omit [Fintype X] in
theorem freq_pure {S : C -> Finset X} (h : forall c, (S c).card = k) : Pure k (freq S) := by
  refine pure_sum _ ?_
  intro c s ne
  by_cases e : S c = s
  . rw [<- e, h]
  simp [basis, e] at ne

theorem freq_total (S : C -> Finset X) : univ.sum (freq S) = Fintype.card C := by
  unfold freq
  simp only [Finset.sum_apply]
  rw [sum_comm]
  simp [basis]

theorem freq_deg (S : C -> Finset X) (x : X) :
    deg (freq S) x = univ.sum fun c => if Membership.mem (S c) x then (1 : Int) else 0 := by
  simp only [deg, freq, Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp [basis, <- sum_filter]

theorem freq_codeg (S : C -> Finset X) (x y : X) :
    codeg (freq S) x y = univ.sum fun c =>
      if Membership.mem (S c) x /\ Membership.mem (S c) y then (1 : Int) else 0 := by
  simp only [codeg, freq, Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  simp [basis, <- sum_filter]

theorem deg_all (f : Table X) (x : X) :
    deg (univ.sum f) x = univ.sum fun b => deg (f b) x := by
  simp only [deg, Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]

theorem codeg_all (f : Table X) (x y : X) :
    codeg (univ.sum f) x y = univ.sum fun b => codeg (f b) x y := by
  simp only [codeg, Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]

theorem deg_diff (f g : Vec X) (x : X) : deg (f-g) x = deg f x - deg g x := by
  simp only [deg, Pi.sub_apply, <- sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

theorem codeg_diff (f g : Vec X) (x y : X) :
    codeg (f-g) x y = codeg f x y - codeg g x y := by
  simp only [codeg, Pi.sub_apply, <- sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

structure Regular (k : Nat) (S : Family X C) : Prop where
  card : forall s b c, (S s b c).card = k
  transpose : forall a b, deg (counts S false b) a = deg (counts S true a) b
  even : forall s, EvenPairs (univ.sum (counts S s))

theorem Regular.points {S : Family X C} (h : Regular k S) (s : Bool) (a : X) :
    deg (univ.sum (counts S s)) a = Fintype.card C * (k : Int) := by
  rw [deg_all]
  have tr (b : X) : deg (counts S s b) a = deg (counts S (!s) a) b := by
    cases s
    . exact h.transpose a b
    . exact (h.transpose b a).symm
  simp_rw [tr]
  unfold counts
  simp_rw [freq_deg]
  rw [sum_comm]
  simp [sum_ite_mem, h.card]

theorem good {A B : Family X C} (ha : Regular k A) (hb : Regular k B)
    (cd : Fintype.card C = 2*d) :
    Good k (8*d*Fintype.card X) (counts A - counts B) := by
  constructor
  . intro s
    have bound (S : Family X C) (b : X) : mass (counts S s b) <= 2*d := by
      apply le_trans (mass_sum _)
      simp [cd]
    calc
      _ <= univ.sum fun _ : X => 2*d + 2*d := by
        apply sum_le_sum
        intro b _
        exact (mass_sub _ _).trans (Nat.add_le_add (bound A b) (bound B b))
      _ = (2*d+2*d)*Fintype.card X := by simp [mul_comm]
      _ <= _ := Nat.mul_le_mul_right _ (by omega)
  . intro s b T h
    have h1 : Pure k (counts A s b) := freq_pure (ha.card s b)
    have h2 : Pure k (counts B s b) := freq_pure (hb.card s b)
    by_cases e : counts A s b T = 0
    . exact h2 T (fun t => h (by simp [e,t]))
    exact h1 T e
  . intro s b
    simp only [Pi.sub_apply, sum_sub_distrib, counts, freq_total, sub_self]
  . intro s a
    change deg (univ.sum fun b => counts A s b - counts B s b) a = 0
    rw [sum_sub_distrib, deg_diff, ha.points, hb.points, sub_self]
  . intro s x y ne
    change Even (codeg (univ.sum fun b => counts A s b - counts B s b) x y)
    rw [sum_sub_distrib, codeg_diff]
    exact (ha.even s x y ne).sub (hb.even s x y ne)
  . intro a b
    simp only [Pi.sub_apply, deg_diff, ha.transpose, hb.transpose]

theorem common {S : X -> Finset X} (sz : forall a, (S a).card = k)
    (symm : forall a b, Membership.mem (S a) b <-> Membership.mem (S b) a)
    (even : Even (Fintype.card C)) : Regular k (fun _ a (_ : C) => S a) := by
  refine Regular.mk (fun _ b _ => sz b) ?_ ?_
  . intro a b
    simp only [counts, freq_deg, symm b a]
  . intro s x y _
    rw [codeg_all]
    simp only [counts, freq_codeg, sum_const, card_univ, nsmul_eq_mul, <- mul_sum]
    exact (show Even (Fintype.card C : Int) by exact_mod_cast even).mul_right _

theorem sparseRegular [DecidableEq C] {S : Family X C} (pos : 0 < k)
    (sz : forall s b c, (S s b c).card = k)
    (pat : forall s, Pattern k (fun p : Prod X C => fun a => Membership.mem (S s p.1 p.2) a))
    (tr : forall a b,
      (univ.sum fun c => if Membership.mem (S false b c) a then (1 : Int) else 0) =
      (univ.sum fun c => if Membership.mem (S true a c) b then (1 : Int) else 0)) :
    Regular k S := by
  refine Regular.mk sz (by simpa only [counts, freq_deg] using tr) ?_
  intro s x y ne
  rw [codeg_all]
  simp only [counts, freq_codeg]
  have ev := even_hits pos (pat s) ne
  rw [Fintype.sum_prod_type] at ev
  convert ev using 3
  split_ifs <;> rfl

end Young.Eight.Rows.Start
