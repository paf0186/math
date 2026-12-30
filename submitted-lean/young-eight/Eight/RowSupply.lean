import Eight.RowTools

/- Young 2612.10047, Sections 6.5 and 7.1. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

variable {X : Type} {q L v n r t b c : Nat} {f g : Fin q -> Arrays (Fin L)}

theorem Pure.add {a b : Vec X} (A : Pure v a) (B : Pure v b) : Pure v (a+b) := by
  intro S ne
  by_cases h : a S = 0
  . apply B S
    simpa [h] using ne
  exact A S h

theorem Pure.zero : Pure v (0 : Vec X) := by simp [Pure]

variable [DecidableEq X] [Fintype X]

omit [DecidableEq X] in
theorem mass_add (a b : Vec X) : mass (a+b) <= mass a + mass b := by
  unfold mass
  rw [<- sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

omit [DecidableEq X] in
@[simp] theorem mass_zero : mass (0 : Vec X) = 0 := by simp [mass]

@[simp] theorem mass_basis (S : Finset X) : mass (basis S) = 1 := by
  simp [mass, basis, apply_ite Int.natAbs]

theorem groups_add (f g : Fin q -> Arrays (Fin L)) :
    (groups (f+g) : Counts (Label q L v)) = groups f + groups g := by
  simp only [groups_eq, Pi.add_apply, groupAt_add, sum_add_distrib]

@[simp] theorem groups_zero : (groups (0 : Fin q -> Arrays (Fin L)) :
    Counts (Label q L v)) = 0 := by simp [groups, scale_eq]

@[simp] theorem extra_zero : (extra 0 : Counts (Label q L v)) = 0 := by
  simp [extra, scale_eq]

theorem Fair.add {F G : Counts X} (A : Fair n r F) (B : Fair n t G) :
    Fair n (r+t) (F+G) := by
  cases A with | intro a h =>
  cases h with | intro ha h =>
  cases h with | intro ea ca =>
  cases B with | intro b h =>
  cases h with | intro hb h =>
  cases h with | intro eb cb =>
  subst F G
  refine fair (ha.directSum hb) (by simp) (defect_add a b) ?_
  intro x
  have card : (univ.filter fun i => Sum.elim a b i x).card =
      (univ.filter fun i => a i x).card + (univ.filter fun i => b i x).card := by
    have cnt {I : Type} [Fintype I] (g : I -> X -> Prop) :
        (univ.filter fun i => g i x).card = univ.sum fun i => if g i x then (1 : Nat) else 0 := by
      rw [<- sum_filter]
      simp
    rw [cnt, cnt, cnt]
    exact Fintype.sum_sum_type (fun i => if Sum.elim a b i x then (1 : Nat) else 0)
  rw [card, mul_add, ca, cb]

theorem Fair.zero : Fair n 0 (0 : Counts X) := by
  refine Exists.intro (fun _ _ => False) (And.intro ?_ (And.intro ?_ ?_))
  . exact Exists.intro 0 (Exists.intro (fun i => Fin.elim0 i)
      (And.intro (Subsingleton.elim _ _) (And.intro (fun i => Fin.elim0 i)
        (fun i => Fin.elim0 i))))
  . funext p
    simp [defect]
  . simp

theorem Supply.add (A : Supply n r b f v) (B : Supply n t c g v) :
    Supply n (r+t) (b+c) (f+g) v := by
  cases A with | intro a h =>
  cases h with | intro ha h =>
  cases h with | intro ba fa =>
  cases B with | intro d h =>
  cases h with | intro hd h =>
  cases h with | intro bd fd =>
  refine Exists.intro (a+d) (And.intro (ha.add hd) (And.intro
    ((mass_add a d).trans (Nat.add_le_add ba bd)) ?_))
  rw [groups_add, extra_add, add_add_add_comm]
  exact fa.add fd

theorem Supply.zero : Supply n 0 0 (0 : Fin q -> Arrays (Fin L)) v := by
  refine Exists.intro 0 (And.intro Pure.zero (And.intro (by simp) ?_))
  simpa using (Fair.zero (X := Label q L v) (n := n))

end Young.Eight.Rows
