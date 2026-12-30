import Eight.StarLabelling
import Eight.InitLabels

/- Young 2612.10047, Section 6.2, the ordinary groups. -/
noncomputable section
namespace Young.Eight.Rows.Star
open Finset OddPart
open scoped Classical

variable {I : Type} {q L R J v k : Nat} {f : Names q L I} {g : Ends R v I}
  {M : I -> Finset I} {G : StarGraph L k I}

def patternAt (G : StarGraph L k I) (f : Names q L I) (a : Fin q) (s : Bool)
    (z : Fin L) (i : I) : Label q L v -> Prop :=
  ordinary a s (f a (!s) i z) ((G.N i).image fun j => f a s j z)

def Covers (G : StarGraph L k I) (M : I -> Finset I) (f : Names q L I) : Prop :=
  forall a s i z x, Membership.mem ((M i).image fun j => f a s j z) x <->
    Not (Membership.mem ((G.N i).image fun j => f a s j z) x)

theorem wideRow {g : Ends L v I} (h : Valid f g M) (cov : Covers G M f)
    (ran : forall s i x, (Exists fun z => g s i z = x) <->
      if s then 2*v-L <= x.val else x.val < L)
    (a : Fin q) (s : Bool) (z : Fin L) (i : I) :
    sees (layer (wide M) Eq) (name f g) (s,.inl (a,z),i) = patternAt G f a s z i := by
  funext y
  apply propext
  cases y with
  | inl p =>
    cases p with | mk t p =>
    cases p with | mk b x =>
    rw [regular, patternAt, ordinary]
    by_cases e : s = t
    . subst t
      by_cases ab : a = b
      . subst b
        simpa [wide, group, mem_image] using cov a s i z x
      . simpa [wide, group, ab, Ne.symm ab] using (h.perm b s i).2 x
    . have t' : t = !s := by revert e; cases s <;> cases t <;> decide
      simp only [ite_eq_right e, ite_eq_right (Ne.symm e)]
      subst t
      simp [eq_comm]
      rintro rfl; rfl
  | inr x =>
    rw [special_hit, patternAt, ordinary, <- ran s i]
    have simpD (t : Bool) (w : Fin L) (j : I) :
        (if s = t then wide M (.inl (a,z),i) (.inr w,j) else
          ((.inl (a,z),i) : Prod (Place q L L) I) = (.inr w,j)) <-> s = t /\ i = j := by
      split <;> simp_all [wide,group]
    simp only [simpD]
    simp

theorem thinRow (h : Valid f g G.N)
    (ran : forall s i x, (Exists fun z => g s i z = x) <->
      Not (if !s then 2*v-L <= x.val else x.val < L))
    (a : Fin q) (s : Bool) (z : Fin L) (i : I) :
    sees (layer dense (sparse G.N)) (name f g) (s,.inl (a,z),i) =
      (fun y => Not (patternAt G f a (!s) z i y)) := by
  funext y
  apply propext
  cases y with
  | inl p =>
    cases p with | mk t p =>
    cases p with | mk b x =>
    rw [regular, patternAt, ordinary]
    by_cases e : s = t
    . subst t
      have sur := (h.perm b s i).2 x
      have inj := (h.perm b s i).1
      by_cases ab : a = b
      . subst b
        simp [dense]
        cases sur with | intro w hw =>
        rw [<- hw]
        simp [inj.eq_iff, eq_comm]
      . simpa [dense, ab, Ne.symm ab] using sur
    . have t' : t = !s := by revert e; cases s <;> cases t <;> decide
      subst t
      by_cases ab : a = b
      . subst b
        simp [sparse, mem_image]
      . simp [sparse, ab, Ne.symm ab]
  | inr x =>
    rw [special_hit, patternAt, ordinary, <- ran s i]
    have simpD (t : Bool) (w : Fin R) (j : I) :
        (if s = t then dense ((.inl (a,z),i) : Prod (Place q L R) I) (.inr w,j) else
          sparse G.N ((.inl (a,z),i) : Prod (Place q L R) I) (.inr w,j)) <->
          s = t /\ i = j := by
      split <;> simp_all [dense,sparse]
    simp only [simpD]
    simp

end Young.Eight.Rows.Star
