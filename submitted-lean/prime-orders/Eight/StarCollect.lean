import Eight.StarOrdinary
import Eight.InitParts

/- Young 2612.10047, Section 6.2. -/
noncomputable section
namespace Young.Eight.Rows.Star
open OddPart Finset
open scoped Classical

variable {I : Type} [Fintype I] {q L R v k n : Nat} (G : StarGraph L k I) (f : Names q L I)

theorem sum_side (a : Fin q) :
    G.counts (f a) = univ.sum fun s => univ.sum fun i => univ.sum fun z =>
        side s (mark (f a (!s) i z) (basis ((G.N i).image fun j => f a s j z))) := by
  funext t
  simp only [StarGraph.counts, Finset.sum_apply, side]
  rw [sum_eq_single t]
  . simp
  . intro s _ ne
    simp [ne]
  . simp

theorem sum_ord :
    (groups (fun a => G.counts (f a)) : Counts (Label q L v)) =
      univ.sum fun p : Start.Ordinary q L I =>
        atom (patternAt G f p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rw [groups_eq, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [sum_side, groupAt_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [groupAt_sum, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro z _
  simp only [groupAt_sum, groupAt_basis, patternAt]

theorem collect (total : q*L+v = n) (rev : Bool) (p : Row q L R I -> Label q L v -> Prop)
    (card : forall i, (univ.filter (p i)).card = n)
    (ord : forall a s z i, p (s,.inl (a,z),i) =
      if rev then (fun x => Not (patternAt G f a (!s) z i x)) else patternAt G f a s z i)
    (exc : forall s z i t a x, p (s,.inr z,i) (.inl (t,a,x)) <-> t = s) :
    Exists fun h : Vec (Fin (2*v)) => Pure v h /\ mass h <= 2*R*Fintype.card I /\
      defect p = (if rev then -groups (fun a => G.counts (f a))
        else groups (fun a => G.counts (f a))) + extra h := by
  have ex (j : Start.Special R I) := Start.exceptional total
    (p (Start.partition (.inr j))) (card _) (Exists.intro j.1 (exc j.1 j.2.1 j.2.2))
  let h (j) := (ex j).choose
  refine Exists.intro (univ.sum h) (And.intro
    (Start.pure_sum h (fun j => (ex j).choose_spec.1)) (And.intro ?_ ?_))
  . have one (j) : mass (h j) = 1 := (ex j).choose_spec.2.1
    apply (Start.mass_sum h).trans
    simp [one, Start.Special, mul_assoc]
  rw [defect_atoms, <- Start.partition.sum_comp (fun i => atom (p i)),
    Fintype.sum_sum_type, extra_sum, sum_ord]
  congr 1
  . have reg (x : Start.Ordinary q L I) :
        p (Start.partition (.inl x)) =
          if rev then (fun y => Not (patternAt G f x.1 (!x.2.1) x.2.2.1 x.2.2.2 y))
          else patternAt G f x.1 x.2.1 x.2.2.1 x.2.2.2 := ord _ _ _ _
    cases rev
    . simp only [reg, Bool.false_eq_true, ite_false]
    . simp only [reg, ite_true, atom_neg, sum_neg_distrib]
      congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro a _
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
      exact add_comm _ _
  . exact sum_congr rfl (fun j _ => (ex j).choose_spec.2.2)

end Young.Eight.Rows.Star
