import Young.PatternFinish
import Young.PatternOps
import Mathlib.Logic.Equiv.Basic

/- Young 2612.10047, Section 2. -/
namespace Young.Eight
open scoped Classical

variable {I L : Type} [Fintype I]

/-- Compare the multiplicity of each pattern with its complement. -/
def Balanced (f : I -> L -> Prop) : Prop :=
  forall s : L -> Prop, Nat.card { i // f i = s } =
    Nat.card { i // (fun l => Not (f i l)) = s }

variable [DecidableEq I] [Fintype L] [DecidableEq L]

theorem Balanced.width {n b : Nat} {f : I -> L -> Prop}
    (bal : Balanced f) (pat : Pattern n f) (hn : 0 < n)
    (rows : Fintype.card I = 2*n*b) (labels : Fintype.card L = 2*n) :
    R (2*n) b := by
  classical
  let g := fun i l => Not (f i l)
  let fibers (s : L -> Prop) : Equiv {i // f i = s} {i // g i = s} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using bal s)
  let e := Equiv.ofFiberEquiv (f := f) (g := g) fibers
  have he (i : I) (l : L) : Not (f (e i) l) <-> f i l :=
    Iff.of_eq (congrFun (Equiv.ofFiberEquiv_map (f := f) (g := g) fibers i) l)
  have hl : Nonempty L := Fintype.card_pos_iff.mp (by omega)
  let z := Classical.choice hl
  let p := fun i => f i z
  let A := {i // p i}
  let restrict : Equiv A {i // Not (p i)} :=
    e.subtypeEquiv (fun i => (he i z).symm)
  let index : Equiv (Prod A Bool) I :=
    (Equiv.prodComm A Bool).trans ((Equiv.boolProdEquivSum A).trans
      ((Equiv.sumCongr (Equiv.refl A) restrict).trans (Equiv.sumCompl p)))
  have count := Fintype.card_congr index
  rw [Fintype.card_prod, Fintype.card_bool, rows, mul_assoc] at count
  refine Pattern.finish (I := A) (seen := fun j => f (index j)) hn (by omega) labels
    (pat.reindex index (fun _ _ => Iff.rfl)) ?_
  intro i l
  change f (e i.val) l <-> Not (f i.val l)
  exact (not_iff_comm.mp (he i.val l)).symm

end Young.Eight
