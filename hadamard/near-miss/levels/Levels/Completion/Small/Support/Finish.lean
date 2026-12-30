module

public import Levels.Completion.Small.Support.Step
public import Levels.Completion.Small.Transfer
import Mathlib.Tactic

/-! Connect the last stage of the support search to the signing search. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small.Prefix

variable {q : Nat} {p : Pair q} {z : Shape} {ys : Stage}

theorem both (h : Follows p z) (l : z.size = 2*q) :
    And (Supported (support z) p.U) (Supported (other q (support z)) p.V) := by
  constructor
  . intro i j
    rw [h i j (by rw [l]; exact i.isLt)]
    have e := (entry_cases p i j).1
    by_cases a : p.U i j = 0
    . simp [bits,j.isLt,a]
    simpa [bits,j.isLt,a] using e
  intro i j
  unfold other
  rw [Nat.testBit_xor,h i j (by rw [l]; exact i.isLt),Nat.testBit_two_pow_sub_one]
  have e := (entry_cases p i j).2
  by_cases a : p.U i j = 0 <;> simpa [bits,j.isLt,a] using e

def reaches (q : Nat) (xs : List Input) (z : Shape) :=
  decide (z.size = 2*q) &&
    (enumerated q (support z) (2*q)).all fun u =>
      (enumerated q (other q (support z)) (2*q)).all fun v =>
        decide (Membership.mem xs (Input.mk u.toArray v.toArray))

theorem normalized_all {xs : List Input} (witness : forall x, Membership.mem xs x ->
    forall (h : Valid q x) (s : Mask q), ((pair x h).pick s).Complete)
    (h : reaches q xs z = true) (p : Pair q)
    (hu : Normalized (support z) p.U) (hv : Normalized (other q (support z)) p.V) :
    forall s, (p.pick s).Complete := by
  cases covered hu p.low with | intro u a =>
  cases covered hv p.high with | intro v b =>
  simp only [reaches,Bool.and_eq_true] at h
  have hit := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h.2 u a.1) v b.1)
  let x := Input.mk u.toArray v.toArray
  have val : Valid q x := by
    unfold Valid
    dsimp only [x]
    rw [<- a.2, <- b.2]
    exact And.intro p.order (And.intro p.signs (And.intro (gram_dot.mp p.low) (gram_dot.mp p.high)))
  have e : p = pair x val := pair_eq a.2 b.2
  rw [e]
  exact witness x hit val

theorem finish {xs : List Input} (hne : Ne q 6)
    (witness : forall x, Membership.mem xs x -> forall (h : Valid q x) (s : Mask q),
      ((pair x h).pick s).Complete)
    (check : ys.toList.all (reaches q xs) = true) : Done q ys := by
  intro z hz p hp
  have h := List.all_eq_true.mp check z (by simpa using hz)
  have hx := h
  simp only [reaches,Bool.and_eq_true,decide_eq_true_eq] at hx
  have h0 := both hp hx.1
  cases normalize_signs h0.1 with | intro r hr =>
  cases hr with | intro c a =>
  cases normalize_signs h0.2 with | intro t ht =>
  cases ht with | intro d b =>
  have done := normalized_all witness h (changed p a.1 b.1 a.2.1 b.2.1) a.2.2 b.2.2
  rw [Goal,ite_eq_right hne]
  intro s
  let m : Mask q := fun i => if r i = t i then s i else !(s i)
  have e : (fun i => if r i = t i then m i else !(m i)) = s := by
    funext i
    by_cases eq : r i = t i <;> simp [m,eq]
  have r0 := transfer p a.1 b.1 a.2.1 b.2.1 m (done m)
  rw [e] at r0
  exact r0

theorem finish24 (h : forall z, Membership.mem ys z ->
    And (z.size = 12) (Listed (support z))) : Done 6 ys := by
  intro z hz p hp
  have g := both hp (h z hz).1
  exact supported_success p (h z hz).2 g.1 g.2

end NearMiss.Levels.Completion.Small.Prefix
