module

public import Levels.Completion.Extend
public import Levels.Normalize

/-! Label the edges of a signed perfect matching, orient them and make them positive. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset Cutoff
variable {n q : Nat} {X H : Mat n}

theorem signed_dot (u v : Fin n -> Bool) (X : Mat n) (i j : Fin n) :
    rowDot (signed X u v) i j =
      if u i = u j then rowDot X i j else -rowDot X i j := by
  unfold rowDot
  split <;> rename_i h
  . apply sum_congr rfl
    intro k _
    by_cases he : u j = v k <;> simp [signed,h,he]
  rw [<- sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  cases hi : u i <;> cases hj : u j <;> cases hk : v k <;> simp_all [signed]

theorem signed_defect (u v : Fin n -> Bool) (X : Mat n) (i j : Fin n) :
    defect (signed X u v) i j =
      if u i = u j then defect X i j else -defect X i j := by
  rw [defect_eq,defect_eq,signed_dot]
  by_cases h : i = j
  . simp [h]
  simp [h]

theorem sign_extends (u v : Fin n -> Bool) (h : Extends X) :
    Extends (signed X u v) := by
  cases h
  rename_i H hh
  refine Exists.intro _ (And.intro (sign_hadamard u v hh.1) ?_)
  intro i j hij ne
  have hr : Ne (rowDot X i j) 0 := by
    intro he
    rw [signed_dot,he] at ne
    simp at ne
  have keep (k) (hk : H k = X k) : signed H u v k = signed X u v k := by
    funext l
    simp [signed,hk]
  exact Or.imp (keep _) (keep _) (hh.2 i j hij hr)

theorem sign_iff (u v : Fin n -> Bool) : Iff (Extends X) (Extends (signed X u v)) := by
  refine Iff.intro (sign_extends u v) ?_
  intro h
  have e := sign_extends u v h
  rwa [sign_twice] at e

theorem paired_labels (p : Fin n -> Fin n) (hp : forall i, Ne i (p i))
    (hi : Function.Involutive p) (hn : n = 4*q) :
    Exists fun r : Labels q n => forall i, p (r i) = r (mate i) := by
  let I := {i : Fin n // i < p i}
  let f : Sum I I -> Fin n := Sum.elim (fun i => i.val) (fun i => p i.val)
  have cross (i j : I) : Ne i.val (p j.val) := by
    intro e
    have h := i.property
    rw [e,hi] at h
    exact lt_asymm h j.property
  have inj : Function.Injective f := by
    rintro (i|i) (j|j) e
    . exact congrArg Sum.inl (Subtype.ext e)
    . exact False.elim (cross i j e)
    . exact False.elim (cross j i e.symm)
    exact congrArg Sum.inr (Subtype.ext (hi.injective e))
  have surj : Function.Surjective f := by
    intro i
    rcases lt_or_gt_of_ne (hp i) with h|h
    . exact Exists.intro (.inl (Subtype.mk i h)) rfl
    exact Exists.intro (.inr (Subtype.mk (p i) (by rw [hi]; exact h))) (hi i)
  let g := Equiv.ofBijective f (And.intro inj surj)
  have hc : Fintype.card (Idx q) = Fintype.card I := by
    have he := Fintype.card_congr g
    rw [Fintype.card_sum,Fintype.card_fin] at he
    rw [Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hc
  refine Exists.intro ((Equiv.sumCongr e e).trans g) ?_
  rintro (i|i)
  . rfl
  exact hi (e i).val

theorem axis (hx : Perfect X) (hn : n = 4*q) :
    Exists fun r : Labels q n => Exists fun u : Fin n -> Bool =>
      forall v, Realizes (signed X u v) r := by
  let p (i) := Classical.choose (hx i)
  have prop (i) : And (Ne i (p i)) (And (|defect X i (p i)| = 4)
      (forall k, Ne k (p i) -> defect X i k = 0)) := Classical.choose_spec (hx i)
  have inv : Function.Involutive p := by
    intro i
    by_contra he
    have h := (prop i).2.1
    rw [defect_comm,(prop (p i)).2.2 _ (Ne.symm he)] at h
    contradiction
  cases paired_labels p (fun i => (prop i).1) inv hn
  rename_i r hr
  let a : Both q -> Bool := Sum.elim (fun _ => false)
    (fun i => decide (defect X (r (.inl i)) (r (.inr i)) < 0))
  let u := fun i => a (r.symm i)
  have pos (i : Idx q) (v) : defect (signed X u v) (r (.inl i)) (r (.inr i)) = 4 := by
    have h := (prop (r (.inl i))).2.1
    rw [hr] at h
    change |defect X (r (.inl i)) (r (.inr i))| = 4 at h
    rw [signed_defect]
    simp only [u,Equiv.symm_apply_apply,a,Sum.elim_inl,Sum.elim_inr]
    rcases (abs_eq (by decide : (0:Int) <= 4)).mp h with e|e <;> rw [e] <;> decide
  refine Exists.intro r (Exists.intro u ?_)
  intro v i j
  split
  . subst j
    cases i with
    | inl k => exact pos k v
    | inr k => exact (defect_comm _ _ _).trans (pos k v)
  rename_i ne
  have he := (prop (r i)).2.2 (r j) (by rw [hr]; exact r.injective.ne (Ne.symm ne))
  rw [signed_defect,he]
  simp

end NearMiss.Levels.Completion
