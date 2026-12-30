import Eight.InitWide

/- Young 2612.10047, Sections 4.4 and 4.5. Index a sparse column by
its label and channel. On each group the sparse block still has
orthogonal rows, since its nonzero entries stay in that group. -/
noncomputable section
namespace Young.Eight.Rows.Start
open OddPart Second Finset Matrix
open scoped Classical

variable {q L J v k n : Nat} {C : Type} [Fintype C] [DecidableEq C]

abbrev Lane (q L J : Nat) (C : Type) := Prod (Place q L J) C

structure Thin (q L J k : Nat) (C : Type) [Fintype C] [DecidableEq C] where
  F : Bool -> Mat (Lane q L J C)
  entry : forall s, Entries (F s)
  gram : forall s, F s * (F s)^T = (k : Real) .* (1 : Mat (Lane q L J C))
  block : forall s i j, F s i j <> 0 -> group i.1 = group j.1
  uniq : forall s i a c d, F s i (a,c) <> 0 -> F s i (a,d) <> 0 -> c = d
  flip : forall i j, F false i j <> 0 <-> F true j i <> 0

namespace Thin
variable (t : Thin q L J k C) (r : Layout L J v)

def pick (i : Fin q) (x : Prod (Fin L) C) : Lane q L J C := (.inl (i,x.1),x.2)

theorem inside (s : Bool) (i : Fin q) (x : Prod (Fin L) C) (j : Fin q)
    (a : Fin L) (c : C) (h : t.F s (pick i x) (.inl (j,a),c) <> 0) : i = j :=
  Option.some.inj (t.block _ _ _ h)

theorem restrictGram (s : Bool) (i : Fin q) :
    let F := (t.F s).submatrix (pick (J:=J) i) (pick (J:=J) i)
    F * F^T = (k : Real) .* (1 : Mat (Prod (Fin L) C)) := by
  dsimp only
  ext x y
  have h := congrArg (fun A : Mat (Lane q L J C) => A (pick i x) (pick i y)) (t.gram s)
  simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type,
    Fintype.sum_sum_type] at h
  have ex (a : Fin J) (c : C) : t.F s (pick i x) (.inr a,c) = 0 := by
    by_contra ne
    simpa [pick, group] using t.block _ _ _ ne
  simp only [ex, zero_mul, sum_const_zero, add_zero] at h
  rw [sum_eq_single_of_mem i (mem_univ _)] at h
  . simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, pick, Prod.ext_iff] using h
  . intro j _ ne
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro c _
    have z : t.F s (pick i x) (.inl (j,a),c) = 0 := by
      by_contra nz
      exact ne (t.inside s i x j a c nz).symm
    rw [z, zero_mul]

def sets (i : Fin q) : Family (Fin L) C := fun s b c =>
  univ.filter fun a => Exists fun d => t.F s (pick i (b,c)) (pick i (a,d)) <> 0

theorem mem (i : Fin q) (s : Bool) (b : Fin L) (c : C) (a : Fin L) :
    Membership.mem (t.sets i s b c) a <->
    Exists fun d => t.F s (pick i (b,c)) (pick i (a,d)) <> 0 := by
  simp [sets]

theorem localPattern (hk : 0 < k) (i : Fin q) (s : Bool) :
    Pattern k (fun x : Prod (Fin L) C => fun a => Membership.mem (t.sets i s x.1 x.2) a) := by
  let D := (t.F s).submatrix (pick (J:=J) i) (pick (J:=J) i)
  let E := fun x y => D x y <> 0
  have h : Distinct E Prod.fst := by
    intro x y z hy hz e
    cases y with | mk a c =>
    cases z with | mk b d =>
    change a = b at e
    subst b
    exact Prod.ext rfl (t.uniq s (pick i x) (.inl (i,a)) c d hy hz)
  have pat := (markMatrix hk (A:=D) (fun x y => t.entry s _ _) (t.restrictGram s i)
    (Equiv.refl _) (fun _ _ => Iff.rfl) h).pat
  refine pat.reindex (Equiv.refl _) ?_
  intro x a
  rw [mem]
  constructor
  . rintro f
    cases f with | intro y hy =>
    exact Exists.intro y.2 (by rw [<- hy.1]; exact hy.2)
  . rintro f
    cases f with | intro d hd =>
    exact Exists.intro (a,d) (And.intro rfl hd)

theorem mixed (i : Fin q) (a b : Fin L) :
    (univ.sum fun c => if Membership.mem (t.sets i false b c) a then (1 : Int) else 0) =
    (univ.sum fun d => if Membership.mem (t.sets i true a d) b then (1 : Int) else 0) := by
  have hits (s : Bool) (x y : Fin L) (c : C) :
      (if Membership.mem (t.sets i s x c) y then (1 : Int) else 0) =
        univ.sum fun d => if t.F s (pick i (x,c)) (pick i (y,d)) <> 0 then 1 else 0 := by
    simp only [mem]
    split
    next h =>
      cases h with | intro d hd =>
      rw [sum_eq_single_of_mem d (mem_univ d), ite_eq_left hd]
      intro e _ ne
      exact ite_eq_right (fun he => ne (t.uniq s _ (.inl (i,y)) e d he hd))
    next h =>
      exact (sum_eq_zero fun d _ => ite_eq_right (fun he => h (Exists.intro d he))).symm
  simp_rw [hits]
  rw [sum_comm]
  simp_rw [t.flip]

theorem regular (hk : 0 < k) (i : Fin q) : Regular k (t.sets i) := by
  refine sparseRegular hk ?_ (t.localPattern hk i) (t.mixed i)
  intro s b c
  have e := rowCard (t.localPattern hk i s) (b,c)
  simpa using e

def rel (i j : Index q L J C) :=
  if i.1 = j.1 then i.2.1 <> j.2.1 /\ i.2.2 = j.2.2 else t.F i.1 i.2 j.2 <> 0

theorem distinct : Distinct t.rel r.secondCol := by
  intro i j a hj ha eq
  have h := r.second_eq.mp eq
  have bit : j.1 = a.1 := by simpa using h.1
  have pl := h.2
  apply Prod.ext bit
  apply Prod.ext pl
  unfold rel at hj ha
  rw [bit] at hj
  by_cases e : i.1 = a.1
  . rw [ite_eq_left e] at hj ha
    exact hj.2.symm.trans ha.2
  rw [ite_eq_right e] at hj ha
  exact t.uniq i.1 i.2 a.2.1 j.2.2 a.2.2 (by rw [<- pl]; exact hj) ha

theorem seenEq (s : Bool) (p : Place q L J) (c : C) (x : Label q L v) :
    sees t.rel r.secondCol (s,p,c) x <->
      (Exists fun a => r.second (!s) a = x /\ p <> a) \/
      (Exists fun a => r.second s a = x /\ Exists fun d => t.F s (p,c) (a,d) <> 0) := by
  constructor
  . rintro h
    cases h with | intro j hj =>
    have l : r.second (!j.1) j.2.1 = x := hj.1
    have e : if s = j.1 then p <> j.2.1 /\ c = j.2.2 else t.F s (p,c) j.2 <> 0 := hj.2
    split at e
    next b =>
      exact Or.inl (Exists.intro _ (And.intro (by rw [b]; exact l) e.1))
    next b =>
      have bit : s = (!j.1) := by cases s <;> cases j <;> simp_all
      exact Or.inr (Exists.intro j.2.1 (And.intro (by rw [bit]; exact l)
        (Exists.intro j.2.2 e)))
  . rintro (h|h)
    . cases h with | intro a ha =>
      exact Exists.intro (s,a,c) (And.intro ha.1 (by simp [rel, ha.2]))
    . cases h with | intro a ha =>
      cases ha.2 with | intro d hd =>
      exact Exists.intro (!s,a,d) (And.intro (by simp [Layout.secondCol, ha.1])
        (by cases s <;> exact hd))

theorem onLabel (s : Bool) (p : Place q L J) (c : C) (u : Bool) (j : Fin q) (a : Fin L) :
    sees t.rel r.secondCol (s,p,c) (.inl (u,j,a)) <->
      if u = s then Exists fun d => t.F s (p,c) (.inl (j,a),d) <> 0 else p <> .inl (j,a) := by
  rw [t.seenEq]
  cases s <;> cases u <;> simp [Layout.second, Sum.exists]

theorem ord (i : Fin q) (s : Bool) (b : Fin L) (c : C) :
    sees t.rel r.secondCol (s,.inl (i,b),c) =
      fun x => Not (ordinary i s b (t.sets i s b c) x) := by
  funext x
  apply propext
  cases x with
  | inl p =>
    cases p with | mk u p =>
    cases p with | mk j a =>
    rw [t.onLabel, ordinary]
    by_cases e : u = s
    . rw [ite_eq_left e, ite_eq_left e]
      by_cases h : j = i
      . subst j
        simp only [mem, pick, forall_const, not_not]
      . simp only [h, false_implies, not_true, iff_false]
        intro ex
        cases ex with | intro d hd =>
        exact h (t.inside s i (b,c) j a d hd).symm
    . simp [e, eq_comm]
  | inr a =>
    rw [t.seenEq, ordinary]
    have zero (x : Fin J) (d : C) : t.F s (.inl (i,b),c) (.inr x,d) = 0 := by
      by_contra ne
      simpa [group] using t.block _ _ _ ne
    simp [Layout.second, Sum.exists, zero, r.thin_range]

theorem exc (s : Bool) (a : Fin J) (c : C) (u : Bool) (i : Fin q) (b : Fin L) :
    sees t.rel r.secondCol (s,.inr a,c) (.inl (u,i,b)) <-> u = (!s) := by
  rw [t.onLabel]
  have zero (d : C) : t.F s (.inr a,c) (.inl (i,b),d) = 0 := by
    by_contra ne
    simpa [group] using t.block _ _ _ ne
  cases s <;> cases u <;> simp [zero]

theorem part (hk : 0 < k) (mk : Marked n r.secondCol (sees t.rel r.secondCol)) :
    Nonempty (Part n k true (r.secondCol (q:=q) (C:=C))) :=
  Nonempty.intro (Part.mk t.sets (t.regular hk) _ mk (t.ord r)
    (fun s a c => Exists.intro (!s) (t.exc r s a c)))

end Thin
end Young.Eight.Rows.Start
