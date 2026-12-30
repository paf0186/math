module

public import Levels.Peak.Repair
import Levels.Completion.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Taking the columns of the target one at a time. -/
@[expose] public section
namespace NearMiss.Levels.Peak

open Finset Cutoff

variable {n : Nat} {X H : Mat n}

/-- Use the columns indexed by S from the target and all others from X. -/
def stage (X H : Mat n) (S : Finset (Fin n)) : Mat n :=
  Matrix.of fun i c => if Membership.mem S c then H i c else X i c

theorem stage_sign (hx : IsSign X) (hh : IsSign H) (S : Finset (Fin n)) :
    IsSign (stage X H S) := by
  intro i c
  by_cases h : Membership.mem S c
  . simpa [stage, h] using hh i c
  simpa [stage, h] using hx i c

@[simp] theorem stage_empty (X H : Mat n) : stage X H {} = X := by
  ext i c
  simp [stage]

@[simp] theorem stage_univ (X H : Mat n) : stage X H univ = H := by
  ext i c
  simp [stage]

private theorem unique_edit {c : Fin n} (hone : k X.transpose H.transpose c = 1) :
    Exists fun i => changed X.transpose H.transpose c = {i} := by
  apply card_eq_one.mp
  exact_mod_cast (show ((changed X.transpose H.transpose c).card:Int) = 1 from hone)

theorem stage_step (hx : IsSign X) (hh : IsSign H) (S : Finset (Fin n)) {c : Fin n}
    (hc : Not (Membership.mem S c)) (hone : k X.transpose H.transpose c = 1) :
    Exists fun i => stage X H (insert c S) = Cutoff.flip (stage X H S) i c := by
  cases unique_edit hone with | intro i hi
  have he (a : Fin n) : Iff (Ne (X a c) (H a c)) (a = i) := by
    simpa [hi] using (mem_changed_iff X.transpose H.transpose c a).symm
  refine Exists.intro i (Matrix.ext fun a b => ?_)
  by_cases hb : b = c
  . subst b
    by_cases ha : a = i
    . subst a
      simp [stage, Cutoff.flip, hc, of_changed hx hh ((he i).mpr rfl)]
    have heq : X a c = H a c := by simpa [ha] using he a
    simp [stage, Cutoff.flip, hc, ha, heq]
  by_cases ha : a = i <;> simp [stage, Cutoff.flip, hb, ha]

theorem stage_distance (S : Finset (Fin n))
    (hone : forall c, k X.transpose H.transpose c = 1) :
    d X (stage X H S) = (S.card:Int) := by
  have hrow (c : Fin n) : k X.transpose (stage X H S).transpose c =
      if Membership.mem S c then 1 else 0 := by
    by_cases hc : Membership.mem S c
    . have hchanged : changed X.transpose (stage X H S).transpose c =
          changed X.transpose H.transpose c := by
        ext i
        rw [mem_changed_iff, mem_changed_iff]
        simp [stage, hc]
      rw [ite_eq_left hc, k, hchanged]
      exact hone c
    simp [count_as_sum, stage, hc]
  rw [<- distance_transpose X (stage X H S), d]
  simp [hrow]

private theorem mixed_columns (hx : IsSign X) (hh : IsHadamard H)
    (hone : forall c, k X.transpose H.transpose c = 1)
    {S : Finset (Fin n)} {c f : Fin n} (hc : Membership.mem S c)
    (hf : Not (Membership.mem S f)) :
    defect (stage X H S).transpose c f ^ 2 = 4 := by
  let Z := (stage X H S).transpose
  have hcf : Ne f c := fun h => hf (by rw [h]; exact hc)
  have hs := (stage_sign hx hh.1 S).transpose
  have hc' (i : Fin n) : Z c i = H.transpose c i := by simp [Z, stage, hc]
  have hf' : changed Z H.transpose f = changed X.transpose H.transpose f := by
    ext i
    rw [mem_changed_iff, mem_changed_iff]
    simp [Z, stage, hf]
  cases unique_edit (hone f) with | intro i hi
  have hdot := dot_change hs hh.transpose.1 hc' (i := f)
  rw [hh.transpose.rowDot_eq, ite_eq_right hcf, sub_zero, hf', hi, sum_singleton] at hdot
  rw [defect_comm Z c f, defect_eq, ite_eq_right hcf, sub_zero, hdot]
  rcases hs f i with e | e <;> rcases hs c i with g | g <;> rw [e, g] <;> decide

/-- Columns whose matching partner is also still from X. -/
def remaining (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun c => And (Not (Membership.mem S c)) (Not (Membership.mem S (p c)))

theorem stage_energy (hx : IsSign X) (hh : IsHadamard H) {p : Equiv.Perm (Fin n)}
    (hp : Partners X.transpose p) (hone : forall c, k X.transpose H.transpose c = 1)
    (S : Finset (Fin n)) :
    E (stage X H S) =
      8*(S.card:Int)*((n:Int)-(S.card:Int)) + 16*((remaining p S).card:Int) := by
  classical
  let Z := (stage X H S).transpose
  let U := compl S
  have hm (c f : Fin n) :
      defect Z c f ^ 2 =
        (if Membership.mem S c then if Membership.mem U f then 4 else 0 else 0) +
        (if Membership.mem U c then if Membership.mem S f then 4 else 0 else 0) +
        (if Membership.mem (remaining p S) c then if f = p c then 16 else 0 else 0) := by
    by_cases hcf : c = f
    . subst f
      rw [defect_self (stage_sign hx hh.1 S).transpose]
      by_cases h : Membership.mem S c <;> simp [U, h, hp.ne c]
    by_cases hc : Membership.mem S c
    . by_cases hf : Membership.mem S f
      . have h : rowDot Z c f = rowDot H.transpose c f := by simp [rowDot, Z, stage, hc, hf]
        simp [defect_eq, hcf, h, hh.transpose.rowDot_eq, remaining, U, hc, hf]
      rw [show defect Z c f ^ 2 = 4 from mixed_columns hx hh hone hc hf]
      simp [remaining, U, hc, hf]
    by_cases hf : Membership.mem S f
    . rw [defect_comm Z c f, show defect Z f c ^ 2 = 4 from mixed_columns hx hh hone hf hc]
      by_cases hm : p c = f
      . simp [U, remaining, hc, hf, hm]
      simp [U, remaining, hc, hf, Ne.symm hm]
    have h : defect Z c f = defect X.transpose c f := by simp [defect_eq, rowDot, Z, stage, hc, hf]
    rw [h]
    by_cases hm : f = p c
    . subst f
      rw [<- sq_abs, hp.abs_defect c]
      simp [U, remaining, hc, hf]
    simp [U, remaining, hc, hf, hm, hp.other c f hm]
  have hsum (A B : Finset (Fin n)) :
      (univ.sum fun c => univ.sum fun f =>
        if Membership.mem A c then if Membership.mem B f then (4:Int) else 0 else 0) =
        (A.card:Int)*(B.card:Int)*4 := by
    have h (c : Fin n) :
        (univ.sum fun f => if Membership.mem A c then if Membership.mem B f then (4:Int) else 0 else 0) =
          if Membership.mem A c then (B.card:Int)*4 else 0 := by
      by_cases hc : Membership.mem A c <;> simp [hc]
    simp only [h, sum_ite_mem_eq, sum_const, nsmul_eq_mul]
    ring
  have hrem : (univ.sum fun c => univ.sum fun f =>
      if Membership.mem (remaining p S) c then if f = p c then (16:Int) else 0 else 0) =
      (remaining p S).card * (16:Int) := by
    simp [sum_ite_irrel]
  have hU := card_add_card_compl S
  rw [Fintype.card_fin] at hU
  have hU' : (U.card:Int) = (n:Int)-(S.card:Int) := by dsimp [U]; omega
  rw [<- E_transpose (stage_sign hx hh.1 S), E_defect (stage_sign hx hh.1 S).transpose]
  change univ.sum (fun c => univ.sum (fun f => defect Z c f ^ 2)) = _
  simp only [hm, sum_add_distrib, hsum, hrem, hU']
  ring

private def initial {m : Nat} (e : Equiv (Fin m) (Fin n)) (t : Nat) : Finset (Fin n) :=
  (univ : Finset (Fin (min t m))).map
    ((Fin.castLEEmb (Nat.min_le_right t m)).trans e.toEmbedding)

private theorem initial_mem {m : Nat} (e : Equiv (Fin m) (Fin n)) (t : Nat) (c : Fin n) :
    Iff (Membership.mem (initial e t) c) ((e.symm c).val < t) := by
  unfold initial
  constructor
  . intro h
    cases mem_map.mp h with | intro a ha
    have hval : a.val = (e.symm c).val := congrArg Fin.val (e.eq_symm_apply.mpr ha.2)
    have ht := a.isLt
    omega
  intro h
  let a : Fin (min t m) := Fin.mk (e.symm c).val (by have := (e.symm c).isLt; omega)
  apply mem_map.mpr
  refine Exists.intro a (And.intro (mem_univ _) ?_)
  apply e.eq_symm_apply.mp
  exact Fin.ext rfl

private theorem initial_card {m : Nat} (e : Equiv (Fin m) (Fin n)) (t : Nat) (ht : t <= m) :
    (initial e t).card = t := by
  simp [initial, Nat.min_eq_left ht]

private theorem initial_insert {m : Nat} (e : Equiv (Fin m) (Fin n)) {t : Nat} (ht : t < m) :
    And (Not (Membership.mem (initial e t) (e (Fin.mk t ht))))
      (initial e (t+1) = insert (e (Fin.mk t ht)) (initial e t)) := by
  constructor
  . simp [initial_mem]
  ext c
  have h : Iff (c = e (Fin.mk t ht)) ((e.symm c).val = t) := by
    constructor
    . intro h
      simp [h]
    . intro h
      exact e.symm_apply_eq.mp (Fin.ext h)
  simp only [mem_insert, initial_mem, h]
  omega

private theorem remaining_card {p : Equiv.Perm (Fin n)} (hp : Partners X.transpose p)
    {S : Finset (Fin n)} (h : forall c, Membership.mem S c -> Not (Membership.mem S (p c))) :
    (remaining p S).card + 2*S.card = n := by
  have hm (c : Fin n) :
      Iff (Membership.mem (S.map p.toEmbedding) c) (Membership.mem S (p c)) := by
    constructor
    . intro hm
      cases mem_map.mp hm with | intro a ha
      have e : p a = c := ha.2
      rw [<- e, hp.involutive a]
      exact ha.1
    intro hm
    exact mem_map.mpr (Exists.intro (p c) (And.intro hm (hp.involutive c)))
  have hdis : Disjoint S (S.map p.toEmbedding) := by
    rw [disjoint_left]
    intro c hS hm'
    exact h c hS ((hm c).mp hm')
  let T := S.disjUnion (S.map p.toEmbedding) hdis
  have hr : remaining p S = compl T := by
    ext c
    have he : p.symm c = p c := p.symm_apply_eq.mpr (hp.involutive c).symm
    simp [remaining, T, he]
  have ht := card_add_card_compl T
  rw [<- hr, Fintype.card_fin] at ht
  dsimp only [T] at ht
  rw [card_disjUnion, card_map] at ht
  omega

/-- An ordering that uses a representative of each matching pair before any
of their partners. -/
theorem column_schedule {p : Equiv.Perm (Fin n)} (hp : Partners X.transpose p)
    (h4 : Dvd.dvd 4 n) :
    Exists fun S : Nat -> Finset (Fin n) =>
      And (S 0 = {}) (And (S n = univ)
        (And (forall t, t <= n -> (S t).card = t)
          (And (forall t, t < n -> Exists fun c =>
            And (Not (Membership.mem (S t) c)) (S (t+1) = insert c (S t)))
            (And (forall t, 2*t <= n -> (remaining p (S t)).card + 2*t = n)
              (forall t, n <= 2*t -> remaining p (S t) = {}))))) := by
  cases h4 with | intro q hn
  cases Completion.paired_labels p hp.ne hp.involutive hn with | intro r hr
  let e : Equiv (Fin (2*q+2*q)) (Fin n) := finSumFinEquiv.symm.trans r
  let S := initial e
  have hl (i : Completion.Idx q) : (e.symm (r (.inl i))).val = i.val := by
    simp [e, finSumFinEquiv]
  have ht (i : Completion.Idx q) : (e.symm (r (.inr i))).val = 2*q+i.val := by
    simp [e, finSumFinEquiv, Nat.add_comm]
  have hcard (t : Nat) (ht : t <= n) : (S t).card = t := initial_card e t (by omega)
  refine Exists.intro S (And.intro ?_ (And.intro ?_ (And.intro hcard (And.intro ?_ (And.intro ?_ ?_)))))
  . ext c
    simp [S, initial_mem]
  . ext c
    have hb := (e.symm c).isLt
    simp [S, initial_mem, show (e.symm c).val < n by omega]
  . intro t h
    have ht' : t < 2*q+2*q := by omega
    exact Exists.intro (e (Fin.mk t ht')) (initial_insert e ht')
  . intro t h
    suffices (remaining p (S t)).card + 2*(S t).card = n by
      simpa only [hcard t (by omega)] using this
    apply remaining_card hp
    intro c hmem hp'
    have hm := (initial_mem e t c).mp hmem
    have hm' := (initial_mem e t (p c)).mp hp'
    have hrep := r.apply_symm_apply c
    cases h : r.symm c with
    | inl i =>
      rw [<- hrep, h, hr, Completion.mate, Sum.elim_inl, ht] at hm'
      omega
    | inr i =>
      rw [<- hrep, h, ht] at hm
      omega
  intro t h
  ext c
  refine Iff.intro ?_ (fun h => by simp at h)
  intro hrem
  exfalso
  have hm := mem_filter.mp hrem
  have hrep := r.apply_symm_apply c
  cases h : r.symm c with
  | inl i =>
    apply hm.2.1
    apply (initial_mem e t c).mpr
    rw [<- hrep, h, hl]
    have hi := i.isLt
    omega
  | inr i =>
    apply hm.2.2
    apply (initial_mem e t (p c)).mpr
    rw [<- hrep, h, hr, Completion.mate, Sum.elim_inr, hl]
    have hi := i.isLt
    omega

end NearMiss.Levels.Peak
