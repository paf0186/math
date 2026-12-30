import Teravainen.Packets

/-! Matomaki, Shao, Tao and Teravainen, arXiv:2204.03754v4,
Lemma 2.20(i),(ii) at theta = 5/8. -/

open Finset
noncomputable section
namespace Teravainen.Identity

local notation:50 x:51 " IN " t:51 => Membership.mem t x
local notation:50 x:51 " SUB " t:51 => LE.le x t

variable {D : Type} [DecidableEq D] {a : D -> Real} {S : Finset D}

private theorem cross {x b : Real} (hu : forall i, i IN S -> a i <= b)
    (hp : 0 <= x) (ht : x <= S.sum a) :
    exists T, T SUB S /\ x <= T.sum a /\ T.sum a <= x + max b 0 := by
  induction S using Finset.induction_on with
  | empty =>
    exact Exists.intro _ (And.intro (Finset.Subset.refl _)
      (And.intro ht (by simp; positivity)))
  | @insert i S hi ih =>
    by_cases h : x <= S.sum a
    next =>
      cases ih (fun j hj => hu j (mem_insert_of_mem hj)) h with | intro T hh =>
      exact Exists.intro T (And.intro (hh.1.trans (subset_insert _ _)) hh.2)
    next =>
      refine Exists.intro _ (And.intro (Finset.Subset.refl _) (And.intro ht ?_))
      rw [sum_insert hi]
      linarith [hu i (mem_insert_self i S), le_max_left b (0 : Real)]

private theorem balance (hu : forall i, i IN S -> a i <= 1/4)
    (ht : 1/2 <= S.sum a) :
    exists T, T SUB S /\ |T.sum a - (S \ T).sum a| <= 1/4 := by
  cases cross hu (show 0 <= (S.sum a - 1/4)/2 by linarith)
    (show (S.sum a - 1/4)/2 <= S.sum a by linarith) with | intro T h =>
  have hb := h.2.2
  rw [max_eq_left (by norm_num : 0 <= (1:Real)/4)] at hb
  refine Exists.intro T (And.intro h.1 (abs_le.mpr ?_))
  have hs := sum_sdiff h.1 (f := a)
  constructor <;> linarith [h.2.1]

variable [Fintype D]

def Three (a : D -> Real) : Prop :=
  exists p : D -> Fin 3,
    let d := fun j => (univ.filter (fun i => p i = j)).sum a
    1/4 <= d 0 /\ d 0 <= 1/2 /\ |d 1 - d 2| <= 1/4

private theorem label {T : Finset D} (h : T SUB univ \ S)
    (lo : 1/4 <= S.sum a) (hi : S.sum a <= 1/2)
    (hb : |T.sum a - ((univ \ S) \ T).sum a| <= 1/4) : Three a := by
  let p := fun i => if i IN S then (0 : Fin 3) else if i IN T then 1 else 2
  have u : univ.filter (fun i => p i = 0) = S := by
    ext i
    by_cases hi : i IN S <;> by_cases ht : i IN T <;> simp [p, hi, ht]
  have v : univ.filter (fun i => p i = 1) = T := by
    ext i
    by_cases ht : i IN T
    next => simp [p, ht, (mem_sdiff.mp (h ht)).2]
    next => by_cases hi : i IN S <;> simp [p, ht, hi]
  have w : univ.filter (fun i => p i = 2) = (univ \ S) \ T := by
    ext i
    by_cases hi : i IN S <;> by_cases ht : i IN T <;> simp [p, hi, ht]
  exact Exists.intro p (by dsimp; rw [u, v, w]; exact And.intro lo (And.intro hi hb))

theorem three (hs : univ.sum a = 1) (hu : forall i, a i < 3/8) : Three a := by
  by_cases h : exists i, 1/4 <= a i
  next =>
    cases h with | intro i hi =>
    let S : Finset D := {i}
    have ht : S.sum a = a i := sum_singleton _ _
    have hm := sum_sdiff (subset_univ S) (f := a)
    have hlo : 1/4 <= S.sum a := by linarith
    have hhi : S.sum a <= 1/2 := by linarith [hu i]
    by_cases h' : exists j, j IN univ \ S /\ 1/4 <= a j
    next =>
      cases h' with | intro j hj =>
      have hj' := singleton_subset_iff.mpr hj.1
      refine label hj' hlo hhi (abs_le.mpr ?_)
      have hr := sum_sdiff hj' (f := a)
      rw [sum_singleton] at hr
      rw [sum_singleton]
      constructor <;> linarith [hu i, hu j, hj.2]
    next =>
      push Not at h'
      cases balance (S := univ \ S) (a := a) (fun j hj => (h' j hj).le)
        (by linarith) with | intro T hT =>
      exact label hT.1 hlo hhi hT.2
  next =>
    push Not at h
    cases cross (S := univ) (a := a) (fun i _ => (h i).le)
      (by norm_num : (0:Real) <= 1/4) (by linarith) with | intro S hS =>
    have hh : S.sum a <= 1/2 := by
      have hb := hS.2.2
      norm_num at hb
      linarith
    cases balance (S := univ \ S) (a := a) (fun i _ => (h i).le)
      (by linarith [sum_sdiff hS.1 (f := a)]) with | intro T hT =>
    exact label hT.1 hS.2.1 hh hT.2

theorem two (hs : univ.sum a = 1) (hu : forall i, a i < 3/8)
    (hp : forall i j, Ne i j -> a i + a j < 9/16) :
    exists S : Finset D, 3/8 <= S.sum a /\ S.sum a <= 5/8 := by
  by_cases h : exists i, 1/4 < a i
  next =>
    cases h with | intro i hi =>
    let A := univ.erase i
    have ht : A.sum a + a i = 1 := (sum_erase_add _ _ (mem_univ i)).trans hs
    by_cases h' : exists j, j IN A /\ 1/4 < a j
    next =>
      cases h' with | intro j hj =>
      have hji := (mem_erase.mp hj.1).1
      refine Exists.intro {j,i} ?_
      rw [sum_pair hji]
      constructor <;> linarith [hp j i hji, hj.2]
    next =>
      push Not at h'
      cases cross (S := A) (a := a) (fun j hj => h' j hj)
        (show 0 <= 3/8 - a i by linarith [hu i]) (by linarith) with | intro T hT =>
      have hn : Not (i IN T) := fun h => (mem_erase.mp (hT.1 h)).1 rfl
      refine Exists.intro (insert i T) ?_
      rw [sum_insert hn]
      have hb := hT.2.2
      rw [max_eq_left (by norm_num : 0 <= (1:Real)/4)] at hb
      constructor <;> linarith [hT.2.1]
  next =>
    push Not at h
    cases cross (S := univ) (a := a) (fun i _ => h i)
      (by norm_num : (0:Real) <= 3/8) (by linarith) with | intro T hT =>
    exact Exists.intro T (And.intro hT.2.1 (hT.2.2.trans (by norm_num)))

end Teravainen.Identity
