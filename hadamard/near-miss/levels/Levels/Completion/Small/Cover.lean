module

public import Levels.Completion.Small.Enumerate
import Mathlib.Tactic

/-! Coverage of the finite row search. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small

variable {q : Nat} {s : Support} {X : Sq q}

private theorem tail_entry {d : Nat} (hd : d < 4) (x i : Nat) :
    entry (d + 4*x) (i+1) = entry x i := by
  have e : (d + 4*x) >>> 2 = x := by rw [Nat.shiftRight_eq_div_pow]; omega
  unfold entry
  rw [show 2 * (i+1) = 2 + 2*i by omega, Nat.shiftRight_add, e]

private theorem encode (m : Nat) (f : Nat -> List Nat) (a : Nat -> Int)
    (h : forall j, j < m -> Exists fun d => And (Membership.mem (f j) d)
      (And (d < 4) (a j = (d:Int) - 1))) :
    Exists fun x => And (Membership.mem (words m f) x)
      (forall j, j < m -> a j = entry x j) := by
  induction m generalizing f a with
  | zero => exact Exists.intro 0 (And.intro (by simp [words]) (by intros; omega))
  | succ m ih =>
    cases h 0 (by omega) with | intro d hd =>
    cases ih (fun i => f (i+1)) (fun i => a (i+1)) (fun j hj => h (j+1) (by omega)) with
    | intro x hx =>
      refine Exists.intro (d+4*x) (And.intro ?_ ?_)
      . rw [words]
        exact List.mem_flatMap.mpr (Exists.intro x (And.intro hx.1
          (List.mem_map.mpr (Exists.intro d (And.intro hd.1 rfl)))))
      intro i hi
      cases i with
      | zero =>
        have e : (d + 4*x) % 4 = d := by have := hd.2.1; omega
        simpa [entry,e] using hd.2.2
      | succ i =>
        rw [tail_entry hd.2.1]
        exact hx.2 i (by omega)

def Normalized (s : Support) (X : Sq q) : Prop :=
  forall i j, Exists fun d => And (Membership.mem (digits (2*q) s i.val j.val) d)
    (And (d < 4) (X i j = (d:Int)-1))

theorem covered (hs : Normalized s X) {w : Int} (hg : Gram X w) :
    Exists fun xs => And (Membership.mem (enumerated q s (2*q)) xs)
      (X = decode q xs.toArray) := by
  have rows (i : Idx q) : Exists fun x =>
      And (Membership.mem (words (2*q) (digits (2*q) s i.val)) x) (X i = row q x) := by
    let a : Nat -> Int := fun j => if h : j < 2*q then X i (Fin.mk j h) else 0
    have e (j : Nat) (hj : j < 2*q) : Exists fun d =>
        And (Membership.mem (digits (2*q) s i.val j) d)
          (And (d < 4) (a j = (d:Int) - 1)) := by
      simpa [a,hj] using hs i (Fin.mk j hj)
    cases encode _ _ a e with | intro x hx =>
      exact Exists.intro x (And.intro hx.1 (funext fun j => by
        simpa [a,j.isLt,row] using hx.2 j.val j.isLt))
  have step (k : Nat) (hk : k <= 2*q) : Exists fun xs =>
      And (Membership.mem (enumerated q s k) xs) (And (xs.length = k)
        (forall i : Idx q, i.val < k -> X i = row q (xs[i.val]?.getD 0))) := by
    induction k with
    | zero => exact Exists.intro [] (And.intro (by simp [enumerated])
        (And.intro rfl (by intros; omega)))
    | succ k ih =>
      cases ih (by omega) with | intro xs hxs =>
      let i : Idx q := Fin.mk k hk
      cases rows i with | intro x hx =>
      have ok : xs.all (orthogonal q x) = true := by
        apply List.all_eq_true.mpr
        intro y hy
        cases List.getElem_of_mem hy with | intro j hj =>
        cases hj with | intro hj hy =>
        let l : Idx q := Fin.mk j (by omega)
        have hl := hxs.2.2 l (by change j < k; omega)
        simp only [l,List.getElem?_eq_getElem hj,Option.getD_some,hy] at hl
        have e := gram_dot.mp hg i l
        have ne : Ne i l := fun a => by have := congrArg Fin.val a; simp [i,l] at this; omega
        rw [ite_eq_right ne,hx.2,hl] at e
        exact decide_eq_true e
      refine Exists.intro (xs ++ [x]) (And.intro ?_ (And.intro (by simp [hxs.2.1]) ?_))
      . rw [enumerated]
        exact List.mem_flatMap.mpr (Exists.intro xs (And.intro hxs.1
          (List.mem_map.mpr (Exists.intro x (And.intro (List.mem_filter.mpr
            (And.intro hx.1 ok)) rfl)))))
      intro j hj
      by_cases hjk : j.val < k
      . rw [List.getElem?_append_left (by omega)]
        exact hxs.2.2 j hjk
      have e : j = i := Fin.ext (by change j.val = k; omega)
      subst j
      rw [List.getElem?_append_right (by change xs.length <= k; omega)]
      simpa [i,hxs.2.1] using hx.2
  cases step (2*q) le_rfl with | intro xs hxs =>
    refine Exists.intro xs (And.intro hxs.1 ?_)
    ext i j
    rw [hxs.2.2 i i.isLt]
    simp [row,entry,decode]

end NearMiss.Levels.Completion.Small
