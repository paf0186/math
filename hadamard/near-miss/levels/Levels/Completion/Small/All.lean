module

public import Levels.Completion.Small.TwentyFour
public import Levels.Completion.Small.Short
public import Levels.Completion.Small.Selected
public import Levels.Completion.Ternary
public import Levels.Completion.Failure
import Mathlib.Tactic

/-! The first order where a matching input can have no completing
transversal, with no input classification or search hypotheses. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Small
open Prefix

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem all_twelve (p : Pair 3) (s : Mask 3) : (p.pick s).Complete := by
  apply chain12 _ p s
  exact finish (by decide) (fun _ => all_short3) (by decide +kernel)

theorem all_sixteen (p : Pair 4) (s : Mask 4) : (p.pick s).Complete := by
  apply chain16 _ p s
  exact finish (by decide) (fun _ => all_short4) (by decide +kernel)

theorem every_selection {n : Nat} (X : Mat n) (lo : 8 <= n) (hi : n <= 16)
    (div : Dvd.dvd 4 n) (hx : IsSign X) (hr : Perfect X) (hc : Perfect X.transpose)
    (F : Fin n -> Prop) (hf : forall i j, F i -> F j -> Ne i j -> rowDot X i j = 0) :
    Exists fun H => And (IsHadamard H) (forall i, F i -> H i = X i) := by
  have h : Or (n = 8) (Or (n = 12) (n = 16)) := by omega
  rcases h with h|h|h <;> subst n
  . cases normalize hx hr hc (q := 2) rfl (by decide) with
    | intro z => exact selected z (all_eight z.p) F hf
  . cases normalize hx hr hc (q := 3) rfl (by decide) with
    | intro z => exact selected z (all_twelve z.p) F hf
  cases normalize hx hr hc (q := 4) rfl (by decide) with
  | intro z => exact selected z (all_sixteen z.p) F hf

theorem below32 {n : Nat} (X : Mat n) (lo : 8 <= n) (hi : n < 32)
    (div : Dvd.dvd 4 n) (hx : IsSign X) (hr : Perfect X) (hc : Perfect X.transpose) :
    Extends X := by
  have h : Or (n = 8) (Or (n = 12) (Or (n = 16) (Or (n = 20)
      (Or (n = 24) (n = 28))))) := by omega
  rcases h with h|h|h|h|h|h <;> subst n
  . cases normalize hx hr hc (q := 2) rfl (by decide) with
    | intro z => exact z.transversal.mpr (Exists.intro (fun _ => false) (all_eight z.p _))
  . cases normalize hx hr hc (q := 3) rfl (by decide) with
    | intro z => exact z.transversal.mpr (Exists.intro (fun _ => false) (all_twelve z.p _))
  . cases normalize hx hr hc (q := 4) rfl (by decide) with
    | intro z => exact z.transversal.mpr (Exists.intro (fun _ => false) (all_sixteen z.p _))
  . exact False.elim (Ternary.no_twenty X hx hr hc)
  . cases normalize hx hr hc (q := 6) rfl (by decide) with
    | intro z => exact z.transversal.mpr (all_twenty_four z.p)
  exact False.elim (Ternary.no_twenty_eight X hx hr hc)

def FailsAt (n : Nat) := And (8 <= n) (And (Dvd.dvd 4 n)
  (Exists fun X : Mat n => And (IsSign X) (And (Perfect X)
    (And (Perfect X.transpose) (Not (Extends X))))))

theorem first_failure : IsLeast (Set.ofPred FailsAt) 32 := by
  have f := Counterexample.failure
  refine And.intro (And.intro (by decide) (And.intro (by decide) (Exists.intro _
    (And.intro f.1 (And.intro f.2.1 (And.intro f.2.2.1 f.2.2.2.1)))))) ?_
  intro n h
  change FailsAt n at h
  cases h.2.2 with | intro X hx =>
    by_contra! lt
    exact hx.2.2.2 (below32 X h.1 lt h.2.1 hx.1 hx.2.1 hx.2.2.1)

end NearMiss.Levels.Completion.Small
