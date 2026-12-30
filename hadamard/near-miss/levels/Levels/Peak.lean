module

public import Levels.Peak.Energy
public import Levels.Matching
import NearMiss.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The peak along a single-entry repair of a two-axis matching. -/
@[expose] public section
namespace NearMiss.Levels.Peak

open Finset Cutoff
variable {n : Nat} {X H : Mat n}

/-- A path with one sign flip at each of its specified steps. -/
def SingleFlipPath (P : Nat -> Mat n) (length : Nat) : Prop :=
  forall t, t < length -> Exists fun i => Exists fun c =>
    P (t+1) = Cutoff.flip (P t) i c

private theorem SingleFlipPath.sign {P : Nat -> Mat n} {length : Nat}
    (hP : SingleFlipPath P length) (hstart : IsSign (P 0)) :
    forall t, t <= length -> IsSign (P t) := by
  intro t ht
  induction t with
  | zero => exact hstart
  | succ t ih =>
    cases hP t (by omega) with | intro i hi
    cases hi with | intro c hc
    rw [hc]
    exact flip_sign (ih (by omega)) i c

private theorem intermediate_distance {f : Nat -> Int} {length : Nat} {a : Int}
    (hstep : forall t, t < length -> f (t+1) <= f t + 1)
    (hstart : f 0 <= a) (hend : a <= f length) :
    Exists fun t => And (t <= length) (f t = a) := by
  induction length with
  | zero => exact Exists.intro 0 (And.intro (Nat.le_refl _) (le_antisymm hstart hend))
  | succ length ih =>
    by_cases h : a <= f length
    . cases ih (fun t ht => hstep t (by omega)) h with | intro t ht
      exact Exists.intro t (And.intro (by omega) ht.2)
    . have hs := hstep length (by omega)
      exact Exists.intro (length+1) (And.intro (Nat.le_refl _) (by omega))

theorem path_lower (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : Perfect X) (hc : Perfect X.transpose) (hh : IsHadamard H)
    {P : Nat -> Mat n} {length : Nat} (hP : SingleFlipPath P length)
    (hstart : P 0 = X) (hend : P length = H) :
    Exists fun t => And (t <= length) (2*(n:Int)^2+32 <= E (P t)) := by
  let a : Int := (n:Int)/2 - 2
  have hs : IsSign (P 0) := by rw [hstart]; exact hx
  have h0 : d X (P 0) <= a := by
    rw [hstart, d_sum]
    simp
    dsimp [a]
    omega
  have hL : a <= d X (P length) := by
    rw [hend]
    have hf := hr.far hx hh
    dsimp [a]
    omega
  have step (t : Nat) (ht : t < length) : d X (P (t+1)) <= d X (P t) + 1 := by
    have h := triangle X (P t) (P (t+1))
    cases hP t ht with | intro i hi
    cases hi with | intro c hc
    rw [hc, dist_flip (hP.sign hs t (by omega))] at h
    rw [hc]
    exact h
  cases intermediate_distance step h0 hL with | intro t ht
  have hb := distance_lower hx (hP.sign hs t ht.1) hr hc
  rw [ht.2] at hb
  have hn' : (n:Int) = 2*(a+2) := by dsimp [a]; omega
  have he : 16*(n:Int) + 8*a*((n:Int)-4-a) = 2*(n:Int)^2+32 := by
    rw [hn']
    ring
  exact Exists.intro t (And.intro ht.1 (by rw [<- he]; exact hb))

/-- Every sign square below the matching level costs at least n-2 edits. -/
theorem improvement_lower (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hx : IsSign X) (hr : Perfect X) {Y : Mat n} (hy : IsSign Y)
    (he : E Y < 16*(n:Int)) : (n:Int)-2 <= d X Y := by
  by_cases hzero : E Y = 0
  . have h := hr.far hx ((zero_iff hy).mp hzero)
    omega
  have hp : 0 < E Y := lt_of_le_of_ne (E_nonneg hy) (Ne.symm hzero)
  cases close hy hn h4 hp he with | intro H hH
  have h := hr.far hx hH.1
  have ht := triangle X Y H
  omega

end NearMiss.Levels.Peak
