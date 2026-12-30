module

public import Levels.Peak.Energy
public import Levels.Peak.Schedule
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

private structure OptimalPath (X H : Mat n) (P : Nat -> Mat n) : Prop where
  path : SingleFlipPath P n
  start : P 0 = X
  finish : P n = H
  peak : forall t, t <= n -> E (P t) <= 2*(n:Int)^2+32
  near_dist : d X (P (n-2)) = (n:Int)-2
  near_energy : E (P (n-2)) = 16*((n:Int)-2)

private theorem OptimalPath.transpose {P : Nat -> Mat n} (hp : OptimalPath X H P)
    (hx : IsSign X) :
    OptimalPath X.transpose H.transpose (fun t => (P t).transpose) := by
  have hs : IsSign (P 0) := by rw [hp.start]; exact hx
  refine OptimalPath.mk ?_ (congrArg Matrix.transpose hp.start)
    (congrArg Matrix.transpose hp.finish) ?_ ?_ ?_
  . intro t ht
    cases hp.path t ht with | intro i hi
    cases hi with | intro c hc
    exact Exists.intro c (Exists.intro i (by dsimp only; rw [hc, flip_transpose]))
  . intro t ht
    rw [E_transpose (hp.path.sign hs t ht)]
    exact hp.peak t ht
  . rw [distance_transpose, hp.near_dist]
  . rw [E_transpose (hp.path.sign hs (n-2) (by omega))]
    exact hp.near_energy

private theorem optimal_columns (hx : IsSign X) (hh : IsHadamard H)
    (hn : 12 <= n) (h4 : Dvd.dvd 4 n) (hc : Perfect X.transpose)
    (hone : forall c, k X.transpose H.transpose c = 1) :
    Exists fun P => OptimalPath X H P := by
  cases exists_partners hc with | intro p hp
  cases column_schedule hp h4 with | intro S hS
  obtain hstart := hS.1
  obtain hend := hS.2.1
  obtain hcard := hS.2.2.1
  obtain hstep := hS.2.2.2.1
  obtain hfirst := hS.2.2.2.2.1
  obtain hlast := hS.2.2.2.2.2
  let P (t : Nat) := stage X H (S t)
  refine Exists.intro P (OptimalPath.mk ?_ ?_ ?_ ?_ ?_ ?_)
  . intro t ht
    cases hstep t ht with | intro c h
    cases stage_step hx hh.1 (S t) h.1 (hone c) with | intro i hi
    exact Exists.intro i (Exists.intro c (by dsimp [P]; rw [h.2, hi]))
  . simp [P, hstart]
  . simp [P, hend]
  . intro t ht
    change E (stage X H (S t)) <= _
    rw [stage_energy hx hh hp hone, hcard t ht]
    by_cases h : 2*t <= n
    . have he : ((remaining p (S t)).card:Int) = (n:Int)-2*(t:Int) := by
        have := hfirst t h
        omega
      rw [he]
      nlinarith only [sq_nonneg ((n:Int)-2*(t:Int)-4)]
    rw [hlast t (by omega), card_empty, Nat.cast_zero, mul_zero, add_zero]
    nlinarith only [sq_nonneg ((n:Int)-2*(t:Int))]
  . change d X (stage X H (S (n-2))) = _
    rw [stage_distance _ hone, hcard (n-2) (by omega)]
    omega
  . change E (stage X H (S (n-2))) = _
    rw [stage_energy hx hh hp hone, hcard (n-2) (by omega), hlast (n-2) (by omega),
      card_empty, Nat.cast_zero, mul_zero, add_zero, show ((n-2:Nat):Int) = (n:Int)-2 by omega]
    ring

private theorem optimal_path (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : Perfect X) (hc : Perfect X.transpose) (hh : IsHadamard H)
    (hd : d X H = (n:Int)) : Exists fun P => OptimalPath X H P := by
  rcases one_edit_axis hx hh hn hd hr hc with h | h
  . have hr' : Perfect X.transpose.transpose := by simpa only [Matrix.transpose_transpose] using hr
    have hh' : forall c, k X.transpose.transpose H.transpose.transpose c = 1 := by
      simpa only [Matrix.transpose_transpose] using h
    cases optimal_columns hx.transpose hh.transpose hn h4 hr' hh' with | intro P hp
    have hP := hp.transpose hx.transpose
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose] at hP
    exact Exists.intro _ hP
  exact optimal_columns hx hh hn h4 hc h

/-- There is a path of length n to the given target with peak at most
the universal lower bound. -/
theorem shortest_path (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : Perfect X) (hc : Perfect X.transpose) (hh : IsHadamard H)
    (hd : d X H = (n:Int)) :
    Exists fun P : Nat -> Mat n =>
      And (SingleFlipPath P n) (And (P 0 = X) (And (P n = H)
        (forall t, t <= n -> E (P t) <= 2*(n:Int)^2+32))) := by
  cases optimal_path hx hn h4 hr hc hh hd with | intro P hp
  exact Exists.intro P (And.intro hp.path (And.intro hp.start (And.intro hp.finish hp.peak)))

/-- There is a shortest path attaining the peak bound whose stage n-2
has distance n-2 from the start and error 16(n-2). -/
theorem shortest_path_exact (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : Perfect X) (hc : Perfect X.transpose) (hh : IsHadamard H)
    (hd : d X H = (n:Int)) :
    Exists fun P : Nat -> Mat n =>
      And (SingleFlipPath P n) (And (P 0 = X) (And (P n = H)
        (And (forall t, t <= n -> E (P t) <= 2*(n:Int)^2+32)
          (And (d X (P (n-2)) = (n:Int)-2) (E (P (n-2)) = 16*((n:Int)-2)))))) := by
  cases optimal_path hx hn h4 hr hc hh hd with | intro P hp
  exact Exists.intro P (And.intro hp.path (And.intro hp.start (And.intro hp.finish
    (And.intro hp.peak (And.intro hp.near_dist hp.near_energy)))))

/-- The nearest sign square of error strictly below the matching level is
at distance n-2 when a target exists at distance n. -/
theorem nearest_improvement (hx : IsSign X) (hn : 12 <= n) (h4 : Dvd.dvd 4 n)
    (hr : Perfect X) (hc : Perfect X.transpose) (hh : IsHadamard H)
    (hd : d X H = (n:Int)) :
    And (Exists fun Y : Mat n => And (IsSign Y)
      (And (E Y < 16*(n:Int)) (d X Y = (n:Int)-2)))
      (forall Y : Mat n, IsSign Y -> E Y < 16*(n:Int) -> (n:Int)-2 <= d X Y) := by
  cases optimal_path hx hn h4 hr hc hh hd with | intro P hp
  have hs : IsSign (P 0) := by rw [hp.start]; exact hx
  have he : E (P (n-2)) < 16*(n:Int) := by rw [hp.near_energy]; omega
  refine And.intro (Exists.intro (P (n-2)) (And.intro (hp.path.sign hs _ (by omega))
    (And.intro he hp.near_dist))) ?_
  intro Y
  exact improvement_lower hn h4 hx hr

end NearMiss.Levels.Peak
