module

public import Levels.Completion.EightMore

/-! What the finite table proves about this square. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Counterexample
open Matrix Finset

def Cover : Prop := forall s : Mask 8, Exists fun w : Vec 8 => And (forall i, w i % 2 = 1)
  (And (dotProduct w w = 56) (forall j, Dvd.dvd 7 (univ.sum fun i =>
    U i j * (if s i then -dotProduct (V i) w else dotProduct (V i) w))))

theorem upper (table : Cover) (k : Nat) (hk : Extra X k) : k <= 8 := by
  cases (pair.extra_iff (standard 8) (standard 8)).mp hk
  rename_i s hs
  cases table s
  rename_i w hw
  have e := (pair.pick s).short_bound (by decide) hs ((pair.test s w).mpr hw.2.2) hw.1
  rw [hw.2.1] at e
  change (k:Int)*7 <= 56 at e
  omega

theorem impossible (table : Cover) : Not (Extends X) := by
  intro h
  have hk : Extra X 16 := (pair.extra_iff (standard 8) (standard 8)).mpr
    ((pair.choice_iff (standard 8) (standard 8)).mp h)
  have := upper table 16 hk
  contradiction

theorem sharp (table : Cover) : And (IsSign X)
    (And (Perfect X) (And (Perfect X.transpose)
      (And (Not (Extends X)) (And (Extra X 8) (forall k, Extra X k -> k <= 8))))) := by
  have h := pair.both_perfect (standard 8) (standard 8)
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2
    (And.intro (impossible table) (And.intro eight_more (upper table)))))

end NearMiss.Levels.Completion.Counterexample
