module

public import Levels.Completion.Odd.Sound
public import Levels.Completion.Odd.Data

/-! A matching defect at odd quarter-order. Exactly ten additions are possible. -/
@[expose] public section
namespace NearMiss.Levels.Completion.Odd
open Matrix
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def pair : Pair 9 where
  U := U
  V := V
  order := by decide
  low := gram_dot.mpr (by decide +kernel)
  high := gram_dot.mpr (by decide +kernel)
  signs := by unfold Signs Sign; decide +kernel

noncomputable def X : Mat 36 := pair.square (standard 9) (standard 9)

def choice : Mask 9 := fun i => (21402:Nat).testBit i.val

def words : Array Nat := #[20864884674, 21604607771, 24784181371, 26913897095,
  39786497637, 39930580112, 48170916282, 62671929345, 64588701486, 68467561635]

def extra (t : Fin 10) : Word 9 := fun j =>
  if (words[t.val]!).testBit (Sum.elim Fin.val (fun i => 18+i.val) j) then -1 else 1

theorem added (i : Fin 10) : (pair.pick choice).Addition (extra i) := by
  constructor
  . intro j
    unfold extra
    split
    . exact Or.inr rfl
    exact Or.inl rfl
  revert i
  decide +kernel

theorem ten_more : Extra X 10 := by
  apply (pair.extra_iff (standard 9) (standard 9)).mpr
  refine Exists.intro choice (Exists.intro extra (And.intro added ?_))
  decide +kernel

theorem upper (k : Nat) (hk : Extra X k) : k <= 10 := by
  cases (pair.extra_iff (standard 9) (standard 9)).mp hk
  rename_i s hs
  exact limit (p := pair) (s := s) batches complete valid hs

theorem impossible : Not (Extends X) := by
  intro h
  have hk : Extra X 18 := (pair.extra_iff (standard 9) (standard 9)).mpr
    ((pair.choice_iff (standard 9) (standard 9)).mp h)
  exact (by decide : Not (18 <= 10)) (upper 18 hk)

theorem failure : And (IsSign X) (And (Perfect X) (And (Perfect X.transpose)
      (And (Not (Extends X)) (And (Extra X 10) (forall k, Extra X k -> k <= 10))))) := by
  have h := pair.both_perfect (standard 9) (standard 9)
  exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2
    (And.intro impossible (And.intro ten_more upper))))

end NearMiss.Levels.Completion.Odd
