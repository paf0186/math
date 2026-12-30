import Pairing.Edges

namespace Young.Witness
open Matching

variable {J L : Type} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {N b : Nat} {S : J -> Finset L} {w : Witness N S} {U V : Matrix J J Real}
  {p : Matching S} {u : Orientation p}

def link (w : Witness N S) (p : Matching S) (U V : Matrix J J Real) (i j : J) : Prop :=
  Or (p.val i = j) (Not (And (w.edge p U V i j 1) (w.edge p U V i j (-1))))

abbrev Component (w : Witness N S) (p : Matching S) (U V : Matrix J J Real) :=
  Quot (w.link p U V)

abbrev Solutions (w : Witness N S) (p : Matching S) (U V : Matrix J J Real) :=
  {v : Orientation p // (w.fill v U V).IsHadamard}

private theorem parity (E : Real -> Prop) (a b c d : Bool) :
    let s := fun x : Bool => if x then (-1 : Real) else 1
    E (s a * s b) -> (E (s c * s d) <->
      (Not (And (E 1) (E (-1))) -> Bool.xor a c = Bool.xor b d)) := by
  intro s ok
  cases a <;> cases b <;> cases c <;> cases d <;> simp [s] at ok <;> simp [s, ok]

/-- Relative to a solution, a sign change must be constant on every link. -/
theorem relative_iff (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) (ok : (w.fill u U V).IsHadamard)
    (v : Orientation p) :
    (w.fill v U V).IsHadamard <->
      forall i j, w.link p U V i j ->
        Bool.xor (u.val i) (v.val i) = Bool.xor (u.val j) (v.val j) := by
  have base := (edge_iff u pos rows a d).mp ok
  rw [edge_iff v pos rows a d]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  refine (parity _ (u.val i) (u.val j) (v.val i) (v.val j) (base i j)).trans ?_
  constructor
  case mp =>
    intro h hl
    cases hl with
    | inl e => subst j; simp [u.property, v.property]
    | inr e => exact h e
  case mpr => exact fun h e => h (Or.inr e)

/-- Every component can be reversed independently. -/
def componentEquiv (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) (ok : (w.fill u U V).IsHadamard) :
    Equiv (w.Solutions p U V) (w.Component p U V -> Bool) := by
  let q := Quot.mk (w.link p U V)
  let change (f : w.Component p U V -> Bool) : Orientation p :=
    Subtype.mk (fun i => Bool.xor (u.val i) (f (q i))) (by
      intro i
      have eq : q i = q (p.val i) := Quot.sound (Or.inl rfl)
      simp [u.property, <- eq])
  have diff (f : w.Component p U V -> Bool) (i : J) :
      Bool.xor (u.val i) ((change f).val i) = f (q i) := by simp [change]
  have works (f : w.Component p U V -> Bool) : (w.fill (change f) U V).IsHadamard := by
    rw [relative_iff pos rows a d ok]
    intro i j h
    rw [diff, diff]
    exact congrArg f (Quot.sound h)
  refine {
    toFun := fun v => Quot.lift (fun i => Bool.xor (u.val i) (v.val.val i))
      ((relative_iff pos rows a d ok v.val).mp v.property)
    invFun := fun f => Subtype.mk (change f) (works f)
    left_inv := ?left
    right_inv := ?right }
  case left =>
    intro v
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change Bool.xor (u.val i) (Bool.xor (u.val i) (v.val.val i)) = v.val.val i
    simp
  case right =>
    intro f
    funext c
    exact Quot.inductionOn c (diff f)

theorem solution_count (pos : 0 < N) (rows : Fintype.card J = 2 * N * b)
    (a : w.Blocks U) (d : w.Blocks V) (ok : (w.fill u U V).IsHadamard) :
    Nat.card (w.Solutions p U V) = 2 ^ Nat.card (w.Component p U V) := by
  rw [Nat.card_congr (componentEquiv pos rows a d ok), Nat.card_fun,
    Nat.card_eq_fintype_card, Fintype.card_bool]

end Young.Witness
