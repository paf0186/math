import Eight.MixedClear

/- Young 2612.10047, Section 6.5. -/
namespace Young.Eight.Rows
open Finset OddPart
open scoped Classical

namespace Mixed

variable {X : Type} [DecidableEq X] {P : Nat -> Arrays X -> Prop}
  {k N C : Nat} {s : Bool} {o j : X}

private def charge (P : Nat -> Arrays X -> Prop) (F : Vec X -> Arrays X)
    (m : Nat) (f : Vec X) := P (16*m) (-F f)

omit [DecidableEq X] in
private theorem budget (p : Budget P) (F : Vec X -> Arrays X)
    (add : forall f g, F (f+g) = F f + F g) : Budget (charge P F) := by
  have zero := add 0 0
  rw [add_zero, eq_comm, add_eq_left] at zero
  constructor
  . simpa only [charge, zero, neg_zero, mul_zero] using p.zero
  . intro i j f g a b
    simpa only [charge, add, neg_add, mul_add] using p.add a b
  . intro i j f h a
    exact p.mono (Nat.mul_le_mul_left _ h) a

omit [DecidableEq X] in
private theorem both (p : Budget P) (F : Vec X -> Arrays X) (f : Vec X)
    (neg : F (-f) = -F f) {i : Nat} (hi : i <= 16) (h : Both P i (F f)) :
    Both (charge P F) 1 f := by
  unfold Both charge
  rw [neg,neg_neg]
  exact And.intro (p.mono hi h.2) (p.mono hi h.1)

private def put (s : Bool) (j : X) (f : Vec X) := side s (mark j f)

private theorem put_add (s : Bool) (j : X) (f g : Vec X) :
    put s j (f+g) = put s j f + put s j g := by
  funext t i
  by_cases e : s = t <;> by_cases d : j = i <;> simp [put,side,mark,e,d]

private theorem put_neg (s : Bool) (j : X) (f : Vec X) : put s j (-f) = -put s j f := by
  funext t i
  by_cases e : s = t <;> by_cases d : j = i <;> simp [put,side,mark,e,d]

private def move (s : Bool) (j o : X) (f : Vec X) := put s j f - put s o f

private theorem move_add (s : Bool) (j o : X) (f g : Vec X) :
    move s j o (f+g) = move s j o f + move s j o g := by
  simp only [move, put_add]
  abel

private theorem move_neg (s : Bool) (j o : X) (f : Vec X) :
    move s j o (-f) = -move s j o f := by
  simp only [move, put_neg]
  abel

variable [Fintype X]

theorem shift_all (rec : Rectangles C) (hk : 3 <= k) (room : k + 3 <= Fintype.card X)
    (p : Moves k P) (o : X) (s : Bool) (f : Table X) (h : Cleared k N f) :
    P (16*(C*k^2*(N + k*N*4))) (-(side s f - put s o (univ.sum f))) := by
  have each (j : X) : P (16*(C*k^2*mass (f j))) (-move s j o (f j)) := by
    refine rec hk room _ (budget p.toBudget _ (move_add s j o)) ?_ _ (h.pure j) (h.deg0 j)
    intro U a x b y card fresh
    apply both p.toBudget _ _ (move_neg s j o _) (show 13 <= 16 by decide)
    by_cases eq : j = o
    . subst j
      simp only [move, sub_self, Both, neg_zero, and_self]
      exact p.mono (Nat.zero_le _) p.zero
    have t := p.shift s U a x b y j o card fresh eq
    have same (v : Vec X) : move s j o v = side s (mark j v - mark o v) := by
      funext u
      by_cases e : s = u <;> simp [move,put,side,e]
    rw [same]
    exact t
  have sum : (univ.sum fun j => move s j o (f j)) = side s f - put s o (univ.sum f) := by
    funext t i
    by_cases e : s = t
    . by_cases d : o = i <;> simp [move,put,side,mark,e,d, Finset.sum_apply, sum_sub_distrib]
    . simp [move,put,side,e,Finset.sum_apply]
  rw [<- sum, <- sum_neg_distrib]
  apply p.mono (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (C*k^2) h.small))
  simp only [size, mul_sum]
  exact Exchange.combine p.toBudget _ _ _ (fun j _ => each j)

theorem last_marker (dbl : Doubles C) (hk : 3 <= k) (room : k + 3 <= Fintype.card X)
    (p : Moves k P) (o : X) (s : Bool) (f : Table X) (h : Cleared k N f) :
    P (16*(C*k^3*N)) (-put s o (univ.sum f)) := by
  apply p.mono (Nat.mul_le_mul_left 16 (Nat.mul_le_mul_left (C*k^3) h.base))
  refine dbl hk room _ (budget p.toBudget _ (put_add s o)) ?_ ?_ _
    (pure_sum _ _ h.pure) h.points h.pairs
  . intro U a x b y card fresh
    exact both p.toBudget _ _ (put_neg s o _) le_rfl (p.twice s U a x b y o card fresh)
  . intro V a x b y c z card fresh
    exact both p.toBudget _ _ (put_neg s o _) (by decide : 13 <= 16)
      (p.triple s V a x b y c z o card fresh)

theorem cancel_side (rec : Rectangles C) (dbl : Doubles C) (hk : 3 <= k)
    (room : k + 3 <= Fintype.card X) (p : Moves k P) (o : X)
    (s : Bool) (f : Table X) (h : Cleared k N f) :
    P (96*C*k^3*N) (-side s f) := by
  have small : N + k*N*4 <= 5*k*N := by
    have := Nat.le_mul_of_pos_left N (show 0 < k by omega)
    nlinarith
  have bound : 16*(C*k^2*(N + k*N*4)) + 16*(C*k^3*N) <= 96*C*k^3*N := by
    calc
      _ <= 16*(C*k^2*(5*k*N)) + 16*(C*k^3*N) := by gcongr
      _ = _ := by ring
  have t := p.add (shift_all rec hk room p o s f h) (last_marker dbl hk room p o s f h)
  rw [<- neg_add, sub_add_cancel] at t
  exact p.mono bound t

theorem cancel (rec : Rectangles C) (dbl : Doubles C) (hk : 3 <= k)
    (room : k + 3 <= Fintype.card X) (p : Moves k P) {f : Arrays X} (h : Good k N f) :
    P ((3 + 192*C)*k^3*N) (-f) := by
  let o := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card X))
  cases clear hk room p h o with | intro g t =>
  have each (s : Bool) := cancel_side rec dbl hk room p o s _ (t.2 s)
  have a := p.add t.1 (p.add (each false) (each true))
  have eq : side false (f false - g false) + side true (f true - g true) = f-g := by
    funext s
    cases s <;> simp [side]
  rw [<- neg_add, <- neg_add, eq, add_sub_cancel] at a
  apply p.mono _ a
  calc
    _ <= 3*(k^3*N) + (96*C*k^3*N + 96*C*k^3*N) := by
      gcongr
      exact Nat.le_self_pow (by decide : 3 <> 0) k
    _ = _ := by ring

end Mixed

def copies (C : Nat) := 8*(3+192*C)

theorem ordinary_rows {q k d L C : Nat} (rec : Rectangles C) (dbl : Doubles C)
    (hk : 3 <= k) (room : k+3 <= L) {P : Nat -> Arrays (Fin L) -> Prop} (p : Moves k P)
    (f : Fin q -> Arrays (Fin L)) (h : forall i, Good k (8*d*L) (f i)) :
    forall i, P (copies C*d*L^4) ((-f) i) := by
  intro i
  apply p.mono _ (Mixed.cancel rec dbl hk (by simp; omega) p (h i))
  calc
    _ <= (3+192*C)*L^3*(8*d*L) := by gcongr; omega
    _ = _ := by unfold copies; ring

end Young.Eight.Rows
