import Eight.Corrections

/- Young 2612.10047, Section 5.1. The same argument works with
ordinary group counts and with the full defect in Section 7. -/
namespace Young.Eight
open scoped Classical

variable {V : Type} [AddCommGroup V] {copies : Nat -> V -> Prop}

def Both (copies : Nat -> V -> Prop) (cost : Nat) (v : V) : Prop :=
  copies cost v /\ copies cost (-v)

theorem oneMove {a : V} (one : copies 1 a) (flip : copies 1 a -> copies 1 (-a)) :
    Both copies 1 a := And.intro one (flip one)

theorem twoMoves {a b ab : V}
    (add : forall {i j x y}, copies i x -> copies j y -> copies (i+j) (x+y))
    (A : Both copies 1 a) (B : Both copies 1 b)
    (joint : copies 1 (ab + a + b)) (flip : copies 3 ab -> copies 3 (-ab)) :
    Both copies 3 ab := by
  have pos := add (add joint B.2) A.2
  rw [add_neg_cancel_right, add_neg_cancel_right] at pos
  exact And.intro pos (flip pos)

theorem threeMoves {a b c ab ac bc abc : V}
    (add : forall {i j x y}, copies i x -> copies j y -> copies (i+j) (x+y))
    (A : Both copies 1 a) (B : Both copies 1 b) (C : Both copies 1 c)
    (AB : Both copies 3 ab) (AC : Both copies 3 ac) (BC : Both copies 3 bc)
    (joint : copies 1 (abc + a + b + c + ab + ac + bc))
    (flip : copies 13 abc -> copies 13 (-abc)) : Both copies 13 abc := by
  have pos := add (add (add (add (add (add joint BC.2) AC.2) AB.2) C.2) B.2) A.2
  simp only [add_neg_cancel_right] at pos
  exact And.intro pos (flip pos)

theorem doubleRectangle {a b : V}
    (add : forall {i j x y}, copies i x -> copies j y -> copies (i+j) (x+y))
    (two : Both copies 3 (a+b)) (third : Both copies 13 (a-b)) :
    Both copies 16 (a+a) := by
  have eq : a+b+(a-b) = a+a := by abel
  have pos := add two.1 third.1
  have neg := add two.2 third.2
  rw [eq] at pos
  rw [<- neg_add, eq] at neg
  exact And.intro pos neg

variable {L : Type} [DecidableEq L] {n a : Nat} {F : Counts L}

def relabel (e : Equiv L L) (F : Counts L) : Counts L :=
  fun s => F (fun l => s (e l))

theorem Realizes.relabel (h : Realizes n a F) (e : Equiv L L) :
    Realizes n a (relabel e F) := by
  cases h with | intro f hf =>
  refine Exists.intro (fun i l => f i (e.symm l))
    (And.intro (hf.1.embed e.toEmbedding ?_) ?_)
  . intro i l
    constructor
    . intro h
      exact Exists.intro (e.symm l) (And.intro (e.apply_symm_apply l) h)
    . rintro h
      cases h with | intro j hj =>
      have eq : e j = l := hj.1
      rw [<- eq, e.symm_apply_apply]
      exact hj.2
  . rw [<- hf.2]
    have pred (p s : L -> Prop) :
        (fun l => p (e.symm l)) = s <-> p = (fun l => s (e l)) := by
      constructor
      . intro eq
        funext l
        simpa using congrFun eq (e l)
      . intro eq
        rw [eq]
        simp
    funext s
    unfold Young.Eight.relabel defect
    apply Finset.sum_congr rfl
    intro i _
    rw [pred (f i) s, pred (fun l => Not (f i l)) s]

def Units (n size : Nat) (i : Nat) (F : Counts L) : Prop :=
  Realizes n (size*i) F

theorem Units.add {i j : Nat} {G : Counts L} (x : Units n a i F) (y : Units n a j G) :
    Units n a (i+j) (F+G) := by
  unfold Units at *
  rw [mul_add]
  exact x.add y

theorem Units.flip {i : Nat} (e : Equiv L L) (neg : relabel e F = -F)
    (x : Units n a i F) : Units n a i (-F) := by
  rw [<- neg]
  exact Realizes.relabel x e

end Young.Eight
