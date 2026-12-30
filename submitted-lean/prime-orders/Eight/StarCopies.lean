import Eight.StarSwitch
import Eight.RowSupply

noncomputable section

/- Young 2612.10047, Sections 5.1 and 6.3. A swap reverses the difference at every affected star. -/
namespace Young.Eight.Rows.StarGraph.Board
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I} (B : Board G)

variable [NeZero L]

def sees (t : Bool) (i : I) (u : Key) : Prop :=
  if B.leg u = t then B.pt u in' G.N i else B.pt u = i

def hit (t : Bool) (i : I) (z : Fin L) (u : Key) : Prop :=
  B.sees t i u /\ (z = 0 \/ z = B.pos u)

def flip (e : Names L) (u : Key) : Names L := fun s =>
  if B.leg u = s then (Equiv.swap (B.lo u) (B.hi u)).trans (e s) else e s

def row (e : Names L) (t : Bool) (i : I) (z : Fin L) (m : Mask) : Table (Fin L) :=
  mark (e (!t) (B.lab m (!t) i z)) (basis ((G.N i).image fun j => e t (B.lab m t j z)))

theorem away (m : Mask) {u : Key} {s : Bool} {i : I} {z : Fin L}
    (h : Not (B.slot s i u /\ (z = 0 \/ z = B.pos u))) :
    B.lab (turn u m) s i z = B.lab m s i z := by
  by_cases hs : B.slot s i u
  case neg => exact B.untouched m hs _
  have hv : Ne (G.orig i z) (B.lo u) /\ Ne (G.orig i z) (B.hi u) := by
    rw [orig, <- hs.2]
    change Ne (B.lo u + z) (B.lo u) /\ Ne (B.lo u + z) (B.hi u)
    refine And.intro (fun eq => h (And.intro hs (.inl (add_eq_left.mp eq)))) ?_
    intro eq
    exact h (And.intro hs (.inr (by rw [pos, <- eq]; abel)))
  rw [B.at_slot hs, B.at_slot hs m, Equiv.swap_apply_of_ne_of_ne hv.1 hv.2, ite_self, ite_self]

theorem row_miss (e : Names L) {u : Key} {t : Bool} {i : I} {z : Fin L}
    (h : Not (B.hit t i z u)) (m : Mask) :
    B.row e t i z (turn u m) = B.row e t i z m := by
  have a : B.lab (turn u m) (!t) i z = B.lab m (!t) i z := by
    apply B.away
    intro w
    exact h (And.intro (by simp [sees, w.1.1, w.1.2]) w.2)
  unfold row
  rw [a]
  congr 2
  apply image_congr
  intro j hj
  apply congrArg
  apply B.away
  intro w
  exact h (And.intro (by simp [sees, w.1.1, w.1.2]; exact hj) w.2)

theorem row_hit (e : Names L) {u : Key} {t : Bool} {i : I} {z : Fin L}
    (h : B.hit t i z u) (m : Mask) :
    B.row (B.flip e u) t i z m = B.row e t i z (turn u m) := by
  have a : B.flip e u (!t) (B.lab m (!t) i z) = e (!t) (B.lab (turn u m) (!t) i z) := by
    by_cases hs : B.leg u = !t
    . have hi : B.pt u = i := by simpa [sees, hs] using h.1
      simp [flip, hs, B.touched m (s := !t) (i := i) (u := u) (And.intro hs hi)]
    . rw [B.untouched m (fun w => hs w.1)]
      simp [flip, hs]
  unfold row
  rw [a]
  congr 2
  apply image_congr
  intro j hj
  dsimp only
  by_cases hs : B.leg u = t
  case neg =>
    rw [B.untouched m (fun w => hs w.1)]
    simp [flip, hs]
  have hp : B.pt u in' G.N i := by simpa [sees, hs] using h.1
  by_cases he : B.pt u = j
  . simp [flip, hs, B.touched m (s := t) (i := j) (u := u) (And.intro hs he)]
  . have no := B.avoids m hs hp hj (Ne.symm he) h.2
    rw [B.untouched m (fun w => he w.2)]
    simp [flip, hs, Equiv.swap_apply_of_ne_of_ne no.1 no.2]

def step {V : Type} [AddCommGroup V] (u : Key) (f : Mask -> V) (m : Mask) : V :=
  f m - f (turn u m)

theorem row_flip (e : Names L) (u : Key) (t : Bool) (i : I) (z : Fin L) (m : Mask) :
    step u (B.row (B.flip e u) t i z) m = -step u (B.row e t i z) m := by
  by_cases h : B.hit t i z u
  . rw [step, step, B.row_hit e h, B.row_hit e h, turn_turn, neg_sub]
  . rw [step, step, B.row_miss _ h, B.row_miss _ h, sub_self, sub_self, neg_zero]

variable [Fintype I]

def total (e : Names L) (m : Mask) := G.counts (fun s i z => e s (B.lab m s i z))

omit [NeZero L] in
theorem total_eq (e : Names L) (m : Mask) (t : Bool) :
    B.total e m t = univ.sum fun i => univ.sum fun z => B.row e t i z m := rfl

theorem flip_step (e : Names L) (u : Key) (m : Mask) :
    step u (B.total (B.flip e u)) m = -step u (B.total e) m := by
  funext t
  simp only [step, Pi.sub_apply, total_eq, <- sum_sub_distrib, Pi.neg_apply, <- sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro z _
  exact B.row_flip e u t i z m

end Young.Eight.Rows.StarGraph.Board

/- Young 2612.10047, Sections 5.1 to 6.4. Combine copies with the same cost in every group. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical

variable {L k : Nat} {I : Type} [Fintype I] (G : StarGraph L k I)

def Copies : Nat -> Arrays (Fin L) -> Prop
  | 0, f => f = 0
  | n+1, f => Exists fun a => Exists fun b => Copies n a /\ G.Copy b /\ f = a + b

variable {G}

theorem Copies.single {a} (h : G.Copy a) : G.Copies 1 a :=
  Exists.intro 0 (Exists.intro a (And.intro rfl (And.intro h (zero_add a).symm)))

theorem Copies.add {n m : Nat} {a b} (ha : G.Copies n a) (hb : G.Copies m b) :
    G.Copies (n+m) (a+b) := by
  induction m generalizing b with
  | zero =>
    change b = 0 at hb
    simpa [hb] using ha
  | succ m ih =>
    rw [Copies] at hb
    cases hb with | intro c h =>
    cases h with | intro d h =>
    exact Exists.intro (a+c) (Exists.intro d (And.intro (ih h.1)
      (And.intro h.2.1 (by rw [h.2.2, add_assoc]))))

theorem copies_supply {q n r d v : Nat}
    (single : forall f : Fin q -> Arrays (Fin L),
      (forall i, G.Copy (f i)) -> Supply n r d f v)
    (s : Nat) (f : Fin q -> Arrays (Fin L)) (h : forall i, G.Copies s (f i)) :
    Supply n (r*s) (d*s) f v := by
  induction s generalizing f with
  | zero =>
    have eq : f = 0 := funext fun i => h i
    rw [eq, mul_zero, mul_zero]
    exact Supply.zero
  | succ s ih =>
    simp only [Copies] at h
    choose a b ha hb he using h
    have eq : f = a+b := funext he
    rw [eq, mul_add, mul_add, mul_one, mul_one]
    exact (ih a ha).add (single b hb)

namespace Board
variable [NeZero L] (B : Board G)

theorem copy (e : Names L) (m : Mask) :
    G.Copy (B.total e empty - B.total e m) := by
  refine Exists.intro e (Exists.intro (fun s i z => e s (B.lab m s i z))
    (And.intro (B.good e m) ?_))
  have eq : B.lab empty = fun _ i z => G.orig i z :=
    funext fun s => funext fun i => funext fun z => B.unchanged empty s i z (fun _ _ => rfl)
  unfold total
  rw [eq]

include B in
theorem budget : Budget G.Copies := by
  refine { zero := rfl, add := Copies.add, mono := ?_ }
  intro i j f ij h
  have z := B.copy (fun _ => Equiv.refl _) empty
  rw [sub_self] at z
  induction ij with
  | refl => exact h
  | step _ ih => simpa using ih.add (Copies.single z)

theorem one (e : Names L) (a : Key) : Both G.Copies 1 (step a (B.total e) empty) := by
  refine And.intro (Copies.single (B.copy e _)) ?_
  rw [<- B.flip_step]
  exact Copies.single (B.copy _ _)

theorem two_neg (e : Names L) (a b : Key) :
    G.Copies 3 (-step b (step a (B.total e)) empty) := by
  have h := ((Copies.single (B.copy e (turn a (turn b empty)))).add (B.one e a).2).add (B.one e b).2
  convert h using 1
  unfold step
  abel

theorem two (e : Names L) (a b : Key) :
    Both G.Copies 3 (step b (step a (B.total e)) empty) := by
  have h := B.two_neg (B.flip e a) a b
  rw [step, B.flip_step, B.flip_step, neg_sub_neg, neg_sub] at h
  exact And.intro h (B.two_neg e a b)

theorem three_pos (e : Names L) (a b c : Key) :
    G.Copies 13 (step c (step b (step a (B.total e))) empty) := by
  have h := Copies.single (B.copy e (turn a (turn b (turn c empty))))
  have h1 := ((h.add (B.one e a).2).add (B.one e b).2).add (B.one e c).2
  have h2 := ((h1.add (B.two e a b).1).add (B.two e a c).1).add (B.two e b c).1
  convert h2 using 1
  unfold step
  abel

theorem three (e : Names L) (a b c : Key) :
    Both G.Copies 13 (step c (step b (step a (B.total e))) empty) := by
  have h := B.three_pos (B.flip e a) a b c
  have fl : step a (B.total (B.flip e a)) = -step a (B.total e) := funext (B.flip_step e a)
  rw [fl] at h
  refine And.intro (B.three_pos e a b c) ?_
  convert h using 1
  simp only [step, Pi.neg_apply]
  abel

end Board
end Young.Eight.Rows.StarGraph

/- Young 2612.10047, Sections 6.3 and 6.4. Two exchanges can meet only at position zero. -/
namespace Young.Eight.Rows.StarGraph.Board
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I} (B : Board G)

theorem turn_comm (u v : Key) (m : Mask) : turn u (turn v m) = turn v (turn u m) := by
  funext x
  unfold turn
  split_ifs <;> rfl

variable [NeZero L]

theorem missed (e : Names L) {u v : Key} {t : Bool} {i : I} {z : Fin L}
    (h : Not (B.hit t i z u /\ B.hit t i z v)) (m : Mask) :
    step v (step u (B.row e t i z)) m = 0 := by
  by_cases hu : B.hit t i z u
  . have hv : Not (B.hit t i z v) := fun hv => h (And.intro hu hv)
    simp only [step, turn_comm u v, B.row_miss e hv, sub_self]
  . simp only [step, B.row_miss e hu, sub_self]

variable [Fintype I]

theorem localize (e : Names L) (m : Mask) (t : Bool) {u v : Key} (ne : Ne u v)
    (J : Finset I) (active : forall i, B.sees t i u -> B.sees t i v -> i in' J) :
    step v (step u (B.total e)) m t =
      J.sum fun i => step v (step u (B.row e t i 0)) m := by
  have eq : step v (step u (B.total e)) m t =
      univ.sum fun i => univ.sum fun z => step v (step u (B.row e t i z)) m := by
    simp only [step, Pi.sub_apply, total_eq, sum_sub_distrib]
  rw [eq]
  have same (i : I) : (univ.sum fun z => step v (step u (B.row e t i z)) m) =
      step v (step u (B.row e t i 0)) m := by
    apply sum_eq_single 0
    . intro z _ nz
      apply B.missed
      intro h
      exact ne (B.spaced u v ((h.1.2.resolve_left nz).symm.trans (h.2.2.resolve_left nz)))
    . simp
  simp_rw [same]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact B.missed e (fun h => hi (active i h.1.1 h.2.1)) m

end Young.Eight.Rows.StarGraph.Board
