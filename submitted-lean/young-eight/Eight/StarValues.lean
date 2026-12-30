import Eight.StarCopies

noncomputable section

/- Young 2612.10047, Section 6.4. Compute the changes in a single row. -/
namespace Young.Eight.Rows.StarGraph.Board
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I} (B : Board G)

theorem mark_sub {X : Type} [DecidableEq X] (a : X) (f g : Vec X) :
    mark a f - mark a g = mark a (f-g) := by
  funext j
  by_cases eq : a = j <;> simp [mark, eq]

theorem mark_add {X : Type} [DecidableEq X] (a : X) (f g : Vec X) :
    mark a f + mark a g = mark a (f+g) := by
  funext j
  by_cases eq : a = j <;> simp [mark, eq]

variable [NeZero L]

def name (e : Names L) (s : Bool) (i : I) (m : Mask) := e s (B.lab m s i 0)
def leaves (e : Names L) (s : Bool) (T : Finset I) (m : Mask) :=
  T.image fun j => B.name e s j m

theorem name_empty (e : Names L) (s : Bool) (j : I) :
    B.name e s j empty = e s (G.off j) := by
  rw [name, B.unchanged empty s j 0 (fun _ _ => rfl), orig, add_zero]

theorem leaves_empty (e : Names L) (s : Bool) (T : Finset I) :
    B.leaves e s T empty = (T.image G.off).image (e s) := by
  simp only [leaves, name_empty, image_image, Function.comp_def]

theorem name_active (e : Names L) {s : Bool} {j : I} {u : Key}
    (h : B.slot s j u) (m : Mask) :
    B.name e s j m = e s (if m u then B.hi u else B.lo u) := by
  rw [name, B.at_slot h, orig, add_zero, <- h.2]
  change e s (if m u then Equiv.swap (B.lo u) (B.hi u) (B.lo u) else B.lo u) = _
  rw [Equiv.swap_apply_left]

theorem name_fixed (e : Names L) {s : Bool} {j : I} {u : Key}
    (h : Not (B.slot s j u)) (m : Mask) :
    B.name e s j (turn u m) = B.name e s j m := by
  rw [name, B.untouched m h, name]

theorem leaves_fixed (e : Names L) {s : Bool} {T : Finset I} {u : Key}
    (h : B.leg u = s -> Not (B.pt u in' T)) (m : Mask) :
    B.leaves e s T (turn u m) = B.leaves e s T m := by
  apply image_congr
  intro j hj
  exact B.name_fixed e (fun hs => h hs.1 (by rw [hs.2]; exact hj)) m

variable [DecidableEq I]

theorem leaves_insert (e : Names L) (s : Bool) (j : I) (T : Finset I) (m : Mask) :
    B.leaves e s (insert j T) m = insert (B.name e s j m) (B.leaves e s T m) := by
  rw [leaves, image_insert, leaves]

theorem leaf_step (e : Names L) {u : Key} {s : Bool} {i : I} {T : Finset I}
    (hs : B.leg u = s) (set : G.N i = insert (B.pt u) T) (away : Not (B.pt u in' T))
    {m : Mask} (bit : m u = false) :
    step u (B.row e s i 0) m =
      mark (B.name e (!s) i m) (basis (insert (e s (B.lo u)) (B.leaves e s T m)) -
        basis (insert (e s (B.hi u)) (B.leaves e s T m))) := by
  have no : Not (B.slot (!s) i u) := by simp [slot, hs]
  have yes : B.slot s (B.pt u) u := And.intro hs rfl
  change mark (B.name e (!s) i m) (basis (B.leaves e s (G.N i) m)) -
    mark (B.name e (!s) i (turn u m)) (basis (B.leaves e s (G.N i) (turn u m))) = _
  rw [B.name_fixed e no, set, B.leaves_insert, B.leaves_insert e s _ _ (turn u m),
    B.leaves_fixed e (fun _ => away), B.name_active e yes, B.name_active e yes, mark_sub]
  simp [turn, bit]

theorem edge_step (e : Names L) {u v : Key} {s : Bool} {i : I} {T : Finset I}
    (hs : B.leg u = s) (hc : B.slot (!s) i v)
    (set : G.N i = insert (B.pt u) T) (away : Not (B.pt u in' T)) :
    step v (step u (B.row e s i 0)) empty =
      joint ((T.image G.off).image (e s)) (e s (B.lo u)) (e s (B.hi u))
        (e (!s) (B.lo v)) (e (!s) (B.hi v)) := by
  have ne : Ne u v := by intro eq; subst v; have := hc.1; simp [hs] at this
  have h : Ne (B.leg v) s := by simp [hc.1]
  rw [step, B.leaf_step e hs set away (m := empty) rfl,
    B.leaf_step e hs set away (m := turn v empty) (by simp [turn, ne, empty]),
    B.leaves_fixed e (fun e => (h e).elim), B.leaves_empty,
    B.name_active e hc, B.name_active e hc]
  simp [joint, turn, empty]

theorem pair_step (e : Names L) {u v : Key} {s : Bool} {i : I} {T : Finset I}
    (hs : B.leg u = s) (ht : B.leg v = s) (ne : Ne u v)
    (set : G.N i = insert (B.pt u) (insert (B.pt v) T))
    (ha : Not (B.pt u in' insert (B.pt v) T)) (hb : Not (B.pt v in' T))
    {m : Mask} (ba : m u = false) (bb : m v = false) :
    step v (step u (B.row e s i 0)) m =
      mark (B.name e (!s) i m) (rect (B.leaves e s T m)
        (e s (B.lo u)) (e s (B.hi u)) (e s (B.lo v)) (e s (B.hi v))) := by
  have no : Not (B.slot (!s) i v) := by simp [slot, ht]
  have yes : B.slot s (B.pt v) v := And.intro ht rfl
  rw [step, B.leaf_step e hs set ha ba,
    B.leaf_step e hs set ha (m := turn v m) (by simp [turn, ne, ba]),
    B.name_fixed e no, B.leaves_insert, B.leaves_insert e s _ _ (turn v m),
    B.leaves_fixed e (fun _ => hb), B.name_active e yes, B.name_active e yes, mark_sub]
  simp only [turn, bb, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, rect]
  congr 1
  abel

end Young.Eight.Rows.StarGraph.Board

/- Young 2612.10047, Section 6.4. Find the common centres. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I}

open Board
variable [DecidableEq I] (G)

def oneRest (i j : I) := (G.N i).erase j
def twoRest (i : I) := (G.oneRest i G.a).erase G.b
def threeRest := (G.twoRest G.p).erase G.c

theorem split_one {i j : I} (h : j in' G.N i) : G.N i = insert j (G.oneRest i j) :=
  (insert_erase h).symm

theorem split_two {i : I} (h : i = G.p \/ i = G.q) :
    G.N i = insert G.a (insert G.b (G.twoRest i)) := by
  have ha := (G.common i).mpr h
  have hb : G.b in' G.oneRest i G.a := mem_erase.mpr (And.intro (Ne.symm G.ab) ha.2)
  rw [twoRest, insert_erase hb, <- G.split_one ha.1]

theorem third_mem : G.c in' G.twoRest G.p :=
  mem_erase.mpr (And.intro (Ne.symm G.bc)
    (mem_erase.mpr (And.intro (Ne.symm G.ac) G.middle)))

theorem split_three : G.twoRest G.p = insert G.c G.threeRest := (insert_erase G.third_mem).symm

theorem sameRest : (G.twoRest G.p).image G.off = (G.twoRest G.q).image G.off := by
  have eq (i : I) (h : i = G.p \/ i = G.q) :
      (G.twoRest i).image G.off =
        (((G.N i).image G.off).erase (G.off G.a)).erase (G.off G.b) := by
    have ha := (G.common i).mpr h
    ext x
    simp only [mem_image, mem_erase, twoRest, oneRest]
    constructor
    . intro y
      cases y with | intro j y =>
      exact And.intro (fun e => y.1.1 (G.inj _ y.1.2.2 ha.2 (y.2.trans e)))
        (And.intro (fun e => y.1.2.1 (G.inj _ y.1.2.2 ha.1 (y.2.trans e)))
          (Exists.intro j (And.intro y.1.2.2 y.2)))
    . intro y
      cases y.2.2 with | intro j m =>
      refine Exists.intro j (And.intro (And.intro ?_ (And.intro ?_ m.1)) m.2)
      . intro e
        exact y.1 (m.2.symm.trans (congrArg _ e))
      . intro e
        exact y.2.1 (m.2.symm.trans (congrArg _ e))
  rw [eq _ (.inl rfl), eq G.q (.inr rfl), G.same]

variable [NeZero L] [Fintype I] (room : 100*k <= L) (s : Bool)
local notation "P" => G.board s room

theorem edge_first (e : Names L) :
    step .centre (step .left ((P).total e)) Board.empty s =
      joint (((G.oneRest G.p G.a).image G.off).image (e s))
        (e s (G.off G.a)) (e s ((P).hi .left))
        (e (!s) (G.off G.p)) (e (!s) ((P).hi .centre)) := by
  rw [(P).localize e _ _ (by decide : Ne Key.left Key.centre) {G.p} ?active, sum_singleton]
  case active =>
    intro i _ h
    simpa [Board.sees, board, flank, channel, eq_comm] using h
  exact (P).edge_step e (u := .left) (v := .centre) rfl (And.intro rfl rfl)
    (G.split_one G.ends.1) (notMem_erase _ _)

theorem edge_second (e : Names L) :
    step .centre (step .left ((P).total e)) Board.empty (!s) =
      joint (((G.oneRest G.a G.p).image G.off).image (e (!s)))
        (e (!s) (G.off G.p)) (e (!s) ((P).hi .centre))
        (e s (G.off G.a)) (e s ((P).hi .left)) := by
  rw [(P).localize e _ _ (by decide : Ne Key.left Key.centre) {G.a} ?active, sum_singleton]
  case active =>
    intro i h _
    simpa [Board.sees, board, flank, channel, eq_comm] using h
  have h := (P).edge_step e (s := !s) (u := .centre) (v := .left) rfl
    (i := G.a) (And.intro (by simp [board, flank]) rfl)
    (G.split_one ((G.symm G.p G.a).mp G.ends.1)) (notMem_erase _ _)
  rw [Bool.not_not] at h
  refine Eq.trans ?_ h
  simp only [step, turn_comm Key.centre Key.left]
  abel

theorem pair_first (e : Names L) (m : Mask) :
    step .right (step .left ((P).total e)) m s =
      step .right (step .left ((P).row e s G.p 0)) m +
      step .right (step .left ((P).row e s G.q 0)) m := by
  rw [(P).localize e _ _ (by decide : Ne Key.left Key.right) {G.p,G.q} ?active,
    sum_insert (by simpa using G.pq), sum_singleton]
  intro i a b
  simp only [Board.sees, board, flank, channel, ite_true] at a b
  simpa using (G.common i).mp (And.intro a b)

omit [DecidableEq I] in
theorem pair_other (e : Names L) (m : Mask) (t : Bool) (ne : Ne s t) :
    step .right (step .left ((P).total e)) m t = 0 := by
  rw [(P).localize e _ _ (by decide : Ne Key.left Key.right) {} ?active, sum_empty]
  intro i a b
  simp [Board.sees, board, flank, channel, ne] at a b
  exact (G.ab (a.trans b.symm)).elim

omit [Fintype I] in
theorem pair_at (e : Names L) {m : Mask} {i : I} (h : i = G.p \/ i = G.q)
    (ba : m .left = false) (bb : m .right = false) :
    step .right (step .left ((P).row e s i 0)) m =
    mark ((P).name e (!s) i m) (rect ((P).leaves e s (G.twoRest i) m)
      (e s (G.off G.a)) (e s ((P).hi .left))
      (e s (G.off G.b)) (e s ((P).hi .right))) := by
  refine (P).pair_step e (u := .left) (v := .right) rfl rfl (by decide)
    (G.split_two h) ?_ (notMem_erase _ _) ba bb
  simp [board, channel, G.ab, twoRest, oneRest]

end Young.Eight.Rows.StarGraph

/- Young 2612.10047, Section 6.4. Sum the rows and isolate the chosen centre. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I}

open Board
variable [DecidableEq I] (G) [NeZero L] [Fintype I]
  (room : 100*k <= L) (s : Bool)
local notation "P" => G.board s room

def panel (e : Names L) (T : Finset (Fin L)) :=
  rect T (e s (G.off G.a)) (e s ((P).hi .left))
    (e s (G.off G.b)) (e s ((P).hi .right))

def delta (e : Names L) :=
  G.panel room s e (((G.twoRest G.p).image G.off).image (e s))

theorem two_marks (e : Names L) :
    step .right (step .left ((P).total e)) Board.empty =
      side s (mark (e (!s) (G.off G.p)) (G.delta room s e) +
        mark (e (!s) (G.off G.q)) (G.delta room s e)) := by
  funext t
  by_cases eq : s = t
  case neg => rw [G.pair_other room s e _ _ eq, side, ite_eq_right eq]
  subst t
  rw [side, ite_eq_left rfl, G.pair_first, G.pair_at room s e (.inl rfl) rfl rfl,
    G.pair_at room s e (i := G.q) (.inr rfl) rfl rfl, Board.name_empty,
    Board.name_empty, Board.leaves_empty, Board.leaves_empty, <- G.sameRest]
  rfl

theorem select (e : Names L) {u : Key} (h : u = .centre \/ u = .middle) :
    step u (step .right (step .left ((P).total e))) Board.empty =
    side s (mark (e (!s) (G.off G.p)) (G.delta room s e) -
      mark ((P).name e (!s) G.p (turn u Board.empty))
        (G.panel room s e ((P).leaves e s (G.twoRest G.p) (turn u Board.empty)))) := by
  have ba : turn u Board.empty .left = false := by rcases h with h|h <;> rw [h] <;> rfl
  have bb : turn u Board.empty .right = false := by rcases h with h|h <;> rw [h] <;> rfl
  have nf : Not ((P).slot (!s) G.q u) := by
    rcases h with h | h <;> simp [h, slot, board, flank, channel, G.pq]
  have lf : (P).leg u = s -> Not ((P).pt u in' G.twoRest G.q) := by
    rcases h with h | h <;> simp [h, board, flank, channel, twoRest, oneRest, G.miss]
  funext t
  rw [step, Pi.sub_apply]
  by_cases eq : s = t
  case neg =>
    rw [G.pair_other room s e _ _ eq, G.pair_other room s e _ _ eq, sub_self, side, ite_eq_right eq]
  subst t
  rw [side, ite_eq_left rfl, G.pair_first, G.pair_first,
    G.pair_at room s e (.inl rfl) rfl rfl,
    G.pair_at room s e (i := G.q) (.inr rfl) rfl rfl,
    G.pair_at room s e (.inl rfl) ba bb,
    G.pair_at room s e (i := G.q) (.inr rfl) ba bb,
    (P).name_fixed e nf, (P).leaves_fixed e lf, add_sub_add_right_eq_sub,
    Board.name_empty, Board.leaves_empty]
  rfl

theorem shift_value (e : Names L) :
    step .centre (step .right (step .left ((P).total e))) Board.empty =
    side s (mark (e (!s) (G.off G.p)) (G.delta room s e) -
      mark (e (!s) ((P).hi .centre)) (G.delta room s e)) := by
  have hc : (P).slot (!s) G.p .centre := And.intro rfl rfl
  have hf : (P).leg .centre = s -> Not ((P).pt .centre in' G.twoRest G.p) := by
    simp [board, flank]
  rw [G.select room s e (.inl rfl), (P).name_active e hc, (P).leaves_fixed e hf, Board.leaves_empty]
  rfl

theorem triple_value (e : Names L) :
    step .middle (step .right (step .left ((P).total e))) Board.empty =
    side s (mark (e (!s) (G.off G.p))
      (third (((G.threeRest).image G.off).image (e s))
        (e s (G.off G.a)) (e s ((P).hi .left))
        (e s (G.off G.b)) (e s ((P).hi .right))
        (e s (G.off G.c)) (e s ((P).hi .middle)))) := by
  have nc : Not ((P).slot (!s) G.p .middle) := by simp [slot, board, flank]
  have yes : (P).slot s G.c .middle := And.intro rfl rfl
  have hf : (P).leg .middle = s -> Not ((P).pt .middle in' G.threeRest) := fun _ =>
    notMem_erase _ _
  rw [G.select room s e (.inr rfl), (P).name_fixed e nc, Board.name_empty, mark_sub,
    delta, G.split_three, image_insert, image_insert, (P).leaves_insert,
    (P).name_active e yes, (P).leaves_fixed e hf, Board.leaves_empty]
  rfl

end Young.Eight.Rows.StarGraph
