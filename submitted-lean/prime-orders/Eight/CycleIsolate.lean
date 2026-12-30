import Eight.CycleTransport

/- Young 2612.10047, Section 7.2. -/
noncomputable section
namespace Young.Eight.Rows.Cycles
open Finset
open scoped Classical

variable {X I : Type} [DecidableEq X] {U : Finset X} {a r b y c z : X}

theorem keep (h : Fresh U [a,r,b,y,c,z]) :
    Fresh (insert c U) [a,r,b,y] /\ Fresh (insert z U) [a,r,b,y] := by
  simp [Fresh] at h
  simp [Fresh]
  grind

variable [Fintype X] {A B C : Move I X} {i : I} {g : M I X}

theorem clear_map (p : Not (Membership.mem U a)) (q : Not (Membership.mem U r)) :
    relabel (Equiv.swap a r) (point (insert a U)) = point (insert r U) := by
  change push (Equiv.swap a r) _ = _
  rw [push_point, map_insert, swap_set p q, Equiv.coe_toEmbedding, Equiv.swap_apply_left]

theorem commute_map (p : Ne b a) (q : Ne b r)
    (u : Not (Membership.mem U a)) (v : Not (Membership.mem U r)) :
    relabel (Equiv.swap a r) (point (insert b (insert a U))) =
      point (insert b (insert r U)) := by
  change push (Equiv.swap a r) _ = _
  rw [push_point, map_insert, map_insert, swap_set u v, Equiv.coe_toEmbedding,
    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne p q]

theorem pair_row (ha : A.hit i) (hb : B.hit i)
    (h : Fresh U [A.a,A.r,B.a,B.r])
    (row : g i = point (insert A.a (insert B.a U))) :
    A.diff (B.diff g) i = antisym (rect U A.a A.r B.a B.r) := by
  have fa := h.2 A.a (by simp)
  have fr := h.2 A.r (by simp)
  have fb := h.2 B.a (by simp)
  have fy := h.2 B.r (by simp)
  have n := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  rw [A.on _ _ ha, B.on _ _ hb, row, commute_map n.1.2.1 n.1.2.2 fb fy]
  have sub (e : Equiv.Perm X) (f g : Counts X) :
      relabel e (f-g) = relabel e f - relabel e g := rfl
  rw [sub, clear_map (by simp [fa, n.1.2.2]) (by simp [fr,n.2.1.2]),
    clear_map (by simp [fa,n.1.2.1]) (by simp [fr,n.2.1.1])]
  simp only [rect, anti_add, anti_sub, as_point]
  abel

theorem triple_row (ha : A.hit i) (hb : B.hit i) (hc : C.hit i)
    (h : Fresh U [A.a,A.r,B.a,B.r,C.a,C.r])
    (row : g i = point (insert A.a (insert B.a (insert C.a U)))) :
    A.diff (B.diff (C.diff g)) i =
      -antisym (third U A.a A.r B.a B.r C.a C.r) := by
  have n := h.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n
  have ch : C.act g i = point (insert A.a (insert B.a (insert C.r U))) := by
    rw [Move.act, Move.perm, ite_eq_left hc, row]
    change push (Equiv.swap C.a C.r) _ = _
    rw [push_point, map_insert, map_insert, map_insert,
      swap_set (h.2 C.a (by simp)) (h.2 C.r (by simp))]
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (a:=C.a) (b:=C.r) (x:=A.a) (by grind) (by grind),
      Equiv.swap_apply_of_ne_of_ne (a:=C.a) (b:=C.r) (x:=B.a) (by grind) (by grind)]
  have zrow := pair_row ha hb (keep h).2 ch
  rw [C.act_eq, B.diff_add, A.diff_add, Pi.add_apply,
    pair_row ha hb (keep h).1 row] at zrow
  rw [eq_sub_of_add_eq zrow, third, anti_sub, neg_sub]

variable [Fintype I] [DecidableEq I] {n m : Nat} {F : Frame I X n}

structure Witness (F : Frame I X n) where
  A : Move I X
  B : Move I X
  C : Move I X
  V : Finset X
  d : X
  i : I
  j : I
  size : V.card + 3 = n
  fresh : Fresh V [A.a,A.r,B.a,B.r,C.a,C.r]
  other : Fresh V [A.a,A.r,B.a,B.r,C.a,d]
  sa : F.Safe A
  sb : F.Safe B
  sc : F.Safe C
  pair : forall t, A.hit t /\ B.hit t <-> t = i \/ t = j
  yes : C.hit i
  no : Not (C.hit j)
  first : F.rows i = point (insert A.a (insert B.a (insert C.a V)))
  second : F.rows j = point (insert A.a (insert B.a (insert d V)))

namespace Witness
variable (w : Witness F)

theorem miss {t : I} (hi : Ne t w.i) (hj : Ne t w.j) (g : M I X) :
    w.A.diff (w.B.diff g) t = 0 := by
  by_cases ha : w.A.hit t
  . exact w.A.vanishes _ t (w.B.off _ t fun hb =>
      ((w.pair t).mp (And.intro ha hb)).elim hi hj)
  . exact w.A.off _ t ha

theorem two :
    univ.sum (w.A.diff (w.B.diff F.rows)) =
      antisym (rect (insert w.C.a w.V) w.A.a w.A.r w.B.a w.B.r) +
      antisym (rect (insert w.d w.V) w.A.a w.A.r w.B.a w.B.r) := by
  have hi := (w.pair w.i).mpr (Or.inl rfl)
  have hj := (w.pair w.j).mpr (Or.inr rfl)
  rw [<- add_sum_erase _ _ (mem_univ w.i), sum_eq_single w.j]
  . rw [pair_row hi.1 hi.2 (keep w.fresh).1 w.first, pair_row hj.1 hj.2 (keep w.other).2 w.second]
  . intro t ht tj
    exact w.miss (mem_erase.mp ht).1 tj _
  . intro hn
    exact (hn (mem_erase.mpr (And.intro (fun e => w.no (e.symm.subst w.yes)) (mem_univ _)))).elim

theorem three :
    univ.sum (w.A.diff (w.B.diff (w.C.diff F.rows))) =
      -antisym (third w.V w.A.a w.A.r w.B.a w.B.r w.C.a w.C.r) := by
  have hi := (w.pair w.i).mpr (Or.inl rfl)
  rw [sum_eq_single w.i]
  . exact triple_row hi.1 hi.2 w.yes w.fresh w.first
  . intro t _ ti
    by_cases tj : t = w.j
    . subst t
      exact w.A.vanishes _ _ (w.B.vanishes _ _ (w.C.off _ _ w.no))
    . exact w.miss ti tj _
  . simp

variable {Y : Type} [DecidableEq Y] [Fintype Y]

include w in
theorem realize (cost : m = 4 * Fintype.card I) (card : Fintype.card X = Fintype.card Y) :
    (forall (U : Finset Y) a r b y, U.card + 2 = n -> Fresh U [a,r,b,y] ->
      Both (Units n m) 16 (antisym (rect U a r b y + rect U a r b y))) /\
    (forall (V : Finset Y) a r b y c z, V.card + 3 = n -> Fresh V [a,r,b,y,c,z] ->
      Both (Units n m) 13 (antisym (third V a r b y c z))) := by
  have costs := F.costs cost w.sa w.sb w.sc w.fresh.1
  rw [w.two, w.three] at costs
  have hsize := w.size
  have gamma := costs.2
  unfold Both at gamma
  rw [neg_neg] at gamma
  have thirdOk := And.symm gamma
  constructor
  . intro U a r b y hu fresh
    have delta := any_third rfl rfl w.fresh w.other thirdOk
    rw [third, anti_sub] at delta
    have twice := doubleRectangle Units.add costs.1 delta
    rw [<- anti_add] at twice
    exact any_double card (by rw [card_insert_of_notMem (w.fresh.2 w.C.a (by simp))]; omega)
      (keep w.fresh).1 fresh twice
  . intro V a r b y c z hv fresh
    exact any_third card (by omega) w.fresh fresh thirdOk

end Witness
end Young.Eight.Rows.Cycles
