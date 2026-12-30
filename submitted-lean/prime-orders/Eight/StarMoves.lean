import Eight.StarValues

noncomputable section

/- Young 2612.10047, Section 6.4. Extend the prescribed labels to a permutation. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {X : Type} [DecidableEq X]

theorem extend_names {U V : Finset X} {l r : List X} (card : U.card = V.card)
    (len : l.length = r.length) (hl : Fresh U l) (hr : Fresh V r) :
    Exists fun e : Equiv.Perm X => U.image e = V /\ l.map e = r := by
  induction l generalizing r with
  | nil =>
    have eq : r = [] := List.length_eq_zero_iff.mp len.symm
    cases Equiv.Perm.exists_map_finset_eq U V card with | intro e h =>
    exact Exists.intro e (And.intro (by simpa [map_eq_image] using h) (by simp [eq]))
  | cons a l ih =>
    cases r with
    | nil => simp at len
    | cons b r =>
      have sl := List.nodup_cons.mp hl.1
      have sr := List.nodup_cons.mp hr.1
      have nt := hl.2 a (by simp)
      have nb := hr.2 b (by simp)
      cases ih (r := r) (by simpa using len)
        (And.intro sl.2 (fun x hx => hl.2 x (List.mem_cons_of_mem _ hx)))
        (And.intro sr.2 (fun x hx => hr.2 x (List.mem_cons_of_mem _ hx))) with
      | intro e eq =>
        have na : Not (e a in' V) := by
          rw [<- eq.1]
          simpa [e.injective.eq_iff] using nt
        have nla : Not (e a in' r) := by
          rw [<- eq.2]
          simpa [e.injective.eq_iff] using sl.1
        let p := Equiv.swap (e a) b
        refine Exists.intro (e.trans p) (And.intro ?_ ?_)
        . change U.image (Function.comp p e) = V
          rw [<- image_image, eq.1]
          refine Eq.trans (image_congr (g := id) ?_) image_id
          intro x hx
          exact Equiv.swap_apply_of_ne_of_ne (fun h => na (by rw [<- h]; exact hx)) (fun h => nb (by rw [<- h]; exact hx))
        . change (a :: l).map (Function.comp p e) = b :: r
          rw [<- List.map_map, List.map_cons, eq.2, List.map_cons, show p (e a) = b from Equiv.swap_apply_left _ _]
          congr 1
          refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
          intro x hx
          exact Equiv.swap_apply_of_ne_of_ne (fun h => nla (by rw [<- h]; exact hx)) (fun h => sr.1 (by rw [<- h]; exact hx))

theorem two_names {a b x y : X} (h : Ne a b) (k : Ne x y) :
    Exists fun e : Equiv.Perm X => e a = x /\ e b = y := by
  cases extend_names (U := {}) (V := {}) (l := [a,b]) (r := [x,y]) rfl rfl
    (by simp [Fresh, h]) (by simp [Fresh, k]) with | intro e he =>
  exact Exists.intro e (by simpa using he.2)

end Young.Eight.Rows.StarGraph

/- Young 2612.10047, Section 6.4. Separate the chosen labels from the unchanged leaves. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I}

open Board
variable [DecidableEq I] (G)

theorem one_card {i j : I} (h : j in' G.N i) :
    ((G.oneRest i j).image G.off).card + 1 = k := by
  rw [oneRest, card_image_of_injOn (G.inj i |>.mono (erase_subset _ _)),
    card_erase_add_one h, G.card]

theorem two_card : ((G.twoRest G.p).image G.off).card + 2 = k := by
  have sub : Set.Subset (G.twoRest G.p : Set I) (G.N G.p) :=
    fun _ h => (mem_erase.mp (mem_erase.mp h).2).2
  have ha := G.ends.1
  have hb : G.b in' G.oneRest G.p G.a := mem_erase.mpr (And.intro (Ne.symm G.ab) G.ends.2)
  rw [card_image_of_injOn ((G.inj G.p).mono sub), twoRest, <- Nat.add_assoc _ 1 1,
    card_erase_add_one hb, oneRest, card_erase_add_one ha, G.card]

theorem three_card : (G.threeRest.image G.off).card + 3 = k := by
  have sub : Set.Subset (G.threeRest : Set I) (G.N G.p) :=
    fun _ h => (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).2
  have hb : G.b in' G.oneRest G.p G.a := mem_erase.mpr (And.intro (Ne.symm G.ab) G.ends.2)
  rw [card_image_of_injOn ((G.inj G.p).mono sub), threeRest, <- Nat.add_assoc _ 1 2,
    card_erase_add_one G.third_mem, twoRest, <- Nat.add_assoc _ 1 1, card_erase_add_one hb,
    oneRest, card_erase_add_one G.ends.1, G.card]

variable [NeZero L]

theorem Board.edge_fresh {G : StarGraph L k I} (B : Board G) {i : I} {u : Key}
    (h : B.pt u in' G.N i) :
    Fresh ((G.oneRest i (B.pt u)).image G.off) [B.lo u, B.hi u] := by
  refine And.intro (by simp [B.lo_hi]) ?_
  intro a ha hm
  cases mem_image.mp hm with | intro j hj =>
  have q := mem_erase.mp hj.1
  have other := B.other h q.2 q.1 (Or.inl (rfl : (0 : Fin L) = 0))
  rw [orig, add_zero, hj.2] at other
  simp [other.1, other.2] at ha

variable (room : 100*k <= L) (s : Bool)
local notation "P" => G.board s room

omit [DecidableEq I] [NeZero L] in
theorem distant (i : I) (h : i in' G.N G.p) (u : Key) : Ne (G.off i) ((P).hi u) := by
  have := G.low i h
  have := (P).far u
  omega

omit [NeZero L] in
theorem pair_fresh :
    Fresh ((G.twoRest G.p).image G.off)
      [G.off G.a,(P).hi .left,G.off G.b,(P).hi .right] := by
  have a := G.distant room s _ G.ends.1
  have b := G.distant room s _ G.ends.2
  have ab := mt (G.inj _ G.ends.1 G.ends.2) G.ab
  refine And.intro (by simp [a, b, Ne.symm (b .left), ab, (P).separate.eq_iff]) ?_
  intro x hx hm
  cases mem_image.mp hm with | intro j hj =>
  have jb := mem_erase.mp hj.1
  have ja := mem_erase.mp jb.2
  have da := mt (G.inj _ ja.2 G.ends.1) ja.1
  have db := mt (G.inj _ ja.2 G.ends.2) jb.1
  rw [<- hj.2] at hx
  simp [da, db, G.distant room s j ja.2] at hx

omit [NeZero L] in
theorem triple_fresh :
    Fresh (G.threeRest.image G.off)
      [G.off G.a,(P).hi .left,G.off G.b,(P).hi .right,G.off G.c,(P).hi .middle] := by
  have a := G.distant room s _ G.ends.1
  have b := G.distant room s _ G.ends.2
  have c := G.distant room s _ G.middle
  have ab := mt (G.inj _ G.ends.1 G.ends.2) G.ab
  have ac := mt (G.inj _ G.ends.1 G.middle) G.ac
  have bc := mt (G.inj _ G.ends.2 G.middle) G.bc
  refine And.intro (by simp [a, b, c, Ne.symm (b .left), Ne.symm (c .left),
    Ne.symm (c .right), ab, ac, bc, (P).separate.eq_iff]) ?_
  intro x hx hm
  cases mem_image.mp hm with | intro j hj =>
  have jc := mem_erase.mp hj.1
  have jb := mem_erase.mp jc.2
  have ja := mem_erase.mp jb.2
  have da := mt (G.inj _ ja.2 G.ends.1) ja.1
  have db := mt (G.inj _ ja.2 G.ends.2) jb.1
  have dc := mt (G.inj _ ja.2 G.middle) jc.1
  rw [<- hj.2] at hx
  simp [da, db, dc, G.distant room s j ja.2] at hx

end Young.Eight.Rows.StarGraph

/- Young 2612.10047, Section 6.4. Realize the generators on either side. -/
namespace Young.Eight.Rows.StarGraph
open Finset
open scoped Classical
local notation:50 x:51 " in' " s:51 => Membership.mem s x

variable {L k : Nat} {I : Type} {G : StarGraph L k I}

open Board
variable [DecidableEq I] (G) [NeZero L] [Fintype I]
  (room : 100*k <= L) (s : Bool)
local notation "P" => G.board s room

def joinNames (s : Bool) (e f : Equiv.Perm (Fin L)) : Names L :=
  fun t => if s = t then e else f

omit [NeZero L] in
@[simp] theorem here (e f : Equiv.Perm (Fin L)) : joinNames s e f s = e :=
  ite_eq_left rfl

omit [NeZero L] in
@[simp] theorem there (e f : Equiv.Perm (Fin L)) : joinNames s e f (!s) = f := by
  simp [joinNames]

omit [Fintype I] [NeZero L] in
theorem rename_pair {U : Finset (Fin L)} {a x b y} (card : U.card + 2 = k)
    (fresh : Fresh U [a,x,b,y]) :
    Exists fun e => forall f, G.delta room s (joinNames s e f) = rect U a x b y := by
  cases extend_names (Nat.add_right_cancel (G.two_card.trans card.symm))
    (by rfl) (G.pair_fresh room s) fresh with | intro e he =>
  have h := he.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  refine Exists.intro e (fun f => ?_)
  rw [delta, panel, here, he.1, h.1, h.2.1, h.2.2.1, h.2.2.2]

include room in
theorem edge {U V : Finset (Fin L)} {a x b y}
    (cu : U.card + 1 = k) (cv : V.card + 1 = k)
    (fu : Fresh U [a,x]) (fv : Fresh V [b,y]) :
    Both G.Copies 3 (fun t => if t then joint V b y a x else joint U a x b y) := by
  let T := G.board false room
  have hp : G.p in' G.N G.a := (G.symm G.p G.a).mp G.ends.1
  have h1 : Fresh ((G.oneRest G.p G.a).image G.off) [G.off G.a,T.hi .left] :=
    T.edge_fresh (u := .left) G.ends.1
  have h2 : Fresh ((G.oneRest G.a G.p).image G.off) [G.off G.p,T.hi .centre] :=
    T.edge_fresh (u := .centre) hp
  cases extend_names (Nat.add_right_cancel ((G.one_card G.ends.1).trans cu.symm))
    (by rfl) h1 fu with | intro e he =>
  cases extend_names (Nat.add_right_cancel ((G.one_card hp).trans cv.symm))
    (by rfl) h2 fv with | intro f hf =>
  have u := he.2
  have v := hf.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at u v
  let names := joinNames false e f
  have h := T.two names .left .centre
  convert h using 1
  funext t
  cases t
  . symm
    refine Eq.trans (G.edge_first room false names) ?_
    rw [show names false = e from rfl, show names (!false) = f from rfl, he.1, u.1, u.2, v.1, v.2]
    rfl
  . symm
    refine Eq.trans (G.edge_second room false names) ?_
    rw [show names false = e from rfl, show names (!false) = f from rfl, hf.1, u.1, u.2, v.1, v.2]
    rfl

include room in
theorem shift {U : Finset (Fin L)} {a x b y j l}
    (card : U.card + 2 = k) (fresh : Fresh U [a,x,b,y]) (ne : Ne j l) :
    Both G.Copies 13 (side s (mark j (rect U a x b y) - mark l (rect U a x b y))) := by
  cases G.rename_pair room s card fresh with | intro e he =>
  have nh : Ne (G.off G.p) ((P).hi .centre) := (P).lo_hi .centre .centre
  cases two_names nh ne with | intro f hf =>
  have h := (P).three (joinNames s e f) .left .right .centre
  rw [G.shift_value, he, there, hf.1, hf.2] at h
  exact h

include room in
theorem twice {U : Finset (Fin L)} {a x b y} (j : Fin L)
    (card : U.card + 2 = k) (fresh : Fresh U [a,x,b,y]) :
    Both G.Copies 16 (side s (mark j (rect U a x b y + rect U a x b y))) := by
  cases G.rename_pair room s card fresh with | intro e he =>
  let f := Equiv.swap (G.off G.p) j
  have hf : f (G.off G.p) = j := Equiv.swap_apply_left _ _
  have ne : Ne j (f (G.off G.q)) := fun q => G.diff (f.injective (hf.trans q))
  have h := (P).two (joinNames s e f) .left .right
  rw [G.two_marks, he, there, hf] at h
  have a1 := G.shift room s card fresh ne
  let F := fun i => side s (mark i (rect U a x b y))
  have plus : Both G.Copies 3 (F j + F (f (G.off G.q))) := by
    convert h using 1
    funext t
    by_cases eq : s = t <;> simp [F, side, eq]
  have sub : Both G.Copies 13 (F j - F (f (G.off G.q))) := by
    convert a1 using 1
    funext t
    by_cases eq : s = t <;> simp [F, side, eq]
  convert doubleRectangle Copies.add plus sub using 1
  funext t
  by_cases eq : s = t <;> simp [F, side, eq, mark_add]

include room in
theorem triple {V : Finset (Fin L)} {a x b y c z} (j : Fin L)
    (card : V.card + 3 = k) (fresh : Fresh V [a,x,b,y,c,z]) :
    Both G.Copies 13 (side s (mark j (third V a x b y c z))) := by
  cases extend_names (Nat.add_right_cancel (G.three_card.trans card.symm))
    (by rfl) (G.triple_fresh room s) fresh with | intro e he =>
  have u := he.2
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at u
  have h := (P).three (joinNames s e (Equiv.swap (G.off G.p) j)) .left .right .middle
  rw [G.triple_value, here, there, Equiv.swap_apply_left, he.1, u.1, u.2.1,
    u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2] at h
  exact h

include room in
theorem moves : Moves k G.Copies where
  toBudget := (G.board false room).budget
  edge := fun _ _ _ _ _ _ => G.edge room
  shift := fun t _ _ _ _ _ _ _ => G.shift room t
  twice := fun t _ _ _ _ _ j => G.twice room t j
  triple := fun t _ _ _ _ _ _ _ j => G.triple room t j

end Young.Eight.Rows.StarGraph

namespace Young.Eight.Rows
open scoped Classical

theorem stars_of_packet (pack : StarPacket) : Stars := by
  intro x k n e u Q w hk pk dim first hw odd A B' conf
  have room := dim.room
  let _ : NeZero (D k*e) := NeZero.mk (by omega)
  cases pack hk pk dim first hw odd conf with | intro b hb =>
  cases hb.2 with | intro I h =>
  cases h with | intro inst h =>
  cases h with | intro G single =>
  refine Exists.intro b (And.intro hb.1 (Exists.intro G.Copies (And.intro (G.moves room) ?_)))
  intro s f h
  rw [mul_right_comm (16*b)]
  exact StarGraph.copies_supply single s f h

end Young.Eight.Rows
