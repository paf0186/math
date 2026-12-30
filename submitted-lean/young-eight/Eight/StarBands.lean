import Eight.StarIntervals

/- Young 2612.10047, Sections 6.1 to 6.3. -/
noncomputable section
namespace Young.Eight.Rows.Intervals
open Matrix OddPart Second Finset ButsonTowers.ShortIntervalPacket
open scoped Classical

variable {m v t l d L : Nat} [NeZero m] [NeZero t] [NeZero l] [NeZero d]
  {s : Certificate t v} {w : Certificate l v}
  (dv : Dvd.dvd d m) (hl : L = 2*d)

section
variable (ht : t+l = d)

include ht in
theorem apart (i j k : Ch m v) (a : Membership.mem (nbr s 0 i) j)
    (b : Membership.mem (nbr w t i) k) : off dv hl j <> off dv hl k := by
  have lm := small dv
  cases move s 0 (by omega : t <= m) a with | intro p hp =>
  cases move w t (by omega : l <= m) b with | intro q hq =>
  intro e
  have eq := (split_off dv hl e).1
  rw [hp,hq] at eq
  have := ZMod.val_lt p
  have := ZMod.val_lt q
  have := step_inj dv i (a:=0+p.val) (b:=t+q.val) (by omega) (by omega) eq
  omega

include ht in
theorem omit_self (w : Certificate l v) (i j : Ch m v) (b : Membership.mem (nbr w t i) j) :
    off dv hl i <> off dv hl j := by
  have lm := small dv
  cases move w t (by omega : l <= m) b with | intro q hq =>
  intro e
  have eq := (split_off dv hl e).1
  have z : pos i = step i 0 := by cases i <;> simp [pos, step]
  rw [z,hq] at eq
  have := ZMod.val_lt q
  have := NeZero.pos t
  have := step_inj dv i (a:=0) (b:=t+q.val) (by omega) (by omega) eq
  omega

include ht in
theorem complement (sc : forall j, twoColours (s.taps j)^T)
    (wc : forall j, twoColours (w.taps j)^T) (i : Ch m v) (z : Fin L) :
    Membership.mem ((nbr w t i).image (off dv hl)) z <->
      Not (Membership.mem ((nbr s 0 i).image (off dv hl)) z) := by
  let A := (nbr s 0 i).image (off dv hl)
  let B := (nbr w t i).image (off dv hl)
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x a b
    cases mem_image.mp a with | intro j hj =>
    cases mem_image.mp b with | intro k hk =>
    exact apart dv hl ht i j k hj.1 hk.1 (hj.2.trans hk.2.symm)
  have dm := small dv
  have cover : Max.max A B = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint dis, card_image_of_injOn (inj s 0 dv hl sc (by omega) i),
      card_image_of_injOn (inj w t dv hl wc ht.le i), size s _ (by omega),
      size w _ (by omega), Fintype.card_fin]
    omega
  have all : Membership.mem (Max.max A B) z := by rw [cover]; exact mem_univ _
  exact Iff.intro (fun b a => disjoint_left.mp dis a b)
    (fun h => (mem_union.mp all).resolve_left h)

end

def root (x : Axis v) : Ch m v := .inl (0,x)
def leaf (u : ZMod t) (x : Axis v) : Ch m v := .inr (u.val,x)

theorem at_root (le : t <= m) (x y : Axis v) (u : ZMod t) :
    Membership.mem (nbr s 0 (root (m:=m) x)) (leaf u y) <-> s.taps u y x <> 0 := by
  rw [mem]
  change Q s 0 m (0,x) (u.val,y) <> 0 <-> _
  have h := shifted_at s.taps (0 : ZMod m) le 0 x u y
  rw [zero_add, zero_add] at h
  simp only [Q, Matrix.map_apply, Nat.cast_zero, h, ne_eq, Rat.cast_eq_zero]

omit [NeZero m] in
theorem leaf_ne (le : t <= m) {x y : Axis v} {u w : ZMod t} (h : u.val <> w.val) :
    leaf (m:=m) u x <> leaf w y := by
  intro e
  exact h (cast_inj ((ZMod.val_lt u).trans_le le) ((ZMod.val_lt w).trans_le le)
    (congrArg Prod.fst (Sum.inr.inj e)))

theorem common (sp : Special s) (lm : 2*t < m) (i : Ch m v) :
    (Membership.mem (nbr s 0 i) (leaf (0 : ZMod t) sp.a) /\
      Membership.mem (nbr s 0 i) (leaf sp.last sp.b)) <->
      i = root sp.p \/ i = root sp.q := by
  have le : t <= m := by omega
  constructor
  . rintro h
    cases i with
    | inr i => exact ((mem _ _ _ _).mp h.1 rfl).elim
    | inl i =>
      cases i with | mk x d =>
      have ha := (mem _ _ _ _).mp h.1
      have hb := (mem _ _ _ _).mp h.2
      cases (edge s 0 le x _ d sp.a).mp ha with | intro p hp =>
      cases (edge s 0 le x _ d sp.b).mp hb with | intro q hq =>
      have e : (0 : ZMod m) = x+p.val := by simpa only [ZMod.val_zero, zero_add,
        Nat.cast_zero] using hp.1
      have f : (sp.last.val : ZMod m) = x+q.val := by rw [<- zero_add q.val]; exact hq.1
      have g : ((sp.last.val+p.val : Nat) : ZMod m) = q.val := by
        rw [Nat.cast_add, f, add_right_comm, <- e, zero_add]
      have := sp.far
      have := ZMod.val_lt p
      have := ZMod.val_lt q
      have eq := cast_inj (by omega : sp.last.val+p.val < m) (by omega : q.val < m) g
      have zp := (ZMod.val_eq_zero p).mp (by omega)
      subst p
      rw [ZMod.val_zero, Nat.cast_zero, add_zero] at e
      subst x
      have c := sp.diff
      by_cases cp : d.2 = sp.p.2
      . left
        rw [Insertion.unique (s.colours 0) _ _ _ hp.2 sp.pa cp]; rfl
      . right
        have cq : d.2 = sp.q.2 := by omega
        rw [Insertion.unique (s.colours 0) _ _ _ hp.2 sp.qa cq]; rfl
  . rintro (rfl|rfl) <;> rw [at_root le, at_root le]
    . exact And.intro sp.pa sp.pb
    . exact And.intro sp.qa sp.qb

theorem low (le : t <= d) (x : Axis v) (j : Ch m v)
    (a : Membership.mem (nbr s 0 (root x)) j) : (off dv hl j).val < 2*t := by
  cases move s 0 (le.trans (small dv)) a with | intro p hp =>
  have e : red dv (pos j) = (p.val : ZMod d) := by
    rw [hp]; simp only [red, root, step, Sum.elim_inl, zero_add, map_natCast]
  simp only [off, e, ZMod.val_natCast_of_lt ((ZMod.val_lt p).trans_le le)]
  have := ZMod.val_lt p
  have := (color j).isLt
  omega

theorem full (sp : Special s) (le : t < d) (x : Axis v) :
    (nbr s 0 (root x)).image (off (v:=v) dv hl) =
      Iio (Fin.mk (2*t) (by rw [hl]; exact Nat.mul_lt_mul_of_pos_left le (by decide) : 2*t < L)) := by
  apply eq_of_subset_of_card_le
  . intro a ha
    cases mem_image.mp ha with | intro j hj =>
    rw [<- hj.2]
    exact mem_Iio.mpr (low dv hl le.le x j hj.1)
  . rw [Fin.card_Iio, card_image_of_injOn (inj s 0 dv hl sp.cols (by omega) _),
      size _ _ (le.le.trans (small dv))]

def graph (dv : Dvd.dvd d m) (hl : L = 2*d) (sp : Special s) (le : t < d)
    (lm : 2*t < m) : StarGraph L (2*t) (Ch m v) :=
  let bound : t <= m := by omega
  { N := nbr s 0
    off := off dv hl
    card := size s 0 bound
    symm := symm s 0
    inj := inj s 0 dv hl sp.cols (by omega)
    near := near s dv hl le.le
    a := leaf (0 : ZMod t) sp.a
    b := leaf sp.last sp.b
    c := leaf sp.mid sp.c
    p := root sp.p
    q := root sp.q
    ab := leaf_ne bound (by have := sp.inner; rw [ZMod.val_zero]; omega)
    ac := leaf_ne bound (by have := sp.inner; rw [ZMod.val_zero]; omega)
    bc := leaf_ne bound (Ne.symm sp.inner.2.ne)
    common := common sp lm
    middle := (at_root bound _ _ _).mpr sp.pc
    miss := fun h => (at_root bound _ _ _).mp h sp.qc
    same := (full dv hl sp le _).trans (full dv hl sp le _).symm
    diff := fun e => sp.diff (split_off dv hl e).2
    start := by
      simp [off, red, pos, root, color]
      have := sp.p.2.isLt
      have := NeZero.pos t
      omega
    second := by
      simp [off, red, pos, root, color]
      have := sp.q.2.isLt
      have := NeZero.pos t
      omega
    low := low dv hl le.le _ }

end Young.Eight.Rows.Intervals
