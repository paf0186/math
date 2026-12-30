import Eight.StarInsertion
import Eight.CyclePacket
import Eight.StarGraph

/- Young 2612.10047, Section 6.1. -/
noncomputable section
namespace Young.Eight.Rows.Intervals
open Matrix OddPart Second Finset ButsonTowers.ShortIntervalPacket
open scoped Classical

abbrev Half (m v : Nat) := Prod (ZMod m) (Axis v)
abbrev Ch (m v : Nat) := Sum (Half m v) (Half m v)

variable {m v l : Nat} [NeZero m] [NeZero l] (s : Certificate l v) (r : Nat)

def pos : Ch m v -> ZMod m := Sum.elim Prod.fst Prod.fst
def color : Ch m v -> Fin 2 := Sum.elim (fun a => a.2.2) (fun a => a.2.2)

def step (i : Ch m v) (h : Nat) : ZMod m :=
  Sum.elim (fun a => a.1 + (h : ZMod m)) (fun a => a.1 - (h : ZMod m)) i

def Q (m : Nat) := (shifted s.taps (r : ZMod m)).map fun x => (x : Real)
def K (m : Nat) : Mat (Ch m v) := fromBlocks 0 (Q s r m) (Q s r m)^T 0

omit [NeZero m] in
theorem tr : (K s r m)^T = K s r m := by simp [K, fromBlocks_transpose]

theorem gram : K s r m * K s r m = (2*(l : Real)) .* (1 : Mat (Ch m v)) := by
  have g := shifted_gram s.taps (r : ZMod m) s.energy s.lags
  have q : Q s r m * (Q s r m)^T = (2*(l : Real)) .* (1 : Mat (Half m v)) := by
    apply Matrix.ext
    intro i j
    simpa [Q, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
      congrArg (fun M : Matrix _ _ Rat => (M i j : Real)) g
  have lp := NeZero.pos l
  have qt := Young.columnGram (by positivity : (2*(l : Real)) <> 0) q
  rw [K, fromBlocks_multiply, <- fromBlocks_one, fromBlocks_smul]
  simp only [zero_mul, mul_zero, zero_add, add_zero, smul_zero, q, qt]

omit [NeZero m] in
theorem edge (le : l <= m) (x y : ZMod m) (a b : Axis v) :
    Q s r m (x,a) (y,b) <> 0 <->
    Exists fun t : ZMod l => y = x + ((r+t.val : Nat) : ZMod m) /\ s.taps t b a <> 0 := by
  simp [Q, shifted_ne_iff s.taps _ le, add_assoc]


omit [NeZero m] in
theorem entries (le : l <= m) : Entries (K s r m) := by
  have good : Entries (Q s r m) := by
    intro (x,a) (y,b)
    by_cases z : Q s r m (x,a) (y,b) = 0
    . exact Or.inl z
    cases (edge s r le x y a b).mp z with | intro t h =>
    have eq : y = x+(r : ZMod m)+t.val := by rw [h.1, Nat.cast_add, add_assoc]
    cases s.colours t b a.2 with | intro k hk =>
    have e : a.1 = k := by_contra fun ne => h.2 (hk.2 _ ne)
    have sign : s.taps t b a = 1 \/ s.taps t b a = -1 := by
      simpa only [<- e] using hk.1
    rw [eq, Q, Matrix.map_apply, shifted_at _ _ le]
    rcases sign with e | e <;> simp [Entry, e, Unitary.mem_iff]
  rintro (i|i) (j|j)
  . exact Or.inl rfl
  . exact good i j
  . exact good j i
  . exact Or.inl rfl

def nbr (i : Ch m v) := univ.filter fun j => K s r m i j <> 0

@[simp] theorem mem (i j : Ch m v) : Membership.mem (nbr s r i) j <-> K s r m i j <> 0 := by
  simp [nbr]

theorem symm (i j : Ch m v) :
    Membership.mem (nbr s r i) j <-> Membership.mem (nbr s r j) i := by
  have e : K s r m i j = K s r m j i := congrArg (fun M : Mat _ => M j i) (tr s r)
  rw [mem, mem, e]

theorem size (le : l <= m) (i : Ch m v) : (nbr s r i).card = 2*l := by
  have h := congrArg (fun M : Mat (Ch m v) => M i i) (gram s r)
  have e (j) : K s r m i j * K s r m j i = if K s r m i j <> 0 then 1 else 0 := by
    have eq : K s r m j i = K s r m i j := congrArg (fun M : Mat _ => M i j) (tr s r)
    rw [eq]
    rcases entries s r le i j with z | h
    . simp [z]
    . have a : K s r m i j * K s r m i j = 1 := by simpa using h.1
      rw [a, ite_eq_left (left_ne_zero_of_mul_eq_one a)]
  have res : ((nbr s r i).card : Real) = 2*(l : Real) := by
    simpa only [Matrix.mul_apply, e, <- sum_filter, sum_const, nsmul_eq_mul, mul_one,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, nbr] using h
  exact_mod_cast res

theorem move (le : l <= m) {i j : Ch m v} (h : Membership.mem (nbr s r i) j) :
    Exists fun t : ZMod l => pos j = step i (r+t.val) := by
  rw [mem] at h
  rcases i with i|i <;> rcases j with j|j <;> cases i <;> cases j
  all_goals rename_i x a y b
  . exact (h rfl).elim
  . cases (edge s r le x y a b).mp h with | intro t e =>
    exact Exists.intro t e.1
  . cases (edge s r le y x b a).mp h with | intro t e =>
    exact Exists.intro t (eq_sub_iff_add_eq.mpr e.1.symm)
  . exact (h rfl).elim

omit [NeZero m] in
theorem cast_inj {a b : Nat} (ha : a < m) (hb : b < m) (e : (a : ZMod m) = b) :
    a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val e

theorem det (sc : forall t, twoColours (s.taps t)^T) (le : l <= m)
    {i j k : Ch m v} (a : Membership.mem (nbr s r i) j) (b : Membership.mem (nbr s r i) k)
    (x : pos j = pos k) (c : color j = color k) : j = k := by
  rw [mem] at a b
  have same {p q : ZMod l} (e : ((r+p.val : Nat) : ZMod m) = (r+q.val : Nat)) : p = q := by
    rw [Nat.cast_add, Nat.cast_add, add_right_inj] at e
    exact ZMod.val_injective _ (cast_inj ((ZMod.val_lt p).trans_le le)
      ((ZMod.val_lt q).trans_le le) e)
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    cases i <;> cases j <;> cases k
  all_goals rename_i z d y u w v'
  all_goals try first | exact (a rfl).elim | exact (b rfl).elim
  all_goals change y = w at x; subst w
  . cases (edge s r le z y d u).mp a with | intro p hp =>
    cases (edge s r le z y d v').mp b with | intro q hq =>
    cases same (add_left_cancel (hp.1.symm.trans hq.1))
    rw [Insertion.unique (sc p) d u v' hp.2 hq.2 c]
  . cases (edge s r le y z u d).mp a with | intro p hp =>
    cases (edge s r le y z v' d).mp b with | intro q hq =>
    cases same (add_left_cancel (hp.1.symm.trans hq.1))
    rw [Insertion.unique (s.colours p) d u v' hp.2 hq.2 c]

variable {d L : Nat} [NeZero d] (dv : Dvd.dvd d m) (hl : L = 2*d)
omit [NeZero d] in
include dv in
theorem small : d <= m := Nat.le_of_dvd (NeZero.pos m) dv

def red (dv : Dvd.dvd d m) (x : ZMod m) := ZMod.castHom dv (ZMod d) x

def off (dv : Dvd.dvd d m) (eq : L = 2*d) (i : Ch m v) : Fin L :=
  Fin.mk (2*(red dv (pos i)).val+(color i).val)
    (by rw [eq]; have := ZMod.val_lt (red dv (pos i)); have := (color i).isLt; omega)

omit [NeZero m] [NeZero d] in
theorem step_inj (i : Ch m v) {a b : Nat} (ha : a < d) (hb : b < d)
    (e : red dv (step i a) = red dv (step i b)) : a = b := by
  cases i <;>
    simp only [red, step, Sum.elim_inl, Sum.elim_inr, map_add, map_sub, map_natCast,
      add_right_inj, sub_right_inj] at e <;> exact cast_inj ha hb e

omit [NeZero m] in
theorem split_off {i j : Ch m v} (e : off dv hl i = off dv hl j) :
    red dv (pos i) = red dv (pos j) /\ color i = color j := by
  have val := congrArg Fin.val e
  simp only [off] at val
  have := (color i).isLt
  have := (color j).isLt
  exact And.intro (ZMod.val_injective _ (by omega)) (Fin.ext (by omega))

theorem inj (sc : forall t, twoColours (s.taps t)^T) (le : r+l <= d) (i : Ch m v) :
    Set.InjOn (off (v:=v) dv hl) (nbr s r i) := by
  have lm : l <= m := by have := small dv; omega
  intro j a k b eq
  cases move s r lm a with | intro p hp =>
  cases move s r lm b with | intro q hq =>
  cases split_off dv hl eq with | intro e c =>
  rw [hp,hq] at e
  have t := step_inj dv i (a:=r+p.val) (b:=r+q.val)
    (by have := ZMod.val_lt p; omega) (by have := ZMod.val_lt q; omega) e
  exact det s r sc lm a b (by rw [hp,hq,t]) c

theorem near (le : l <= d) (i a b : Ch m v)
    (ha : Membership.mem (nbr s 0 i) a) (hb : Membership.mem (nbr s 0 i) b) :
    (off dv hl a).val <= (off dv hl b).val + 2*l \/
    (off dv hl b).val + L <= (off dv hl a).val + 2*l := by
  cases move s 0 (le.trans (small dv)) ha with | intro p hp =>
  cases move s 0 (le.trans (small dv)) hb with | intro q hq =>
  have key (x y : Nat) (hx : x < l) (hy : y < l)
      (e : pos a + (x : ZMod m) = pos b + (y : ZMod m)) :
      (off dv hl a).val <= (off dv hl b).val + 2*l \/
      (off dv hl b).val + L <= (off dv hl a).val + 2*l := by
    have he := congrArg (ZMod.castHom dv (ZMod d)) e
    rw [map_add, map_add, map_natCast, map_natCast] at he
    have v := congrArg ZMod.val he
    rw [ZMod.val_add, ZMod.val_add, ZMod.val_natCast_of_lt (hx.trans_le le),
      ZMod.val_natCast_of_lt (hy.trans_le le)] at v
    have mod (z : ZMod d) (h : Nat) (hh : h < l) :
        (z.val+h)%d = z.val+h \/ (z.val+h)%d+d = z.val+h := by
      have := ZMod.val_lt z
      by_cases lt : z.val+h < d
      . exact Or.inl (Nat.mod_eq_of_lt lt)
      . right
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have ma := mod (red dv (pos a)) x hx
    have mb := mod (red dv (pos b)) y hy
    change ((red dv (pos a)).val+x)%d = ((red dv (pos b)).val+y)%d at v
    have := (color a).isLt
    have := (color b).isLt
    simp only [off]
    omega
  cases i
  . apply key q.val p.val (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hp,hq]; simp only [step, Sum.elim_inl, zero_add]; abel
  . apply key p.val q.val (ZMod.val_lt _) (ZMod.val_lt _)
    rw [hp,hq]; simp [step]

end Young.Eight.Rows.Intervals
