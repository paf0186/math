module

public import Switch.Replace

/-! Real compression in Minimum trades in Hadamard matrices, Section 3.
The weighing matrix lemmas give the groups and the Gram identities.
Choosing the factors from entries of H keeps all line signs real. -/

@[expose] public section
open Matrix Finset
namespace Switch.RealBlocks
open Weighing

noncomputable section
open scoped Classical

variable {n l : Nat} {H Y : Mat n} {R C : Groups n l}
variable {r c : Fin n -> Int} {B : Mat l}

/-- The same line signs apply throughout the union of the groups. -/
structure Factors (H : Mat n) (R C : Groups n l) (r c : Fin n -> Int)
    (B : Mat l) : Prop where
  row : forall i, Sign (r i)
  col : forall p, Sign (c p)
  value : forall {t u i p}, Membership.mem (R.sets t) i -> Membership.mem (C.sets u) p ->
    H i p = r i * c p * B t u

structure Compression (H : Mat n) (R C : Groups n l) (r c : Fin n -> Int)
    (B : Mat l) : Prop extends Factors H R C r c B where
  order : n = l * R.size * C.size
  had : B.IsHadamard
  skew : B + B.transpose = 1 + 1

/-- Negate precisely the union of the matched products. -/
def negate (H : Mat n) (R C : Groups n l) : Mat n :=
  Matrix.of fun i p => if At R C i p then -H i p else H i p

def Compressed (H Y : Mat n) : Prop :=
  exists l, 0 < l /\ exists (R C : Groups n l) (r c : Fin n -> Int) (B : Mat l),
    Compression H R C r c B /\ Y = negate H R C

def embed (H : Mat n) : MatC n := Matrix.of fun i p => (H i p : Complex)

theorem embed_gram (H : Mat n) (i j s) :
    gram (embed H) i j s = (dot H i j s : Complex) := by
  simp [gram, embed, dot]

theorem embed_distance (H Y : Mat n) :
    Weighing.distance (embed H) (embed Y) = dist H Y := by
  simp [Weighing.distance, dist, changes, dif, embed]

theorem unit_sign {x : Int} (h : Sign x) : U (x : Complex) := by
  rcases h with rfl | rfl <;> simp [U]

theorem weighing (hn : 0 < n) (h : H.IsHadamard) : W (embed H) n where
  pos := hn
  entry i p := Or.inr (unit_sign (signs h i p))
  orth i j := by rw [embed_gram, dot_univ h]; simp

theorem had_of_gram (s : Signs H)
    (g : forall i j, gram (embed H) i j univ = if i = j then (n : Complex) else 0) :
    H.IsHadamard := by
  apply had_of_dot s
  intro i j hij
  have a := g i j
  rw [embed_gram, ite_eq_right hij] at a
  exact_mod_cast a

theorem Factors.blocks (b : Factors H R C r c B) (s : Signs B) :
    Blocks (embed H) R C (fun _ i => r i) (fun _ p => c p) (embed B) where
  row := fun {_ i} _ => unit_sign (b.row i)
  col := fun {_ p} _ => unit_sign (b.col p)
  entry t u := unit_sign (s t u)
  value := by
    intro t u i p hi hp
    simp [embed, b.value hi hp]

theorem paint_negate (H : Mat n) (R C : Groups n l) :
    Paint (embed H) (embed (negate H R C)) R C (fun _ => -1) where
  inside := by
    intro t i p hi hp
    have a : At R C i p := Exists.intro t (And.intro hi hp)
    simp [embed, negate, a]
  outside := by
    intro i p a
    simp [embed, negate, a]

theorem signs_negate (s : Signs H) (R C : Groups n l) : Signs (negate H R C) := by
  intro i p
  simp only [negate, of_apply]
  split
  . rcases s i p with e | e <;> simp [Sign, e]
  . exact s i p

/-- In the real case the phase equation at -1 says that the two
off-diagonal entries are opposite. -/
theorem skew_iff (s : Signs B) :
    B + B.transpose = 1 + 1 <->
      (forall t, B t t = 1) /\ Phase (embed B) (fun _ => -1) := by
  have off (t u) :
      B t u + B u t = 0 <->
      -1 + embed B t u * embed B u t * starRingEnd Complex (-1) =
        1 + embed B t u * embed B u t := by
    rcases s t u with a | a <;> rcases s u t with b | b <;>
      norm_num [embed, a, b]
  constructor
  . intro skew
    have e (t u) := congrArg (fun A : Mat l => A t u) skew
    constructor
    . intro t
      have d := e t t
      simp at d
      omega
    . intro t u tu
      apply (off t u).mp
      simpa [Matrix.one_apply, tu] using e t u
  . intro h
    ext t u
    by_cases tu : t = u
    . simp [tu, h.1]
    . simpa [Matrix.one_apply, tu] using (off t u).mpr (h.2 t u tu)

/-- A label is only used on a member of the group. -/
def label (G : Groups n l) (hl : 0 < l) (i : Fin n) : Fin l :=
  if h : exists t, Membership.mem (G.sets t) i then h.choose else Fin.mk 0 hl

theorem label_mem (G : Groups n l) (hl : 0 < l) {t i} (hi : Membership.mem (G.sets t) i) :
    label G hl i = t := by
  have h : exists u, Membership.mem (G.sets u) i := Exists.intro t hi
  unfold label
  rw [dite_eq_left h]
  exact G.uniq h.choose_spec hi

/-- Representatives of the matched groups give sign factors and a
compressed sign matrix whose diagonal is one. -/
theorem factor (s : Signs H) (m : Weighing.Min (embed H) (embed Y) n)
    (b : Layout (embed H) (embed Y) R C) (hl : 0 < l) :
    exists r c B, Factors H R C r c B /\ Signs B /\ forall t, B t t = 1 := by
  choose I hI using R.nonempty
  choose P hP using C.nonempty
  let d := fun t => H (I t) (P t)
  let r := fun i => H i (P (label R hl i))
  let c := fun p => H (I (label C hl p)) p * d (label C hl p)
  let B : Mat l := Matrix.of fun t u => H (I t) (P u) * d t
  have sd (t) : Sign (d t) := s _ _
  have sb : Signs B := fun t u => (s (I t) (P u)).mul (sd t)
  have diag (t) : B t t = 1 := (sd t).sq
  refine Exists.intro r (Exists.intro c (Exists.intro B
    (And.intro ?_ (And.intro sb diag))))
  refine Factors.mk (fun i => s _ _) (fun p => (s _ _).mul (sd _)) ?_
  intro t u i p hi hp
  have stripRow : H i p * d t = H (I t) p * H i (P t) := by
    have eq := m.tr.flat (p := i) (q := I t) (b.activeCol (hP t))
      (b.activeCol hp) (b.activeCol (hP t))
      (by rwa [b.col (hP t)]) (by rw [b.col (hP t)]; exact hI t)
    simp only [transpose_apply, embed, of_apply] at eq
    exact_mod_cast eq
  have stripCol : H (I t) p * d u = H (I t) (P u) * H (I u) p := by
    have eq := m.flat (p := p) (q := P u) (b.activeRow (hI u))
      (b.activeRow (hI t)) (b.activeRow (hI u))
      (by rwa [b.row (hI u)]) (by rw [b.row (hI u)]; exact hP u)
    simp only [embed, of_apply] at eq
    exact_mod_cast eq
  have cancel {x y z : Int} (hz : Sign z) (e : x * z = y) : x = y * z := by
    rw [<- e, mul_assoc, hz.sq, mul_one]
  rw [cancel (sd t) stripRow, cancel (sd u) stripCol]
  simp only [r, c, B, of_apply, label_mem R hl hi, label_mem C hl hp]
  ring

theorem eq_negate (h : Signs H) (g : Signs Y) (b : Layout (embed H) (embed Y) R C) :
    Y = negate H R C := by
  ext i p
  have e : At R C i p <-> Ne (H i p) (Y i p) := by
    simpa [embed] using (b.at_iff (i := i) (p := p))
  simp only [negate, of_apply]
  split
  . next a => exact changed_sign h g (mem_dif.mpr (e.mp a))
  . next a => exact (not_ne_iff.mp (mt e.mpr a)).symm

theorem compress (h : Signs H) (g : Signs Y) (m : Weighing.Min (embed H) (embed Y) n) :
    Compressed H Y := by
  refine m.layout.elim fun l a => a.elim fun hl groups => ?_
  refine groups.elim fun R b => b.elim fun C layout => ?_
  refine (factor h m layout hl).elim fun r b => ?_
  refine b.elim fun c b => b.elim fun B v => ?_
  refine v.elim fun factors rest => rest.elim fun sb d => ?_
  have weight := layout.weight m hl
  have blocks := factors.blocks sb
  have had := had_of_gram sb (had_gram (blocks.compress m.h weight hl))
  have eq := eq_negate h g layout
  have painted : Paint (embed H) (embed Y) R C (fun _ => -1) := by
    rw [eq]
    exact paint_negate H R C
  have diag : forall t, embed B t t = 1 := by simp [embed, d]
  have phase := phase_of_min m blocks painted diag (fun _ => by simp [U]) hl weight
  have skew := (skew_iff sb).mpr (And.intro d phase)
  unfold Compressed
  use l, hl, R, C, r, c, B
  exact And.intro (Compression.mk factors weight.symm had skew) eq

/-- The converse constructs the second Hadamard matrix from H alone. -/
theorem Compression.converse (b : Compression H R C r c B) (hn : 0 < n)
    (h : H.IsHadamard) :
    (negate H R C).IsHadamard /\ dist H (negate H R C) = n := by
  have blocks := b.toFactors.blocks (signs b.had)
  have phase := (skew_iff (signs b.had)).mp b.skew
  have diag : forall t, embed B t t = 1 := by simp [embed, phase.1]
  have painted := paint_negate H R C
  have g := painted.weighing blocks (weighing hn h) b.order.symm diag
    (fun _ => by simp [U]) phase.2
  refine And.intro (had_of_gram (signs_negate (signs h) R C) g.orth) ?_
  rw [<- embed_distance, painted.distance blocks (by intro t; norm_num), <- b.order]

/-- The real block description at every positive order. -/
theorem minimum_iff (hn : 0 < n) (h : H.IsHadamard) (g : Signs Y) :
    Y.IsHadamard /\ dist H Y = n <-> Compressed H Y := by
  constructor
  . intro a
    exact compress (signs h) g (Weighing.Min.mk (weighing hn h) (weighing hn a.1)
      ((embed_distance H Y).trans a.2))
  . intro a
    refine a.elim fun l a => a.2.elim fun R a => a.elim fun C a => ?_
    refine a.elim fun r a => a.elim fun c a => a.elim fun B a => ?_
    rw [a.2]
    exact a.1.converse hn h

/-- The changed cells recover the matched products before any line signs. -/
theorem mask_iff (s : Signs H) (e : Y = negate H R C) (i p) :
    Ne (H i p) (Y i p) <-> At R C i p := by
  rw [e]
  rcases s i p with a | a <;> by_cases v : At R C i p <;> simp [negate, a, v]

theorem affected_rows (s : Signs H) (e : Y = negate H R C) : rows H Y = R.all := by
  ext i
  rw [mem_rows, Groups.all, mem_biUnion]
  constructor
  . intro h
    refine h.elim fun p hp => ?_
    refine ((mask_iff s e i p).mp (mem_dif.mp hp)).elim fun t v => ?_
    exact Exists.intro t (And.intro (mem_univ _) v.1)
  . intro h
    refine h.elim fun t ht => ?_
    refine (C.nonempty t).elim fun p hp => Exists.intro p (mem_dif.mpr ?_)
    exact (mask_iff s e i p).mpr (Exists.intro t (And.intro ht.2 hp))

theorem affected_cols (s : Signs H) (e : Y = negate H R C) :
    rows H.transpose Y.transpose = C.all := by
  apply affected_rows (R := C) (C := R) (fun i p => s p i)
  ext i p
  have a : At R C p i <-> At C R i p := by simp [At, and_comm]
  by_cases h : At R C p i
  . simp [e, negate, h, a.mp h]
  . simp [e, negate, h, mt a.mpr h]

/-- The product identities make all divisions in the size formulas exact. -/
theorem Compression.products (b : Compression H R C r c B)
    (s : Signs H) (e : Y = negate H R C) :
    let m := (rows H Y).card
    let k := (rows H.transpose Y.transpose).card
    m = l * R.size /\ k = l * C.size /\
    n = k * R.size /\ n = m * C.size /\ m * k = l * n := by
  dsimp only
  rw [affected_rows s e, affected_cols s e, R.total, C.total]
  refine And.intro rfl (And.intro rfl (And.intro ?_ (And.intro b.order ?_)))
  . rw [mul_right_comm, <- b.order]
  . rw [mul_left_comm, <- b.order]

/-- The displayed sizes in Section 3, with the actual numbers of
affected lines as the numerators and denominators. -/
theorem Compression.sizes (b : Compression H R C r c B) (hn : 0 < n)
    (s : Signs H) (e : Y = negate H R C) :
    let m := (rows H Y).card
    let k := (rows H.transpose Y.transpose).card
    R.size = n / k /\ C.size = n / m /\
    l = m / R.size /\ l = k / C.size /\ l = m * k / n /\
    n = l * R.size * C.size := by
  have prod := b.products s e
  dsimp only at prod
  refine prod.elim fun rowsEq v => v.elim fun colsEq v => ?_
  refine v.elim fun col v => v.elim fun row area => ?_
  have hk := Nat.pos_of_mul_pos_right (hn.trans_eq col)
  have hm := Nat.pos_of_mul_pos_right (hn.trans_eq row)
  dsimp only
  repeat' apply And.intro
  . exact (Nat.div_eq_of_eq_mul_right hk col).symm
  . exact (Nat.div_eq_of_eq_mul_right hm row).symm
  . exact (Nat.div_eq_of_eq_mul_left R.pos rowsEq).symm
  . exact (Nat.div_eq_of_eq_mul_left C.pos colsEq).symm
  . exact (Nat.div_eq_of_eq_mul_left hn area).symm
  . exact b.order

/-- On the selected submatrix the normalized entries of Y come from
B minus twice the identity. -/
theorem Compression.entries (b : Compression H R C r c B) (e : Y = negate H R C)
    {t u i p} (hi : Membership.mem (R.sets t) i) (hp : Membership.mem (C.sets u) p) :
    r i * c p * H i p = B t u /\
    r i * c p * Y i p = (B - (1 + 1)) t u := by
  have h : r i * c p * H i p = B t u := by
    rw [b.value hi hp, <- mul_assoc, ((b.row i).mul (b.col p)).sq, one_mul]
  refine And.intro h ?_
  have matched : At R C i p <-> t = u := by
    constructor
    . intro a
      refine a.elim fun v hv => ?_
      exact (R.uniq hi hv.1).trans (C.uniq hv.2 hp)
    . rintro rfl
      exact Exists.intro t (And.intro hi hp)
  rw [e]
  by_cases tu : t = u
  . subst u
    have diag := ((skew_iff (signs b.had)).mp b.skew).1 t
    simp [negate, matched.mpr rfl, h, diag]
  . simp [negate, mt matched.mp tu, h, tu]

/-- The column indicator identity in Section 3 before dividing by the
square root of the group size. The right hand side is zero off R. -/
theorem Compression.column_sum (b : Compression H R C r c B) (hn : 0 < n)
    (h : H.IsHadamard) (i : Fin n) (u : Fin l) :
    (C.sets u).sum (fun p => c p * H i p) =
      (C.size : Int) * univ.sum (fun t => if Membership.mem (R.sets t) i then r i * B t u
        else 0) := by
  by_cases hi : Membership.mem R.all i
  . refine (mem_biUnion.mp hi).elim fun t ht => ?_
    rw [sum_eq_single t, ite_eq_left ht.2, <- C.card u, <- nsmul_eq_mul, <- sum_const]
    . refine sum_congr rfl fun p hp => ?_
      rw [b.value ht.2 hp, <- mul_assoc, mul_left_comm (c p), (b.col p).sq, mul_one]
    . intro v _ vt
      exact ite_eq_right (fun hv => vt (R.uniq hv ht.2))
    . simp
  . have miss (t) : Not (Membership.mem (R.sets t) i) := fun a => hi (Groups.mem a)
    simp only [ite_eq_right (miss _), sum_const_zero, mul_zero]
    refine (R.nonempty u).elim fun j hj => ?_
    have off := (b.toFactors.blocks (signs b.had)).outside (weighing hn h) b.order.symm hj hi u
    rw [embed_gram] at off
    have z : dot H j i (C.sets u) = 0 := by exact_mod_cast off
    have d := ((skew_iff (signs b.had)).mp b.skew).1 u
    have f : dot H j i (C.sets u) = r j * (C.sets u).sum (fun p => c p * H i p) := by
      rw [dot, mul_sum]
      exact sum_congr rfl fun p hp => by rw [b.value hj hp, d, mul_one, mul_assoc]
    rw [f] at z
    exact (mul_eq_zero.mp z).resolve_left (by rcases b.row j with a | a <;> omega)

end
end Switch.RealBlocks
