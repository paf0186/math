import Eight.RowSets

/- Young 2612.10047, Sections 6.1 and 6.3. -/
noncomputable section
namespace Young.Eight.Rows
open ButsonTowers.ShortIntervalPacket ButsonTowers.ShortIntervalBound
open Matrix OddPart

abbrev Axis (v : Nat) := Prod (Fin (2^v)) (Fin 2)
abbrev Tap (v : Nat) := Matrix (Axis v) (Axis v) Rat

namespace Insertion
variable {v a b : Nat}

def mixer (v : Nat) : Tap v :=
  fun i j => if i.1 = j.1 then (if i.2 = 1 /\ j.2 = 1 then -1 else 1) else 0

theorem mixer_ok (v : Nat) : twoSidedColours (mixer v) /\
    (mixer v)^T * mixer v = (2 : Rat) .* (1 : Tap v) := by
  have sym : (mixer v)^T = mixer v := by
    ext i j
    simp [mixer, Matrix.transpose_apply, and_comm, eq_comm]
  have col : twoColours (mixer v) := by
    intro i c
    refine Exists.intro i.1 (And.intro ?_ ?_)
    . simp only [mixer, ite_true]; split <;> simp
    . intro j ne
      simp [mixer, Ne.symm ne]
  refine And.intro (And.intro col (by rw [sym]; exact col)) ?_
  apply Matrix.ext
  intro (i,c) (j,d)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  . fin_cases c <;> fin_cases d <;> by_cases h : i = j <;>
      norm_num [Fin.sum_univ_two, mixer, Matrix.one_apply, h]
  . intro k _ ne
    simp [mixer, ne]
  . simp

theorem projected (V : Tap v) (c : Fin 2) (i j : Axis v) :
    Ne ((mixer v * (colourProjection c : Tap v) * V : Tap v) i j) 0 <-> Ne (V (i.1,c) j) 0 := by
  rw [rational_projected_tap, productTap, Finset.sum_eq_single i.1]
  . simp only [mixer, ite_true]
    split <;> simp
  . intro k _ ne
    simp [mixer, Ne.symm ne]
  . simp

theorem select (V : Tap v) (c : Fin 2) (h : twoSidedColours V) :
    twoSidedColours (mixer v * colourProjection c * V) := by
  rw [rational_projected_tap, twoSidedColours, productTap_transpose]
  exact And.intro (productTap_colours _ _ (mixer_ok v).1.1 h.1 c)
    (productTap_colours _ _ h.2 (mixer_ok v).1.2 c)

variable (V : Fin a -> Tap v) (W : Fin b -> Tap 0)

def raw := insertionTap (exteriorWindow b (mixer v) V) (middleWindow a W)

def taps (i : Fin (2*a+b)) : Tap (v+2) :=
  (raw V W i).submatrix (insertionAxis v 0) (insertionAxis v 0)

theorem colors (hv : forall i, twoSidedColours (V i)) (hw : forall i, twoSidedColours (W i))
    (i : Fin (2*a+b)) : twoSidedColours (taps V W i) := by
  apply insertion_opposite_support
  cases (windowIndex a b).surjective i with | intro t eq =>
  subst i
  rcases t with j | (j | j)
  . left
    simp only [exteriorWindow, middleWindow, windowRev_left, windowPaste_left,
      windowPaste_right, true_and]
    exact And.intro (select _ _ (hv _)) (select _ _ (hv _))
  . right
    simp only [exteriorWindow, middleWindow, windowRev_middle, windowPaste_middle, true_and]
    exact And.intro (hw _) (hw _)
  . left
    simp only [exteriorWindow, middleWindow, windowRev_right, windowPaste_left,
      windowPaste_right, true_and]
    exact And.intro (select _ _ (hv _)) (select _ _ (hv _))

theorem gram [NeZero a] [NeZero b]
    (hv : word (fun i => (V i)^T) (-1) * word V 1 = (2*a : Nat))
    (hw : word (fun i => (W i)^T) (-1) * word W 1 = (2*b : Nat)) :
    let F := fun i => taps V W (times (2*a+b) i)
    adjointSeries F * series F = laurentScalar (2*((2*a+b : Nat) : Rat)) := by
  have ap := NeZero.pos a
  have bp := NeZero.pos b
  have h := insertion_word_gram _ _ (exterior_gram _ V b (mixer_ok v).2 hv)
    (middle_gram a W hw) (by positivity) (by positivity)
  have eq : 4*(a : Rat)+2*(b : Rat) = 2*((2*a+b : Nat) : Rat) := by push_cast; ring
  rw [eq] at h
  let e := insertionAxis v 0
  let g := (Matrix.reindexRingEquiv Rat e.symm).toRingHom
  let f := AddMonoidAlgebra.mapRingHom Int g
  have lift (U : Fin (2*a+b) -> Matrix _ _ Rat) (r : Int) :
      f (word U r) = word (fun i => (U i).submatrix e e) r := by
    rw [word, map_sum, word]
    apply Finset.sum_congr rfl
    intro i _
    exact AddMonoidAlgebra.mapRingHom_single g _ _
  dsimp only
  rw [word_adjoint, word_series]
  have fe := congrArg f h
  rw [map_mul, lift, lift] at fe
  refine fe.trans ?_
  unfold laurentScalar
  rw [show f (AddMonoidAlgebra.single 0 _) = _ from
    AddMonoidAlgebra.mapRingHom_single g _ _]
  simp [g, Matrix.reindex_apply, Matrix.submatrix_smul, Matrix.submatrix_one_equiv]

theorem hit {i : Axis v} {T : Tap v} (h : twoColours T) :
    Exists fun j => T i j <> 0 := by
  cases h i 0 with | intro j hj =>
  refine Exists.intro (j,0) ?_
  rcases hj.1 with e | e <;> simp [e]

theorem unique {T : Tap v} (h : twoColours T) (i j k : Axis v) (hj : T i j <> 0)
    (hk : T i k <> 0) (e : j.2 = k.2) : j = k := by
  cases j with | mk j c =>
  cases k with | mk k d =>
  change c = d at e
  subst d
  cases h i c with | intro u hu =>
  have a : j = u := by_contra fun ne => hj (hu.2 j ne)
  have b : k = u := by_contra fun ne => hk (hu.2 k ne)
  rw [a,b]

def lower (z : Axis v) (d : Axis 0) : Axis (v+2) :=
  (insertionAxis v 0).symm (.inr (z,d))

def upper (z : Axis v) (d : Axis 0) : Axis (v+2) :=
  (insertionAxis v 0).symm (.inl (z,d))

theorem exterior (i : Fin (2*a+b)) (z y : Axis v) (d : Axis 0) :
    taps V W i (lower y d) (lower z d) <> 0 <->
      exteriorWindow b (mixer v) V i.rev z y <> 0 := by
  simp [taps, raw, lower, insertionTap]

theorem interior (i : Fin b) (z y : Axis v) (d e : Axis 0) :
    taps V W (windowIndex a b (.inr (.inl i))) (upper y e) (lower z d) <> 0 <->
      y = z /\ W i e d <> 0 := by
  simp [taps, raw, lower, upper, insertionTap, middleWindow, Matrix.one_apply]

end Insertion
open Insertion

structure Special {t v : Nat} [NeZero t] (s : Certificate t v) where
  cols : forall i, twoColours (s.taps i)^T
  p : Axis v
  q : Axis v
  a : Axis v
  b : Axis v
  c : Axis v
  last : ZMod t
  mid : ZMod t
  far : last.val + 1 = t
  inner : 0 < mid.val /\ mid.val < last.val
  diff : Ne p.2 q.2
  pa : s.taps 0 a p <> 0
  qa : s.taps 0 a q <> 0
  pb : s.taps last b p <> 0
  qb : s.taps last b q <> 0
  pc : s.taps mid c p <> 0
  qc : s.taps mid c q = 0

namespace Insertion

theorem build {a b v : Nat} [NeZero a] [NeZero b] (s : Certificate a v) (w : Certificate b 0)
    (sc : forall i, twoColours (s.taps i)^T) (wc : forall i, twoColours (w.taps i)^T) :
    Exists fun f : Certificate (2*a+b) (v+2) => Nonempty (Special f) := by
  let V := fun i => s.taps ((times a).symm i)
  let W := fun i => w.taps ((times b).symm i)
  have hv (i) : twoSidedColours (V i) := And.intro (s.colours _) (sc _)
  have hw (i) : twoSidedColours (W i) := And.intro (w.colours _) (wc _)
  let T := fun i => taps V W (times (2*a+b) i)
  have g := gram V W (finite_gram s) (finite_gram w)
  change adjointSeries T * series T = _ at g
  have h (i) : twoSidedColours (T i) := colors V W hv hw _
  let f : Certificate (2*a+b) (v+2) :=
    { taps := T
      colours := fun i => (h i).1
      energy := by rw [<- coeff_energy, g]; simp [laurentScalar]
      lags := by
        intro d nd
        rw [<- coeff_forward T d nd, g, laurentScalar, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne]
        exact_mod_cast ((ZMod.val_ne_zero d).mpr nd) }
  let x : Axis v := (0,0)
  let y : Axis v := (0,1)
  let d : Axis 0 := (0,0)
  let lo := windowIndex a b (.inl 0)
  let hi := windowIndex a b (.inr (.inr (0 : Fin a).rev))
  let mid := windowIndex a b (.inr (.inl 0))
  let u := (times (2*a+b)).symm hi
  let m := (times (2*a+b)).symm mid
  have e0 : times (2*a+b) 0 = lo := Fin.ext ZMod.val_zero
  have eu : times (2*a+b) u = hi := Equiv.apply_symm_apply _ _
  have em : times (2*a+b) m = mid := Equiv.apply_symm_apply _ _
  have far : u.val+1 = 2*a+b := by
    change (times (2*a+b) u).val + 1 = _
    rw [eu, show hi.val = a+(b+(a-1-0)) by simp [hi, windowIndex_right_val, Fin.val_rev]]
    have := NeZero.pos a
    omega
  have inner : 0 < m.val /\ m.val < u.val := by
    have mm : m.val = a := by
      change (times (2*a+b) m).val = _
      rw [em]; simp [mid, windowIndex_middle_val]
    have := NeZero.pos a
    have := NeZero.pos b
    omega
  cases hit (i:=y) (hv (0 : Fin a).rev).1 with | intro A hA =>
  cases hit (i:=x) (hv 0).1 with | intro B hB =>
  cases hit (i:=d) (hw 0).2 with | intro C hC =>
  have first (r : Fin 2) : T 0 (lower A d) (lower (0,r) d) <> 0 := by
    rw [show T 0 = taps V W lo from congrArg (taps V W) e0, exterior]
    simp only [lo, windowRev_left, exteriorWindow, windowPaste_right, projected]
    exact hA
  have last (r : Fin 2) : T u (lower B d) (lower (0,r) d) <> 0 := by
    rw [show T u = taps V W hi from congrArg (taps V W) eu, exterior]
    simp only [hi, windowRev_right, Fin.rev_rev, exteriorWindow, windowPaste_left, projected]
    exact hB
  have center (z : Axis v) : T m (upper x C) (lower z d) <> 0 <-> x = z := by
    rw [show T m = taps V W mid from congrArg (taps V W) em, interior, and_iff_left (show W 0 C d <> 0 from hC)]
  refine Exists.intro f (Nonempty.intro
    { cols := fun i => (h i).2
      p := lower x d
      q := lower y d
      a := lower A d
      b := lower B d
      c := upper x C
      last := u
      mid := m
      far := far
      inner := inner
      diff := ?_
      pa := first 0
      qa := first 1
      pb := last 0
      qb := last 1
      pc := (center x).mpr rfl
      qc := by exact not_ne_iff.mp (fun ne => (by simp [x, y] : x <> y) ((center y).mp ne)) })
  intro eq
  have same := unique (h 0).1 _ _ _ (first 0) (first 1) eq
  have bad := (insertionAxis v 0).symm.injective same
  exact (by decide : (0 : Fin 2) <> 1) (congrArg (fun z : Axis v => z.2)
    (congrArg Prod.fst (Sum.inr.inj bad)))

end Insertion

theorem packet_of {t v : Nat} [NeZero t] (h : PacketAt (v+1) t) :
    Exists fun s : Certificate t v => forall i, twoColours (s.taps i)^T := by
  cases h with | intro j e =>
  cases e with | intro nz he =>
  cases Nat.succ.inj he.1
  exact he.2

theorem specialPacket {x t v : Nat} [NeZero t] (P : Packets x v) (lo : 3 <= t)
    (hi : t <= x) : Exists fun s : Certificate t (v+2) => Nonempty (Special s) := by
  let a := (t-1)/2
  let b := t-2*a
  have ap : 0 < a := by unfold a; omega
  have bp : b = 1 \/ b = 2 := by unfold b a; omega
  have ep : t = 2*a+b := by unfold b a; omega
  have ha : NeZero a := NeZero.mk ap.ne'
  have hb : NeZero b := NeZero.mk (by omega)
  have small : PacketAt 1 b := by
    rcases bp with e | e
    . rw [e]; exact packetAt_unit
    . rw [e]; exact packetAt_product packetAt_unit packetAt_unit
  cases packet_of (P a ap (by omega)) with | intro s sc =>
  cases packet_of (v:=0) small with | intro w wc =>
  have result := Insertion.build s w sc wc
  suffices h : forall r : Nat, forall [NeZero r], r = 2*a+b ->
      Exists fun s : Certificate r (v+2) => Nonempty (Special s) from h t ep
  intro r _ er
  subst r
  exact result

end Young.Eight.Rows
