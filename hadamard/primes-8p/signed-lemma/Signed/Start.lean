import Eight.InitSecond
import Signed.Interface

/- Young 2612.10047, Sections 4.2 to 4.5. Use a zero third factor
to make both channel matrices symmetric. -/
noncomputable section

namespace Young.Eight.Rows.Signed
open Start Second Matrix Finset OddPart
open scoped Classical

set_option synthInstance.maxSize 512

private theorem threeFactors {u L : Nat} (hu : 2 <= u) (log : 10 <= Real.log u)
    (size : (u : Real) * Real.log u ^ 3 <= L) (room : 100*(u+1) <= L)
    {r s t : Nat} (eq : r^2+s^2+t^2 = u+1) :
    Exists fun z : Squares u L => z.C = 0 := by
  cases squareFactors.small hu log size room (r := r) (by omega) with | intro a ha =>
  cases squareFactors.small hu log size room (r := s) (by omega) with | intro b hb =>
  cases squareFactors.small hu log size room (r := t) (by omega) with | intro d hd =>
  cases ha.2.2 with | intro A fa =>
  cases hb.2.2 with | intro B fb =>
  cases hd.2.2 with | intro D fd =>
  have fc : Factor (0 : Mat (Fin 1)) ((0^2 : Nat) : Real) :=
    Factor.mk (fun _ _ => Or.inl rfl) (by simp) (by simp)
  exact Exists.intro (Squares.mk a b 1 d r s 0 t A B 0 D (by simpa using eq)
    fa fb fc fd (by simpa using (ha.1.mul hb.1).mul hd.1)
    (by have := ha.2.1; have := hb.2.1; have := hd.2.1; omega)) rfl

variable {u L n q J w v : Nat} (z : Squares u L)

private theorem symmX (zero : z.C = 0) : z.X^T = z.X := by
  have h := ((z.fa.leftLift (Fin z.b)).leftLift (Prod (Fin z.c) (Fin z.d))).tr
  have hzero : Second.right (Prod (Fin z.a) (Fin z.b))
      (Second.left (Fin z.d) z.C) = 0 := by simp [zero, Second.left, Second.right]
  simp only [Squares.X, channelX, Second.realPart, hzero, neg_zero, fromBlocks_transpose,
    transpose_zero, h]

private theorem symmY : z.Y^T = z.Y := by
  have hb := ((z.fb.rightLift (Fin z.a)).leftLift (Prod (Fin z.c) (Fin z.d))).tr
  have hd := ((z.fd.rightLift (Fin z.c)).rightLift (Prod (Fin z.a) (Fin z.b))).tr
  simp only [Squares.Y, channelY, imagPart, fromBlocks_transpose, transpose_neg, hb, hd]

private theorem x_same_residue {p q : z.Grid} (eq : z.residue p = z.residue q)
    (h : p.1.2 = q.1.2) (h' : p.2 = q.2) : p = q := by
  change Nat.ModEq z.span ((p.1.1.val + p.1.2.val) + (p.2.1.val + p.2.2.val))
    ((q.1.1.val + q.1.2.val) + (q.2.1.val + q.2.2.val)) at eq
  rw [h, h'] at eq
  have le (x : z.Grid) : x.1.1.val < z.span := by have := x.1.1.isLt; unfold Squares.span; omega
  have c := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ eq)
  exact Prod.ext (Prod.ext (Fin.ext (c.eq_of_lt_of_lt (le p) (le q))) h) h'

private theorem x_same_channel (zero : z.C = 0) {a b : Sum z.Grid z.Grid}
    (nz : z.X a b <> 0) (eq : z.offset a = z.offset b) : a = b := by
  rcases a with a | a <;> rcases b with b | b
  all_goals simp [Squares.X, channelX, Second.realPart, zero, Second.left, Second.right,
    fromBlocks, Matrix.one_apply] at nz
  all_goals
    congr 1
    apply x_same_residue z (by simpa [Squares.offset] using eq)
    all_goals grind

private theorem x_diag_channels (a : z.Grid) : z.X (.inl a) (.inl a) = z.X (.inr a) (.inr a) := rfl

/- A return to one label uses the same slot and offset. The diagonal
channel block then forces equality of the two channel indices. -/
private theorem diagonal_support (zero : z.C = 0) (r : Shift q L J w z.offset)
    (p : Place q L J) (a b : Sum z.Grid z.Grid) :
    sub r z.X z.Y (p,a) (p,b) <> 0 <-> a = b /\ z.X a a <> 0 := by
  let x := (r.label a).symm p
  let y := (r.label b).symm p
  change sparse (Second.swap (Fin w)) z.X z.Y (x,a) (y,b) <> 0 <-> _
  constructor
  . intro nz
    have hs := Shift.support nz
    have ee := r.separate x y a b hs.1 (by simp [x,y])
    have h := hs.2.resolve_right (fun h => h.1 ee.1)
    have e := x_same_channel z zero h.2 ee.2
    exact And.intro e (by simpa only [e] using h.2)
  . intro ht
    have he := ht.1
    subst b
    have h := ht.2
    have hx : y = x := rfl
    rw [hx]
    cases x <;> simpa [sparse, Second.swap]

private def frameIndex (lay : Layout L J v) (p : Prod Bool (Fin v)) : Fin (2*v) :=
  Fin.mk (if p.2.val < J then if p.1 then L+p.2.val else p.2.val
    else J+2*(p.2.val-J)+p.1.toNat) (by
    have ht := lay.total
    have hs := lay.small
    cases p with | mk s i =>
    have hi := i.isLt
    cases s <;> simp <;> split_ifs <;> omega)

private def exceptionalFrame (lay : Layout L J v) : Frame v := by
  apply Equiv.ofBijective (frameIndex lay)
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine And.intro ?_ (by simp)
  intro a b h
  cases a with | mk s i =>
  cases b with | mk t j =>
  have ht := lay.total
  have hs := lay.small
  have hi := i.isLt
  have hj := j.isLt
  have e := congrArg Fin.val h
  cases s <;> cases t <;> simp only [frameIndex,
    Bool.false_eq_true, ite_false, ite_true, Bool.toNat_false, Bool.toNat_true] at e
  all_goals split_ifs at e <;> first | (congr 1; apply Fin.ext; omega) | omega

private def flipSide (H : Type) : Equiv.Perm (Prod Bool H) :=
  Equiv.prodCongr (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not) (Equiv.refl H)

private def initialLabels (lay : Layout L J v) : Labels q L v := by
  let fr := exceptionalFrame lay
  let ex : Equiv.Perm (Fin (2*v)) := fr.symm.trans ((flipSide (Fin v)).trans fr)
  let tau := Equiv.sumCongr (flipSide (Prod (Fin q) (Fin L))) ex
  have act (s : Bool) (i : Fin v) : tau (.inr (fr (s,i))) = .inr (fr (!s,i)) := by
    simp [tau, ex, flipSide]
  have inv (x : Label q L v) : tau (tau x) = x := by
    cases x with
    | inl p => cases p with | mk s p => cases s <;> rfl
    | inr x =>
      cases fr.surjective x with | intro p h =>
      cases p with | mk s i =>
      rw [<- h, act, act, Bool.not_not]
  have fixed (x : Label q L v) : tau x <> x := by
    cases x with
    | inl p => cases p with | mk s p => cases s <;> simp [tau,flipSide]
    | inr x =>
      cases fr.surjective x with | intro p h =>
      cases p with | mk s i =>
      rw [<- h, act]
      intro e
      have ht := congrArg Prod.fst (fr.injective (Sum.inr.inj e))
      cases s <;> contradiction
  refine Labels.mk tau fr (And.intro inv fixed) (by intros; rfl) act ?_
  intro i s b S
  funext x
  apply propext
  cases x with
  | inl p => cases p with | mk t p => cases s <;> cases t <;> rfl
  | inr x =>
    cases fr.surjective x with | intro p h =>
    cases p with | mk t j =>
    rw [<- h, act]
    have ht := lay.total
    have hs := lay.small
    have hj := j.isLt
    change ordinary i s b S (.inr (frameIndex lay (!t,j))) <->
      ordinary i (!s) b S (.inr (frameIndex lay (t,j)))
    cases s <;> cases t <;> simp [ordinary, frameIndex] <;> split_ifs <;> omega

private def frameSmall (lay : Layout L J v) (i : Fin J) : Fin v :=
  Fin.mk i.val (by
    have := lay.total
    have := lay.small
    have := i.isLt
    omega)

private theorem frame_thin (lay : Layout L J v) (s : Bool) (i : Fin J) :
    exceptionalFrame lay (s,frameSmall lay i) = lay.thin s i := by
  apply Fin.ext
  have hi := i.isLt
  change (frameIndex lay _).val = _
  cases s <;> simp [frameIndex, frameSmall, Layout.thin, hi]

private theorem second_label (lay : Layout L J v) (s : Bool) (p : Place q L J) :
    (initialLabels lay).tau (lay.second s p) = lay.second (!s) p := by
  cases p with
  | inl p => exact (initialLabels lay).ord s p.1 p.2
  | inr a =>
    change (initialLabels lay).tau (.inr (lay.thin s a)) = .inr (lay.thin (!s) a)
    rw [<- frame_thin lay s a, <- frame_thin lay (!s) a]
    exact (initialLabels lay).exc _ _

private def rotation (H : Type) (flip : Bool) : Rotation (Prod Bool H) where
  perm := flipSide H
  sign p := if p.1 = flip then 1 else -1
  inv := by intro p; cases p.1 <;> exact Prod.ext (Bool.not_not _) rfl
  unit := by intro p; split <;> norm_num [Unitary.mem_iff]
  neg := by intro p; cases h : p.1 <;> cases flip <;> simp [flipSide, h]

private theorem support_hits {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {W : Mat I} {lab : I -> X} (ent : Entries W)
    (inj : Distinct (fun i j => W i j <> 0) lab) (i : I) (x : X) :
    (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
      if sees (fun i j => W i j <> 0) lab i x then 1 else 0 := by
  split
  next h =>
    cases h with | intro j hj =>
    rw [sum_eq_single_of_mem j (mem_univ j)]
    . simpa [hj.1, pow_two] using ((ent i j).resolve_left hj.2).1
    . intro a _ ne
      split
      next eq =>
        have hz : W i a = 0 := by
          by_contra nz
          exact ne (inj i a j nz hj.2 (eq.trans hj.1.symm))
        simp [hz]
      next => rfl
  next h =>
    apply sum_eq_zero
    intro j _
    split
    next eq =>
      have hz : W i j = 0 := by
        by_contra nz
        exact h (Exists.intro j (And.intro eq nz))
      simp [hz]
    next => rfl

private def thin (r : Shift q L J w z.offset) {P R : Mat (Fin w)} {p : Real}
    (conf : ConferenceBlocks p P R) : Thin q L J (u+1) (Sum z.Grid z.Grid) :=
  thinOf r conf z.channels z.offset_X z.offset_Y z.offset_XT z.offset_YT

private theorem thin_same (zero : z.C = 0) (r : Shift q L J w z.offset)
    {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R) (s : Bool) :
    (thin z r conf).F s = sub r z.X z.Y := by
  cases s <;> simp [thin, thinOf, symmX z zero, symmY z]

private def secondSigned {x k e Q : Nat} (z : Squares u (D k*e)) (zero : z.C = 0)
    (h : Dimensions x k 10 n e u Q) (r : Shift q (D k*e) J w z.offset) (lay : Layout (D k*e) J v)
    {P R : Mat (Fin w)} (conf : ConferenceBlocks ((n-u-1 : Nat) : Real) P R) :
    SignedPattern n (initialLabels lay).tau (sees (thin z r conf).rel lay.secondCol) := by
  let e := (Equiv.prodCongr (Equiv.refl Bool) r.index).trans (halves _)
  let W := (z.W P R).submatrix e e
  have data := h.second z conf
  have ent : Entries W := fun i j => data.1 (e i) (e j)
  have supp (i j) : W i j <> 0 <-> (thin z r conf).rel i j := by
    cases i with | mk s i =>
    cases j with | mk t j =>
    cases s <;> cases t
    . exact dense_iff r conf i j
    . exact Iff.rfl
    . exact Iff.rfl
    . exact neg_ne_zero.trans (dense_iff r conf i j)
  have inj : Distinct (fun i j => W i j <> 0) lay.secondCol := fun i j a hj ha eq =>
    (thin z r conf).distinct lay i j a ((supp i j).1 hj) ((supp i a).1 ha) eq
  refine SignedPattern.mk W lay.secondCol ?_ ent ?_ (rotation _ false) (rotation _ true) ?_ ?_
  . unfold W
    rw [transpose_submatrix, submatrix_mul_equiv, data.2]
    ext i j
    simp [Matrix.one_apply, e.injective.eq_iff]
  . intro i x
    rw [support_hits ent inj]
    simp only [sees, supp]
    by_cases h : Exists fun j => lay.secondCol j = x /\ (thin z r conf).rel i j <;> simp [h]
  . intro a
    cases a with | mk s i =>
    cases s <;> exact (second_label lay _ i.1).symm
  . intro a b
    cases a with | mk s i =>
    cases b with | mk t j =>
    cases s <;> cases t <;>
      simp [rotation, flipSide, W, e, halves, Squares.W, Second.matrix, symmX z zero, symmY z]

private def pairPosition {l : Nat} (half : 2*l = L) : Equiv (Fin L) (Prod (Fin l) (Fin 2)) :=
  (finCongr (by omega : L = l*2)).trans finProdFinEquiv.symm

/- The shared interval starts at the even position J. Flipping one
member of a shared pair preserves the first tensor coordinate. -/
private def flipPosition (even : Even L) (a : Fin L) : Fin L :=
  Fin.mk (if a.val < J then a.val else if a.val % 2 = 0 then a.val+1 else a.val-1) (by
    have ha := a.isLt
    rw [Nat.even_iff] at even
    split_ifs <;> omega)

private theorem flipPosition_val (even : Even L) (a : Fin L) :
    (flipPosition (J:=J) even a).val =
    if a.val < J then a.val else if a.val % 2 = 0 then a.val+1 else a.val-1 := rfl

private def widePermutation (even : Even L) (ej : Even J) : Equiv.Perm (Fin L) := by
  let flip := flipPosition (J:=J) even
  have inv (a : Fin L) : flip (flip a) = a := by
    apply Fin.ext
    rw [Nat.even_iff] at ej
    change (flipPosition (J:=J) even (flipPosition (J:=J) even a)).val = _
    rw [flipPosition_val, flipPosition_val]
    split_ifs <;> omega
  exact Equiv.mk flip flip inv inv

private theorem pairPosition_axis {l : Nat} (half : 2*l = L) (even : Even L) (ej : Even J)
    (a : Fin L) : (pairPosition half (widePermutation even ej a)).1 = (pairPosition half a).1 := by
  apply Fin.ext
  change (flipPosition (J:=J) even a).val / 2 = a.val / 2
  rw [flipPosition_val]
  split_ifs <;> omega

private theorem wide_label (lay : Layout L J v) (el : Even L) (ej : Even J)
    (s : Bool) (a : Fin L) :
    (initialLabels (q:=q) lay).tau (.inr (lay.wide s a)) =
      .inr (lay.wide (!s) (widePermutation el ej a)) := by
  have ht := lay.total
  have hs := lay.small
  have ha := a.isLt
  have es := flipPosition_val (J:=J) el a
  change (widePermutation el ej a).val = _ at es
  by_cases lt : a.val < J
  . have e : widePermutation el ej a = a := Fin.ext (by simpa [lt] using es)
    have b (t : Bool) : lay.wide t a = lay.thin t (Fin.mk a.val lt) := by
      apply Fin.ext
      cases t <;> simp [Layout.wide, Layout.thin, lt]
    rw [e, b, b, <- frame_thin lay s, <- frame_thin lay (!s)]
    exact (initialLabels lay).exc _ _
  . have ejm := Nat.even_iff.mp ej
    let i : Fin v := Fin.mk (J+(a.val-J)/2) (by omega)
    have top : Not (i.val < J) := by dsimp [i]; omega
    have es' : (widePermutation el ej a).val =
      if a.val % 2 = 0 then a.val+1 else a.val-1 := by simpa [lt] using es
    let b := decide (a.val % 2 = 1)
    have bv : b.toNat = a.val % 2 := by
      by_cases h : a.val % 2 = 1
      . simp [b,h]
      . simp [b,h]
        omega
    have nb : (!b).toNat = 1 - a.val % 2 := by
      cases h : b
      all_goals simp [h] at bv
      all_goals simp
      all_goals omega
    have e0 : lay.wide s a = exceptionalFrame lay (b,i) := by
      apply Fin.ext
      change _ = (frameIndex lay (b,i)).val
      simp [Layout.wide, lt, frameIndex, top, bv, i]
      omega
    have e1 : lay.wide (!s) (widePermutation el ej a) =
        exceptionalFrame lay (!b,i) := by
      have ge : Not ((widePermutation el ej a).val < J) := by
        rw [es']
        split_ifs <;> omega
      apply Fin.ext
      change _ = (frameIndex lay (!b,i)).val
      simp only [Layout.wide, ge, and_false, ite_false, frameIndex, top, nb, i, Fin.val_mk]
      rw [es']
      split_ifs <;> omega
    rw [e0, e1]
    exact (initialLabels lay).exc _ _

private def flipWide (el : Even L) (ej : Even J) (C : Type) : Equiv.Perm (Index q L L C) :=
  Equiv.prodCongr (Equiv.mk Bool.not Bool.not Bool.not_not Bool.not_not)
    (Equiv.prodCongr (Equiv.sumCongr (Equiv.refl _) (widePermutation el ej)) (Equiv.refl C))

private theorem wide_col (lay : Layout L J v) (el : Even L) (ej : Even J)
    {C : Type} (i : Index q L L C) :
    lay.firstCol (flipWide el ej C i) = (initialLabels lay).tau (lay.firstCol i) := by
  cases i with | mk s i =>
  cases i with | mk p c =>
  cases p with
  | inl p => exact ((initialLabels lay).ord _ _ _).symm
  | inr a => exact (wide_label lay el ej s a).symm

private theorem wide_seen_rotate {l Q : Nat} (f : First Q l u) (half : 2*l = L)
    (lay : Layout L J v) (el : Even L) (ej : Even J)
    {C : Type} (i : Index q L L C) (x : Label q L v) :
    sees (wideRel (missing f (pairPosition half))) lay.firstCol (flipWide el ej C i)
      ((initialLabels lay).tau x) <->
    sees (wideRel (missing f (pairPosition half))) lay.firstCol i x := by
  let p := pairPosition half
  let F := flipWide (q:=q) el ej C
  let E := wideRel (q:=q) (C:=C) (missing f p)
  let tau := (initialLabels (q:=q) lay).tau
  have rel (i j) : E (F i) (F j) <-> E i j := by
    cases i with | mk s i =>
    cases j with | mk t j =>
    cases i with | mk a c =>
    cases j with | mk b d =>
    have posn (a : Fin L) : (p (widePermutation el ej a)).1 = (p a).1 :=
      pairPosition_axis half el ej a
    have wn (a b : Fin 2) : W2 a b <> 0 := by
      exact left_ne_zero_of_mul_eq_one (by simpa using (hadW.apply_mem a b).1)
    cases a <;> cases b <;> cases s <;> cases t <;>
      simp [E, F, flipWide, wideRel, edge, group, pos, missing, p, posn, wn,
        (widePermutation el ej).injective.eq_iff]
  change sees E lay.firstCol (F i) (tau x) <-> sees E lay.firstCol i x
  constructor
  . rintro h
    cases h with | intro j hj =>
    cases F.surjective j with | intro k hk =>
    rw [<- hk] at hj
    exact Exists.intro k (And.intro (tau.injective ((wide_col lay el ej k).symm.trans hj.1))
      ((rel i k).1 hj.2))
  . rintro h
    cases h with | intro j hj =>
    exact Exists.intro (F j) (And.intro ((wide_col lay el ej j).trans (congrArg tau hj.1))
      ((rel i j).2 hj.2))

private theorem second_seen_rotate (zero : z.C = 0) (r : Shift q L J w z.offset)
    (lay : Layout L J v) {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R)
    (s : Bool) (a : Place q L J) (c : Sum z.Grid z.Grid) (x : Label q L v) :
    sees (thin z r conf).rel lay.secondCol (!s,a,c) ((initialLabels lay).tau x) <->
      sees (thin z r conf).rel lay.secondCol (s,a,c) x := by
  rw [(thin z r conf).seenEq, (thin z r conf).seenEq, Bool.not_not]
  have same := (thin_same z zero r conf (!s)).trans (thin_same z zero r conf s).symm
  rw [same]
  have lab (t : Bool) (b : Place q L J) :
      lay.second (!t) b = (initialLabels lay).tau x <-> lay.second t b = x := by
    rw [<- second_label lay t]
    exact (initialLabels lay).tau.injective.eq_iff
  simp_rw [show forall b, lay.second s b = (initialLabels lay).tau x <-> lay.second (!s) b = x
    from fun b => by simpa only [Bool.not_not] using lab (!s) b, lab s]

private theorem relabel_atom {X : Type} [Fintype X] [DecidableEq X] (tau : Equiv.Perm X)
    (inv : forall x, tau (tau x) = x) (p : X -> Prop) :
    relabel tau (atom p) = atom (fun x => p (tau x)) := by
  have iffEq (a b : X -> Prop) : a = (fun l => b (tau l)) <-> (fun l => a (tau l)) = b := by
    constructor <;> intro h <;> funext l <;> simpa [inv] using congrFun h (tau l)
  funext b
  simp only [relabel,atom,iffEq]

private theorem sumSides {M : Type} [AddCommMonoid M] (g : Bool -> M) (s : Bool) :
    univ.sum g = g s + g (!s) := by cases s <;> simp [add_comm]

private def exceptionalSet {R : Nat} {C : Type}
    (f : Index q L R C -> Label q L v -> Prop) (s : Bool) (a : Prod (Fin R) C) :
    Finset (Fin (2*v)) := univ.filter fun x => f (s,.inr a.1,a.2) (.inr x)

private def exceptionalCounts {R : Nat} {C : Type} [Fintype C]
    (f : Index q L R C -> Label q L v -> Prop) (s : Bool) : Vec (Fin (2*v)) :=
  freq (exceptionalSet f s)

private theorem special_eq {R : Nat} {C : Type} {f : Index q L R C -> Label q L v -> Prop}
    {s : Bool} (a : Prod (Fin R) C)
    (h : forall t i b, f (s,.inr a.1,a.2) (.inl (t,i,b)) <-> t = false) :
    f (s,.inr a.1,a.2) = special (exceptionalSet f s a) := by
  funext x
  apply propext
  cases x with
  | inl z => exact h _ _ _
  | inr x => simp [special, exceptionalSet]

private theorem exception_pure {R : Nat} {C : Type} [Fintype C] [DecidableEq C]
    {f : Index q L R C -> Label q L v -> Prop} {s : Bool} (pat : Pattern n f)
    (ord : forall a : Prod (Fin R) C, forall t i b,
      f (s,.inr a.1,a.2) (.inl (t,i,b)) <-> t = false)
    (total : q*L+v = n) : Pure v (exceptionalCounts f s) := by
  apply freq_pure
  intro a
  have h := rowCard pat (s,.inr a.1,a.2)
  rw [special_eq a (ord a)] at h
  change (grow q L (exceptionalSet f s a)).card = n at h
  rw [grow_card] at h
  omega

private theorem exceptional_pos {R : Nat} {C : Type} [Fintype C]
    (f : Index q L R C -> Label q L v -> Prop) (s : Bool) (S : Finset (Fin (2*v))) :
    0 <= exceptionalCounts f s S := by
  simp only [exceptionalCounts, freq, Finset.sum_apply, basis]
  exact sum_nonneg (fun a _ => by split <;> decide)

private theorem exceptional_mass {R : Nat} {C : Type} [Fintype C]
    (f : Index q L R C -> Label q L v -> Prop) (s : Bool) :
    mass (exceptionalCounts f s) <= R*Fintype.card C := by
  apply (mass_sum _).trans
  simp

private theorem sumPartition {M : Type} [AddCommMonoid M] {R : Nat} {C : Type} [Fintype C]
    (h : Index q L R C -> M) (s : Bool) :
    univ.sum h = (univ.sum fun p : Ordinary q L C => h (p.2.1,.inl (p.1,p.2.2.1),p.2.2.2)) +
      ((univ.sum fun a : Prod (Fin R) C => h (s,.inr a.1,a.2)) +
        univ.sum fun a : Prod (Fin R) C => h (!s,.inr a.1,a.2)) := by
  rw [<- (partition (q:=q) (L:=L) (R:=R) (C:=C)).sum_comp h, Fintype.sum_sum_type]
  congr 1
  exact (Fintype.sum_prod_type (fun a : Start.Special R C => h (a.1,.inr a.2.1,a.2.2))).trans
    (sumSides _ s)

private theorem collect {R : Nat} {C : Type} [Fintype C]
    (a : Labels q L v) (f : Index q L R C -> Label q L v -> Prop) (s rev : Bool)
    (S : Fin q -> Family (Fin L) C) (mate : Equiv.Perm (Prod (Fin R) C))
    (ord : forall i t b c, f (t,.inl (i,b),c) =
      if rev then (fun x => Not (ordinary i t b (S i t b c) x)) else ordinary i t b (S i t b c))
    (ex : forall a : Prod (Fin R) C, forall t i b,
      f (s,.inr a.1,a.2) (.inl (t,i,b)) <-> t = false)
    (rot : forall z : Prod (Fin R) C, forall x,
      f (!s,.inr (mate z).1,(mate z).2) x <-> f (s,.inr z.1,z.2) (a.tau x)) :
    defect f = (if rev then -groups (fun i => counts (S i)) else groups (fun i => counts (S i))) +
      (extra (exceptionalCounts f s) + relabel a.tau (extra (exceptionalCounts f s))) := by
  rw [defect_atoms, sumPartition _ s]
  congr 1
  . rw [groups_count]
    cases rev <;> simp only [ord, Bool.false_eq_true, ite_false, ite_true, atom_neg, sum_neg_distrib]
  . rw [<- Equiv.sum_comp mate (fun z => atom (f (!s,.inr z.1,z.2)))]
    have first (z : Prod (Fin R) C) : f (s,.inr z.1,z.2) = special (exceptionalSet f s z) :=
      special_eq z (ex z)
    have other (z : Prod (Fin R) C) : f (!s,.inr (mate z).1,(mate z).2) =
        fun x => special (exceptionalSet f s z) (a.tau x) := by
      rw [<- first]
      funext x
      exact propext (rot z x)
    simp only [first, other, exceptionalCounts, freq, extra_sum, extra_basis,
      <- relabel_atom _ a.free.1]
    congr 1
    funext p
    simp [relabel, Finset.sum_apply]

private theorem evenSum {I : Type} (t : Finset I) (g : I -> Int)
    (h : forall i, Membership.mem t i -> Even (g i)) : Even (t.sum g) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

private theorem sum_relabel {X I : Type} (tau : Equiv.Perm X) (t : Finset I) (g : I -> Counts X) :
    relabel tau (t.sum g) = t.sum (fun i => relabel tau (g i)) := by
  funext f
  simp only [relabel, Finset.sum_apply]

private theorem wide_defect_relabel {l Q : Nat} {C : Type} [Fintype C]
    (f : First Q l u) (half : 2*l = L) (lay : Layout L J v) (el : Even L) (ej : Even J) :
    let a := (initialLabels (q:=q) lay)
    let first := sees (wideRel (missing f (pairPosition half))) (lay.firstCol (C:=C) (q:=q))
    relabel a.tau (defect first) = defect first := by
  dsimp only
  rw [defect_atoms, sum_relabel]
  simp_rw [relabel_atom _ (initialLabels lay).free.1]
  have eq (i : Index q L L C) :
      (fun x => sees (wideRel (missing f (pairPosition half))) lay.firstCol i
        ((initialLabels lay).tau x)) =
      sees (wideRel (missing f (pairPosition half))) lay.firstCol (flipWide el ej C i) := by
    funext x
    apply propext
    have h := wide_seen_rotate f half lay el ej i ((initialLabels lay).tau x)
    rw [(initialLabels lay).free.1] at h
    exact h.symm
  simp_rw [eq]
  exact Equiv.sum_comp (flipWide el ej C)
    (fun i : Index q L L C => atom (sees (wideRel (missing f (pairPosition half))) lay.firstCol i))

private theorem wide_defect_double {C : Type} [Fintype C]
    (lay : Layout L J v) (M : Fin L -> Finset (Fin L)) :
    let F := sees (wideRel M) (lay.firstCol (q:=q) (C:=C))
    defect (sees (wideRel M) (lay.firstCol (q:=q) (C:=Sum C C))) = defect F + defect F := by
  dsimp only
  let p (s : Bool) (x : Place q L L) (y : Label q L v) :=
    (Exists fun a => lay.first s a = y /\ edge M x a) \/ lay.first (!s) x = y
  have eq {A : Type} (s : Bool) (x : Place q L L) (c : A) :
      sees (wideRel M) lay.firstCol (s,x,c) = p s x := by
    funext y
    exact propext (wideSeen lay M s x c y)
  simp only [defect_atoms, Fintype.sum_prod_type, Fintype.sum_sum_type, eq, sum_add_distrib]

private theorem wide_even {C : Type} [Fintype C]
    (lay : Layout L J v) (M : Fin L -> Finset (Fin L)) (ec : Even (Fintype.card C))
    (S : Finset (Fin (2*v))) :
    Even (exceptionalCounts (sees (wideRel M) (lay.firstCol (q:=q) (C:=C))) false S) := by
  let E (i : Fin L) := univ.filter fun y : Fin (2*v) =>
    (Exists fun a => lay.first false a = Sum.inr y /\ edge M (.inr i : Place q L L) a) \/
      lay.first true (.inr i : Place q L L) = Sum.inr y
  have eq (a : Prod (Fin L) C) :
      exceptionalSet (sees (wideRel M) (lay.firstCol (q:=q))) false a = E a.1 := by
    ext y
    simp only [exceptionalSet, E, mem_filter, mem_univ, true_and, wideSeen, Bool.not_false]
  simp only [exceptionalCounts, freq, Finset.sum_apply, Fintype.sum_prod_type, eq,
    sum_const, card_univ, nsmul_eq_mul]
  exact evenSum _ _ (fun i _ => (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_right _)

private theorem realizePattern {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {f : I -> X -> Prop} (p : Pattern n f) : Realizes n (Fintype.card I) (defect f) := by
  let e : Equiv (Fin (Fintype.card I)) I := Fintype.equivOfCardEq (by simp)
  refine Exists.intro (fun i => f (e i)) (And.intro (p.reindex e (fun _ _ => Iff.rfl)) ?_)
  funext S
  unfold defect
  exact e.sum_comp (fun i => (if f i = S then (1 : Int) else 0) -
    if (fun x => Not (f i x)) = S then 1 else 0)

private theorem markSigned {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {tau : Equiv.Perm X} {f : I -> X -> Prop} (p : SignedPattern n tau f) (hn : 0 < n) :
    Marked n p.lab f :=
  Marked.mk (Exists.intro p.W (Exists.intro p.lab (And.intro p.gram (And.intro p.entry p.hits))))
    (hits_of_columns hn p.gram p.hits)

private theorem realizeSigned {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {tau : Equiv.Perm X} {f : I -> X -> Prop} (p : SignedPattern n tau f) :
    Realized n (Fintype.card I) tau (defect f) :=
  Exists.intro I (Exists.intro _ (Exists.intro _ (Exists.intro f
    (And.intro rfl (And.intro rfl (Nonempty.intro p))))))

private theorem indicator_eq_ind (p : Prop) [Decidable p] : (if p then (1 : Int) else 0) = ind p := by
  by_cases hp : p <;> simp [ind,hp]

private theorem leafCount {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (s : Bool) (a b : Place q L J) :
    (univ.sum fun c => ind (Exists fun d => T.F s (a,c) (b,d) <> 0)) =
    univ.sum fun c => univ.sum fun d => ind (T.F s (a,c) (b,d) <> 0) := by
  apply sum_congr rfl
  intro c _
  unfold ind
  split
  next h =>
    cases h with | intro d hd =>
    rw [sum_eq_single_of_mem d (mem_univ d), ite_eq_left hd]
    intro j _ ne
    exact ite_eq_right (fun hj => ne (T.uniq s (a,c) b j d hj hd))
  next h =>
    exact (sum_eq_zero fun j _ => ite_eq_right (fun hj => h (Exists.intro j hj))).symm

private theorem thin_diagonal (zero : z.C = 0) (r : Shift q L J w z.offset)
    {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R) (s : Bool) (a : Place q L J) :
    Even (univ.sum fun c => ind (Exists fun d => (thin z r conf).F s (a,c) (a,d) <> 0)) := by
  rw [leafCount]
  simp_rw [thin_same z zero r conf, diagonal_support z zero r]
  have one (c : Sum z.Grid z.Grid) :
      (univ.sum fun d => ind (c = d /\ z.X c c <> 0)) = ind (z.X c c <> 0) := by
    rw [sum_eq_single_of_mem c (mem_univ c)]
    . simp [ind]
    . intro d _ ne
      simp [ind, Ne.symm ne]
  simp_rw [one]
  rw [Fintype.sum_sum_type]
  simp only [x_diag_channels]
  exact Even.add_self _

private theorem thin_symmetric_count (zero : z.C = 0) (r : Shift q L J w z.offset)
    {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R) (a b : Place q L J) :
    (univ.sum fun c => ind (Exists fun d => (thin z r conf).F true (a,c) (b,d) <> 0)) =
    univ.sum fun c => ind (Exists fun d => (thin z r conf).F true (b,c) (a,d) <> 0) := by
  rw [leafCount, leafCount, sum_comm]
  have tr (c d : Sum z.Grid z.Grid) :
      (thin z r conf).F true (a,c) (b,d) <> 0 <-> (thin z r conf).F true (b,d) (a,c) <> 0 := by
    have h := (thin z r conf).flip (a,c) (b,d)
    simpa only [thin_same z zero r conf true, thin_same z zero r conf false] using h
  simp_rw [tr]

private def leaf {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (s : Bool) (a : Prod (Fin J) C) (j : Fin J) : Prop :=
  Exists fun d => T.F s (.inr a.1,a.2) (.inr j,d) <> 0

private theorem exceptionalLeaf {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (hk : 0 < k) (s : Bool) : Marked k Prod.fst (leaf T s) := by
  let emb (a : Prod (Fin J) C) : Lane q L J C := (.inr a.1,a.2)
  let V := (T.F s).submatrix emb emb
  have eq (a : Prod (Fin J) C) (i : Fin q) (b : Fin L) (c : C) :
      T.F s (emb a) (.inl (i,b),c) = 0 := by
    by_contra h
    have hn := T.block s _ _ h
    simp [emb,group] at hn
  have gram : V*V^T = (k : Real) .* (1 : Mat (Prod (Fin J) C)) := by
    ext a b
    have h := congrArg (fun M : Mat (Lane q L J C) => M (emb a) (emb b)) (T.gram s)
    simp only [Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type, Fintype.sum_sum_type,
      eq, zero_mul, sum_const_zero, zero_add] at h
    simpa [V, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, emb, Prod.ext_iff] using h
  have distinct : Distinct (fun a b => V a b <> 0) Prod.fst := by
    intro a b c hb hc e
    apply Prod.ext e
    exact T.uniq s (emb a) (.inr c.1) b.2 c.2 (by simpa [V, emb, e] using hb) hc
  have h := markMatrix hk (fun i j => T.entry s (emb i) (emb j)) gram (Equiv.refl _)
    (fun _ _ => Iff.rfl) distinct
  have ee : sees (fun a b => V a b <> 0) Prod.fst = leaf T s := by
    funext a j
    apply propext
    constructor
    . rintro h
      cases h with | intro b hb =>
      exact Exists.intro b.2 (by simpa [V,emb,hb.1] using hb.2)
    . rintro h
      cases h with | intro c hc =>
      exact Exists.intro (j,c) (And.intro rfl hc)
  change Marked k Prod.fst (sees (fun a b => V a b <> 0) Prod.fst) at h
  rwa [ee] at h

private theorem exceptional_leaf_point {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (hk : 0 < k) (ec : Even (Fintype.card C)) (j : Fin J) :
    Even (univ.sum fun a : Prod (Fin J) C => ind (leaf T true a j)) := by
  have h := (exceptionalLeaf T hk true).hits j
  have c : (univ.filter fun a : Prod (Fin J) C => a.1 = j).card = Fintype.card C := by
    rw [show (univ.filter fun a : Prod (Fin J) C => a.1 = j) =
      ({j} : Finset (Fin J)).product (univ : Finset C) by
        ext a
        cases a
        simp [eq_comm]]
    simp
  rw [c] at h
  simp only [ind, <- sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h, Nat.cast_mul]
  exact (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_right _

private theorem exceptional_leaf_pair {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (hk : 0 < k) (ec : Even (Fintype.card C)) (i j : Fin J) :
    Even (univ.sum fun a : Prod (Fin J) C => ind (leaf T true a i /\ leaf T true a j)) := by
  by_cases h : i = j
  . subst j
    simpa [ind] using exceptional_leaf_point T hk ec i
  . simpa only [indicator_eq_ind] using even_hits hk (exceptionalLeaf T hk true).pat h

private theorem thin_seen_small {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (b : Bool) (a : Prod (Fin J) C)
    (j : Fin J) :
    sees T.rel lay.secondCol (true,.inr a.1,a.2) (.inr (lay.thin b j)) <->
    if b then leaf T true a j else a.1 <> j := by
  rw [T.seenEq]
  cases b <;> simp [Layout.second, Sum.exists, lay.thin_eq, leaf, eq_comm]

private theorem thin_seen_shared {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (b : Bool) (a : Prod (Fin J) C)
    (j : Fin v) (big : J <= j.val) :
    Not (sees T.rel lay.secondCol (true,.inr a.1,a.2) (.inr (exceptionalFrame lay (b,j)))) := by
  have ht := lay.total
  have hs := lay.small
  have hj := j.isLt
  have xval : (exceptionalFrame lay (b,j)).val = J+2*(j.val-J)+b.toNat := by
    change (frameIndex lay (b,j)).val = _
    simp [frameIndex, Nat.not_lt.mpr big]
  have miss (s : Bool) (i : Fin J) : lay.thin s i <> exceptionalFrame lay (b,j) := by
    intro e
    have hi := i.isLt
    have ee := congrArg Fin.val e
    rw [xval] at ee
    cases s <;> cases b <;> simp [Layout.thin] at ee <;> omega
  rw [T.seenEq]
  simp [Layout.second, Sum.exists, miss]

private abbrev thinCounts {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) : Vec (Fin (2*v)) :=
  exceptionalCounts (sees T.rel lay.secondCol) true

/- In this half, the false labels are dense and the true labels are
sparse. A shared label appears in neither block. -/
private theorem thin_points {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (hk : 0 < k) (ec : Even (Fintype.card C))
    (x : Fin (2*v)) : Even (deg (thinCounts T lay) x) := by
  cases (exceptionalFrame lay).surjective x with | intro p h =>
  cases p with | mk s i =>
  rw [<- h]
  simp only [thinCounts, exceptionalCounts, freq_deg, exceptionalSet, mem_filter, mem_univ,
    true_and, indicator_eq_ind]
  by_cases small : i.val < J
  . let j : Fin J := Fin.mk i.val small
    have e : exceptionalFrame lay (s,i) = lay.thin s j := frame_thin lay s j
    rw [e]
    simp_rw [thin_seen_small T lay]
    cases s
    . simp only [Bool.false_eq_true, ite_false, Fintype.sum_prod_type, sum_const, card_univ,
        nsmul_eq_mul]
      exact evenSum _ _ (fun i _ => (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_right _)
    . simpa only [ite_true] using exceptional_leaf_point T hk ec j
  . simp [thin_seen_shared T lay s _ i (Nat.le_of_not_gt small), ind]

private theorem thin_pairs_same {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (hk : 0 < k) (ec : Even (Fintype.card C))
    (s : Bool) (i j : Fin v) :
    Even (codeg (thinCounts T lay) (exceptionalFrame lay (s,i)) (exceptionalFrame lay (s,j))) := by
  simp only [thinCounts, exceptionalCounts, freq_codeg, exceptionalSet, mem_filter, mem_univ,
    true_and, indicator_eq_ind]
  by_cases hi : i.val < J
  . by_cases hj : j.val < J
    . let a : Fin J := Fin.mk i.val hi
      let b : Fin J := Fin.mk j.val hj
      rw [show exceptionalFrame lay (s,i) = lay.thin s a from frame_thin lay s a,
        show exceptionalFrame lay (s,j) = lay.thin s b from frame_thin lay s b]
      simp_rw [thin_seen_small T lay]
      cases s
      . simp only [Bool.false_eq_true, ite_false, Fintype.sum_prod_type, sum_const, card_univ,
          nsmul_eq_mul]
        exact evenSum _ _ (fun i _ => (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_right _)
      . simpa only [ite_true] using exceptional_leaf_pair T hk ec a b
    . simp [thin_seen_shared T lay s _ j (Nat.le_of_not_gt hj), ind]
  . simp [thin_seen_shared T lay s _ i (Nat.le_of_not_gt hi), ind]

private theorem thin_cross_shared {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (i j : Fin v)
    (big : J <= i.val \/ J <= j.val) : cross (exceptionalFrame lay) (thinCounts T lay) i j = 0 := by
  simp only [cross, thinCounts, exceptionalCounts, freq_codeg, exceptionalSet, mem_filter, mem_univ,
    true_and]
  cases big with
  | inl h => simp [thin_seen_shared T lay false _ i h]
  | inr h => simp [thin_seen_shared T lay true _ j h]

/- Subtract the rows that omit the dense label from the total for the
sparse label. The subtracted count is an entry of the sparse incidence
matrix. -/
private theorem thin_cross_formula {C : Type} [Fintype C] [DecidableEq C] {k : Nat}
    (T : Thin q L J k C) (lay : Layout L J v) (i j : Fin J) :
    codeg (thinCounts T lay) (lay.thin false i) (lay.thin true j) =
      (univ.sum fun a : Prod (Fin J) C => ind (leaf T true a j)) -
        univ.sum fun c => ind (leaf T true (i,c) j) := by
  simp only [thinCounts, exceptionalCounts, freq_codeg, indicator_eq_ind, exceptionalSet, mem_filter,
    mem_univ, true_and, thin_seen_small T lay, Bool.false_eq_true, ite_false, ite_true]
  have cut (a : Prod (Fin J) C) : ind (a.1 <> i /\ leaf T true a j) =
      ind (leaf T true a j) - if a.1 = i then ind (leaf T true a j) else 0 := by
    by_cases e : a.1 = i <;> simp [ind,e]
  simp_rw [cut, sum_sub_distrib]
  congr 1
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
  . simp
  . intro j _ ne
    simp [ne]

private theorem thin_cross_diag (zero : z.C = 0) (r : Shift q L J w z.offset)
    (lay : Layout L J v) {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R)
    (ec : Even (Fintype.card (Sum z.Grid z.Grid))) (i : Fin v) :
    Even (cross (exceptionalFrame lay) (thinCounts (thin z r conf) lay) i i) := by
  by_cases hi : i.val < J
  . let a : Fin J := Fin.mk i.val hi
    rw [cross, show exceptionalFrame lay (false,i) = lay.thin false a from frame_thin lay false a,
      show exceptionalFrame lay (true,i) = lay.thin true a from frame_thin lay true a,
      thin_cross_formula]
    exact (exceptional_leaf_point _ (Nat.succ_pos u) ec a).sub
      (thin_diagonal z zero r conf true (.inr a))
  . rw [thin_cross_shared _ _ _ _ (Or.inl (by omega))]
    simp

private theorem thin_cross_symm (zero : z.C = 0) (r : Shift q L J w z.offset)
    (lay : Layout L J v) {P R : Mat (Fin w)} {p : Real} (conf : ConferenceBlocks p P R)
    (ec : Even (Fintype.card (Sum z.Grid z.Grid))) (i j : Fin v) :
    let c := cross (exceptionalFrame lay) (thinCounts (thin z r conf) lay)
    Even (c i j - c j i) := by
  dsimp only
  by_cases hi : i.val < J
  . by_cases hj : j.val < J
    . let a : Fin J := Fin.mk i.val hi
      let b : Fin J := Fin.mk j.val hj
      simp only [cross, show exceptionalFrame lay (false,i) = lay.thin false a from frame_thin lay false a,
        show exceptionalFrame lay (true,i) = lay.thin true a from frame_thin lay true a,
        show exceptionalFrame lay (false,j) = lay.thin false b from frame_thin lay false b,
        show exceptionalFrame lay (true,j) = lay.thin true b from frame_thin lay true b,
        thin_cross_formula]
      have sam : (univ.sum fun c => ind (leaf (thin z r conf) true (a,c) b)) =
          univ.sum fun c => ind (leaf (thin z r conf) true (b,c) a) :=
        thin_symmetric_count z zero r conf (.inr a) (.inr b)
      rw [sam, sub_sub_sub_cancel_right]
      exact (exceptional_leaf_point _ (Nat.succ_pos u) ec b).sub
        (exceptional_leaf_point _ (Nat.succ_pos u) ec a)
    . rw [thin_cross_shared _ _ _ _ (Or.inr (by omega)),
        thin_cross_shared _ _ _ _ (Or.inl (by omega)), sub_zero]
      simp
  . rw [thin_cross_shared _ _ _ _ (Or.inl (by omega)),
      thin_cross_shared _ _ _ _ (Or.inr (by omega)), sub_zero]
    simp

private theorem deg_add' {X : Type} [Fintype X] [DecidableEq X] (a b : Vec X) (x : X) :
    deg (a+b) x = deg a x + deg b x := by
  simp only [deg, Pi.add_apply, <- sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

private theorem codeg_add' {X : Type} [Fintype X] [DecidableEq X] (a b : Vec X) (x y : X) :
    codeg (a+b) x y = codeg a x y + codeg b x y := by
  simp only [codeg, Pi.add_apply, <- sum_add_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

private theorem even_margins {g : Vec (Fin (2*v))} (a : Frame v) (pure : Pure v g)
    (pt : forall x, Even (deg g x))
    (same : forall i j, Even (codeg g (a (false,i)) (a (false,j)))) (i : Fin v) :
    Even (univ.sum (cross a g i)) := by
  let x := a (false,i)
  have h : (univ.sum fun y => codeg g x y) = (v : Int) * deg g x := by
    simp only [codeg, deg, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    by_cases hx : Membership.mem S x
    . simp only [hx, true_and, ite_true, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      by_cases h0 : g S = 0
      . simp [h0]
      . rw [pure S h0]
    . simp [hx]
  rw [<- a.sum_comp (fun y => codeg g x y), Fintype.sum_prod_type, sumSides _ false] at h
  change (univ.sum fun j => codeg g x (a (false,j))) + univ.sum (cross a g i) = _ at h
  have he := ((pt x).mul_left (v : Int)).sub (evenSum univ _ (fun j _ => same i j))
  rwa [<- h, add_sub_cancel_left] at he

private theorem marked_count {I X : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
    {f : I -> X -> Prop} {lab : I -> X} (h : Marked n lab f) (x : X) :
    (univ.sum fun i => ind (f i x)) = (univ.filter fun j => lab j = x).card * (n : Int) := by
  simpa only [ind, <- sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.cast_mul] using
    (show ((univ.filter (fun i => f i x)).card : Int) =
      (((univ.filter fun j => lab j = x).card * n : Nat) : Int) by exact_mod_cast h.hits x)

private theorem count_slice {R : Nat} {C : Type} [Fintype C]
    (f : Index q L R C -> Label q L v -> Prop) (s : Bool) (x : Fin (2*v)) :
    (univ.sum fun a : Prod (Fin R) C => ind (f (s,.inr a.1,a.2) (.inr x))) =
      deg (exceptionalCounts f s) x := by
  simp only [exceptionalCounts, freq_deg, exceptionalSet, mem_filter, mem_univ, true_and,
    indicator_eq_ind]

/- The two ordinary families contribute one hit per address. Subtract
these hits from the column count, then use the exceptional action on
the opposite halves. -/
private theorem exceptional_halves {C : Type} [Fintype C] [DecidableEq C]
    (lay : Layout L J v) (total : q*L+v = n)
    (A : Index q L L C -> Label q L v -> Prop) (B : Index q L J C -> Label q L v -> Prop)
    (ma : Marked n lay.firstCol A) (mb : Marked n lay.secondCol B)
    (compl : forall (a : Ordinary q L C) (x : Fin (2*v)),
      B (a.2.1,.inl (a.1,a.2.2.1),a.2.2.2) (.inr x) <->
        Not (A (a.2.1,.inl (a.1,a.2.2.1),a.2.2.2) (.inr x)))
    (mateA : Equiv.Perm (Prod (Fin L) C)) (mateB : Equiv.Perm (Prod (Fin J) C))
    (rotA : forall a : Prod (Fin L) C, forall x,
      A (true,.inr (mateA a).1,(mateA a).2) x <-> A (false,.inr a.1,a.2) ((initialLabels lay).tau x))
    (rotB : forall a : Prod (Fin J) C, forall x,
      B (false,.inr (mateB a).1,(mateB a).2) x <-> B (true,.inr a.1,a.2) ((initialLabels lay).tau x))
    (i : Fin v) :
    let G := exceptionalCounts A false + exceptionalCounts B true
    deg G (exceptionalFrame lay (false,i)) + deg G (exceptionalFrame lay (true,i)) = univ.sum G := by
  dsimp only
  let x := exceptionalFrame lay (false,i)
  let y := exceptionalFrame lay (true,i)
  have ab : (univ.sum fun i => ind (A i (.inr x))) + (univ.sum fun i => ind (B i (.inr x))) =
      (univ.filter fun j => lay.firstCol (C:=C) j = (.inr x : Label q L v)).card * (n : Int) +
        (univ.filter fun j => lay.secondCol (C:=C) j = (.inr x : Label q L v)).card * (n : Int) := by
    rw [marked_count ma, marked_count mb]
  rw [<- add_mul, <- Nat.cast_add, lay.multiplicity] at ab
  rw [sumPartition _ false, sumPartition _ true] at ab
  simp only [Bool.not_false, Bool.not_true] at ab
  rw [<- Equiv.sum_comp mateA (fun a => ind (A (true,.inr a.1,a.2) (.inr x))),
    <- Equiv.sum_comp mateB (fun a => ind (B (false,.inr a.1,a.2) (.inr x)))] at ab
  have act : (initialLabels (q:=q) lay).tau (.inr x) = .inr y := (initialLabels lay).exc false i
  simp_rw [rotA, rotB, act, count_slice] at ab
  have common :
      (univ.sum fun a : Ordinary q L C => ind (A (a.2.1,.inl (a.1,a.2.2.1),a.2.2.2) (.inr x))) +
      (univ.sum fun a : Ordinary q L C => ind (B (a.2.1,.inl (a.1,a.2.2.1),a.2.2.2) (.inr x))) =
        (Fintype.card (Ordinary q L C) : Int) := by
    rw [<- sum_add_distrib]
    simp_rw [compl]
    have both (p : Prop) : ind p + ind (Not p) = 1 := by by_cases h : p <;> simp [h, ind]
    simp [both]
  rw [show forall (a b c d : Int), a+b+(c+d) = (a+c)+(b+d) by intros; abel, common] at ab
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, Ordinary] at ab
  let a := exceptionalCounts A false
  let b := exceptionalCounts B true
  change deg (a+b) x + deg (a+b) y = univ.sum (fun S => a S+b S)
  have sa : univ.sum a = (L : Int)*Fintype.card C := by
    simpa only [a, exceptionalCounts, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      freq_total (exceptionalSet A false)
  have sb : univ.sum b = (J : Int)*Fintype.card C := by
    simpa only [b, exceptionalCounts, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      freq_total (exceptionalSet B true)
  rw [deg_add', deg_add', sum_add_distrib, sa, sb]
  have hc : (q : Int)*(L : Int) + v = n := by exact_mod_cast total
  have ht : (L : Int)+J = 2*v := by exact_mod_cast lay.total
  linarith [congrArg (fun t : Int => 2*(Fintype.card C : Int)*t) hc,
    congrArg (fun t : Int => (Fintype.card C : Int)*t) ht]

set_option maxHeartbeats 1000000 in
theorem start : StartGoal := by
  intro pair add x k n e u Q _ pk h log sq
  let L := D k*e
  let q := Q-1
  let l := L/2
  let j := l-u
  let J := 2*j
  let v := L-u
  have pos := h.prime.two_le
  have hn : 0 < n := by omega
  have hu : 2 <= u := by
    have hu := h.small
    have hg : 0 < g k := by unfold g; positivity
    have hG : 0 < G k := by unfold G; positivity
    have hprod : 0 < g k*(G k)^2 := by positivity
    nlinarith
  have room : 100*(u+1) <= L := h.room
  have half : 2*l = L := h.half
  have qc : q+1 = Q := by have := h.positive; unfold q; omega
  have whole : q*L+L = n+u := by rw [<- Nat.succ_mul, Nat.succ_eq_add_one, qc]; exact h.order
  have total : q*L+v = n := by unfold v; omega
  cases h.first pk with | intro first =>
  cases h.paley with | intro w hw =>
  cases hw.2.2 with | intro P hp =>
  cases hp with | intro R conf =>
  cases sq with | intro r sq =>
  cases sq with | intro s sq =>
  cases sq with | intro t eq =>
  cases threeFactors hu log h.logRoom room eq with | intro z zero =>
  let C := Sum z.Grid z.Grid
  let d := z.a*z.b*z.c*z.d
  have nc : Fintype.card C = 2*d := by simp [C, Squares.Grid, d]; ring
  have ec : Even (Fintype.card C) := by rw [nc]; exact even_two_mul _
  have el : Even L := by rw [<- half]; exact even_two_mul _
  have ej : Even J := even_two_mul _
  have order : q*l+j = w := by
    have scale : 2*(q*l) = q*L := by rw [<- half]; ring
    unfold j
    have := hw.1
    omega
  let lay : Layout L J v := Layout.mk (by unfold J j v; omega) (by unfold J j; omega)
  let labels := initialLabels (q:=q) lay
  let p := pairPosition half
  let M := missing first p
  let A := sees (wideRel M) (lay.firstCol (q:=q) (C:=C))
  let r := shifts z.offset z.offset_lt (show j <= l by unfold j; omega)
    half (rfl : 2*j = J) order
  let T := thin z r conf
  let B := sees T.rel lay.secondCol
  let equ : Equiv (Option (Fin q)) (Fin Q) := Fintype.equivOfCardEq (by simp [qc])
  have ma : Marked n lay.firstCol A := markWide lay hn first (h.firstWeight first) equ p
  let sb := secondSigned z zero h r lay conf
  have mb : Marked n lay.secondCol B := markSigned sb hn
  have ms (a b : Fin L) : Membership.mem (M a) b <-> Membership.mem (M b) a := by
    have e := congrArg (fun W : Sq (Prod (Fin l) (Fin 2)) => W (p a) (p b))
      (first.pair.skew.kron symW).tr
    change (first.T *K W2) (p b) (p a) = -((first.T *K W2) (p a) (p b)) at e
    simp only [M, missing, mem_filter, mem_univ, true_and, e, neg_eq_zero]
  have mc (b : Fin L) : (M b).card = u+1 := by
    have e := zero_count (first.pair.skew.toWeight.kron symW.toWeight) p (p b)
    have ou := h.oddU
    rw [Nat.odd_iff] at ou
    change (M b).card + (2*l-u-1)/2*2 = L at e
    omega
  let S : Fin q -> Family (Fin L) C := fun _ _ b _ => M b
  let f : Fin q -> Arrays (Fin L) := fun i => counts (S i) - counts (T.sets i)
  let GA := exceptionalCounts A false
  let GB := exceptionalCounts B true
  let G := GA+GB
  let mate := Equiv.prodCongr (widePermutation el ej) (Equiv.refl C)
  have ao (i : Fin q) (s : Bool) (b : Fin L) (c : C) :
      A (s,.inl (i,b),c) = ordinary i s b (S i s b c) := wideOrd lay M i s b c
  have bo (i : Fin q) (s : Bool) (b : Fin L) (c : C) :
      B (s,.inl (i,b),c) = fun x => Not (ordinary i s b (T.sets i s b c) x) := T.ord lay i s b c
  have ae (a : Prod (Fin L) C) (s : Bool) (i : Fin q) (b : Fin L) :
      A (false,.inr a.1,a.2) (.inl (s,i,b)) <-> s = false := wideExc lay M _ _ _ _ _ _
  have be (a : Prod (Fin J) C) (s : Bool) (i : Fin q) (b : Fin L) :
      B (true,.inr a.1,a.2) (.inl (s,i,b)) <-> s = false := T.exc lay true _ _ _ _ _
  have ar (a : Prod (Fin L) C) (x : Label q L v) :
      A (true,.inr (mate a).1,(mate a).2) x <-> A (false,.inr a.1,a.2) (labels.tau x) := by
    have h := wide_seen_rotate first half lay el ej (false,.inr a.1,a.2) (labels.tau x)
    rw [labels.free.1] at h
    exact h
  have br (a : Prod (Fin J) C) (x : Label q L v) :
      B (false,.inr a.1,a.2) x <-> B (true,.inr a.1,a.2) (labels.tau x) := by
    have h := second_seen_rotate z zero r lay conf true (.inr a.1) a.2 (labels.tau x)
    rw [labels.free.1] at h
    exact h
  have goodF (i : Fin q) : Good (u+1) (8*d*L) (f i) := by
    simpa only [Fintype.card_fin] using good (common mc ms ec) (T.regular (Nat.succ_pos u) i) nc
  have equalF (i : Fin q) : f i false = f i true := by
    funext b
    have eq : T.sets i false b = T.sets i true b := by
      funext c
      ext a
      simp only [Thin.mem, T, thin_same z zero r conf]
    change freq (fun _ : C => M b) - freq (T.sets i false b) =
      freq (fun _ : C => M b) - freq (T.sets i true b)
    rw [eq]
  have diagF (i : Fin q) (b : Fin L) : Even (deg (f i false b) b) := by
    change Even (deg (counts (S i) false b - counts (T.sets i) false b) b)
    rw [deg_diff]
    apply Even.sub
    . simp only [counts, freq_deg, S, sum_const, card_univ, nsmul_eq_mul]
      exact (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_right _
    . simpa only [counts, freq_deg, Thin.mem, Thin.pick, indicator_eq_ind] using
        thin_diagonal z zero r conf false (.inl (i,b))
  have pureG : Pure v G := (exception_pure ma.pat ae total).add (exception_pure mb.pat be total)
  have evenA (S : Finset (Fin (2*v))) : Even (GA S) := wide_even lay M ec S
  have evenPtA (x : Fin (2*v)) : Even (deg GA x) := by
    unfold deg
    exact evenSum univ _ (fun S _ => by split <;> simp [evenA])
  have evenPrA (x y : Fin (2*v)) : Even (codeg GA x y) := by
    unfold codeg
    exact evenSum univ _ (fun S _ => by split <;> simp [evenA])
  have one : OneSide labels.frame G := by
    refine OneSide.mk pureG ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    . intro S
      exact add_nonneg (exceptional_pos A false S) (exceptional_pos B true S)
    . change Even (univ.sum (fun S => GA S+GB S))
      rw [sum_add_distrib]
      apply (evenSum _ _ (fun S _ => evenA S)).add
      simp only [GB, exceptionalCounts, freq_total, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      exact (show Even (Fintype.card C : Int) by exact_mod_cast ec).mul_left _
    . intro x
      rw [show G = GA+GB from rfl, deg_add']
      exact (evenPtA x).add (thin_points T lay (Nat.succ_pos u) ec x)
    . intro i
      exact exceptional_halves lay total A B ma mb (fun a x => by
        rw [ao, bo]
        exact Iff.rfl) mate (Equiv.refl _) ar br i
    . intro s i j
      rw [show G = GA+GB from rfl, codeg_add']
      exact (evenPrA _ _).add (thin_pairs_same T lay (Nat.succ_pos u) ec s i j)
    . intro i
      rw [cross, show G = GA+GB from rfl, codeg_add']
      exact (evenPrA _ _).add (thin_cross_diag z zero r lay conf ec i)
    . intro i j
      simp only [cross, G, codeg_add']
      rw [show forall a b c d : Int, a+b-(c+d) = (a-c)+(b-d) by intros; abel]
      exact ((evenPrA _ _).sub (evenPrA _ _)).add (thin_cross_symm z zero r lay conf ec i j)
    . intro i
      apply even_margins labels.frame pureG
      . intro x
        rw [show G = GA+GB from rfl, deg_add']
        exact (evenPtA x).add (thin_points T lay (Nat.succ_pos u) ec x)
      . intro i j
        rw [show G = GA+GB from rfl, codeg_add']
        exact (evenPrA _ _).add (thin_pairs_same T lay (Nat.succ_pos u) ec false i j)
  refine Exists.intro d (And.intro z.odd (And.intro z.size (Nonempty.intro
    (Seed.mk labels f G goodF equalF diagF one ?_ ?_))))
  . apply (mass_add GA GB).trans
    apply (Nat.add_le_add (exceptional_mass A false) (exceptional_mass B true)).trans
    rw [nc]
    change L*(2*d)+J*(2*d) <= 8*d*L
    calc
      _ <= L*(2*d)+L*(2*d) := Nat.add_le_add_left (Nat.mul_le_mul_right _ lay.small) _
      _ = 4*(d*L) := by ring
      _ <= 8*(d*L) := Nat.mul_le_mul_right _ (by decide)
      _ = 8*d*L := by ring
  . let F := sees (wideRel M) (lay.firstCol (q:=q) (C:=z.Grid))
    have mF : Marked n lay.firstCol F := markWide lay hn first (h.firstWeight first) equ p
    have fa := pair labels.free (realizePattern mF.pat)
    rw [wide_defect_relabel first half lay el ej, <- wide_defect_double lay M] at fa
    have fb := realizeSigned sb
    have main := add fa fb
    have size : Fintype.card (Index q L L z.Grid) + Fintype.card (Index q L L z.Grid) +
        Fintype.card (Index q L J C) = 8*n*d := by
      have nd : Fintype.card z.Grid = d := by simp [Squares.Grid, d, mul_assoc]
      simp only [Index, Place, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
        Fintype.card_fin, nd, nc]
      calc
        _ = 4*d*(2*(q*L)+(L+J)) := by ring
        _ = _ := by rw [lay.total, <- total]; ring
    rw [size] at main
    have ca := collect labels A false false S mate ao ae ar
    have cb := collect labels B true true T.sets (Equiv.refl _) bo be br
    change Realized n (8*n*d) labels.tau (defect A + defect B) at main
    have eq : defect A + defect B = initialDefect labels f G := by
      rw [ca, cb]
      simp only [Bool.false_eq_true, ite_false, ite_true, initialDefect, G, extra_add,
        groups_eq, f, groupAt_sub, sum_sub_distrib]
      have reladd (U V : Counts (Label q L v)) : relabel labels.tau (U+V) =
          relabel labels.tau U + relabel labels.tau V := rfl
      rw [reladd]
      abel
    rwa [eq] at main

end Young.Eight.Rows.Signed
