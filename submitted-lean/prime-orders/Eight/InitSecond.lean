import Eight.InitShift

/- Young 2612.10047, Section 4.4. Use the same shifted indexing in
the dense and sparse blocks, on both axes and on both sides. -/
noncomputable section
namespace Young.Eight.Rows.Start
open OddPart Second Matrix
open scoped Classical
set_option synthInstance.maxSize 512

variable {C : Type} [Fintype C] [DecidableEq C] {q L J v w n k : Nat}
  {off : C -> Nat} (r : Shift q L J w off) {P R : Mat (Fin w)} {p : Real}
  {X Y : Mat C}

def Separates (off : C -> Nat) (X : Mat C) : Prop :=
  forall {i a b}, X i a <> 0 -> X i b <> 0 -> off a = off b -> a = b

theorem paley_iff (conf : ConferenceBlocks p P R) (a b : Slot w) :
    imagPart P R a b <> 0 <-> a <> b := by
  have nz {x : Real} (h : Membership.mem (unitary Real) x) : x <> 0 :=
    left_ne_zero_of_mul_eq_one (by simpa using h.1 : x*x = 1)
  have diag (i j : Fin w) : P i j <> 0 <-> i <> j := by
    by_cases h : i = j
    . subst j; simp [conf.diag]
    . exact iff_of_true (nz (conf.off _ _ h)) h
  cases a <;> cases b <;> simp [imagPart, diag, nz (conf.full _ _)]

omit [Fintype C] in
theorem dense_iff (conf : ConferenceBlocks p P R) (i j : Lane q L J C) :
    (imagPart P R *K (1 : Mat C)) (r.index i) (r.index j) <> 0 <->
      i.1 <> j.1 /\ i.2 = j.2 := by
  cases i with | mk a c =>
  cases j with | mk b d =>
  by_cases h : c = d
  . subst d
    simp [Shift.index, paley_iff conf, (r.label c).symm.injective.eq_iff]
  . simp [Shift.index, h]

def sub (r : Shift q L J w off) (A B : Mat C) : Mat (Lane q L J C) :=
  (sparse (Second.swap (Fin w)) A B).submatrix r.index r.index

theorem subGram (conf : ConferenceBlocks p P R)
    (g : X*X^T + Y*Y^T = (k : Real) .* (1 : Mat C)) (m : X*Y^T = Y*X^T) :
    sub r X Y * (sub r X Y)^T = (k : Real) .* (1 : Mat (Lane q L J C)) := by
  unfold sub
  rw [transpose_submatrix, submatrix_mul_equiv, sparseGram (paleyPair conf) g m]
  ext i j
  simp [Matrix.one_apply, r.index.injective.eq_iff]

def thinOf (r : Shift q L J w off) (conf : ConferenceBlocks p P R) (ch : Channels X Y (k : Real))
    (sx : Separates off X) (sy : Separates off Y)
    (stx : Separates off X^T) (sty : Separates off Y^T) : Thin q L J k C where
  F s := if s then sub r X^T Y^T else sub r X Y
  entry := by
    intro s i j
    cases s
    . exact sparseEntries ch.x ch.y (r.index i) (r.index j)
    . exact sparseEntries (X:=X^T) (Y:=Y^T)
        (fun a b => ch.x b a) (fun a b => ch.y b a) (r.index i) (r.index j)
  gram := by
    intro s
    cases s
    . exact subGram r conf ch.row ch.rowMixed
    . exact subGram r conf (X:=X^T) (Y:=Y^T)
        (by simpa using ch.col) (by simpa using ch.colMixed)
  block := by
    intro s i j
    cases s
    . exact r.block (X:=X) (Y:=Y)
    . exact r.block (X:=X^T) (Y:=Y^T)
  uniq := by
    intro s
    cases s
    . exact r.unique (X:=X) (Y:=Y) sx sy
    . exact r.unique (X:=X^T) (Y:=Y^T) stx sty
  flip := by
    intro i j
    have h := sparseAbs (paleyPair conf) X Y (r.index j) (r.index i)
    change sub r X Y i j <> 0 <-> sub r X^T Y^T j i <> 0
    exact not_congr (by simpa [sub] using (congrArg (fun t : Real => t = 0) h.symm))

include r in
theorem secondPart (lay : Layout L J v) (hn : 0 < n) (hk : 0 < k)
    (conf : ConferenceBlocks p P R) (ch : Channels X Y (k : Real))
    (sx : Separates off X) (sy : Separates off Y)
    (stx : Separates off X^T) (sty : Separates off Y^T)
    (h : let A := matrix (imagPart P R) (Second.swap (Fin w)) X Y
         Entries A /\ A*A^T = (n : Real) .* (1 : Mat (Sum (Prod (Slot w) C) (Prod (Slot w) C)))) :
    Nonempty (Part n k true (lay.secondCol (q:=q) (C:=C))) := by
  let t := thinOf r conf ch sx sy stx sty
  let e := (Equiv.prodCongr (Equiv.refl Bool) r.index).trans (halves _)
  refine t.part lay hk (markMatrix hn h.1 h.2 e ?_ (t.distinct lay))
  intro i j
  cases i with | mk s a =>
  cases j with | mk u b =>
  cases s <;> cases u
  . exact dense_iff r conf a b
  . exact Iff.rfl
  . exact Iff.rfl
  . exact neg_ne_zero.trans (dense_iff r conf a b)

end Young.Eight.Rows.Start
