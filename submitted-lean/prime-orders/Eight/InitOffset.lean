import Eight.Channels

/- Young 2612.10047, Section 4.4. Within either block the sum
modulo the largest order distinguishes a moving coordinate. -/
namespace Young.Eight.Squares
open Matrix OddPart Second

variable {u L : Nat} (z : Squares u L)

def span := max (max z.a z.b) (max z.c z.d)

def residue (p : z.Grid) : Nat :=
  ((p.1.1.val + p.1.2.val) + (p.2.1.val + p.2.2.val)) % z.span

def offset : Sum z.Grid z.Grid -> Nat :=
  Sum.elim z.residue (fun p => z.span + z.residue p)

theorem residue_lt (p : z.Grid) : z.residue p < z.span :=
  Nat.mod_lt _ (by have := p.1.1.isLt; unfold span; omega)

theorem offset_lt (i : Sum z.Grid z.Grid) : z.offset i < L/2-u := by
  have h : 2*z.span <= L/2-u := z.fits
  cases i with
  | inl p => exact (z.residue_lt p).trans_le (by omega)
  | inr p =>
    change z.span + z.residue p < _
    have := z.residue_lt p
    omega

private theorem same (p q : z.Grid) (eq : z.residue p = z.residue q)
    (near : (p.1.2 = q.1.2 /\ p.2 = q.2) \/ (p.1.1 = q.1.1 /\ p.2 = q.2) \/
            (p.2.2 = q.2.2 /\ p.1 = q.1) \/ (p.2.1 = q.2.1 /\ p.1 = q.1)) : p = q := by
  change Nat.ModEq z.span
    ((p.1.1.val + p.1.2.val) + (p.2.1.val + p.2.2.val))
    ((q.1.1.val + q.1.2.val) + (q.2.1.val + q.2.2.val)) at eq
  rcases near with h | h | h | h
  . rw [h.1,h.2] at eq
    have c := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ eq)
    exact Prod.ext (Prod.ext (Fin.ext (c.eq_of_lt_of_lt (by unfold span; omega)
      (by unfold span; omega))) h.1) h.2
  . rw [h.1,h.2] at eq
    have c := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_right_cancel' _ eq)
    exact Prod.ext (Prod.ext h.1 (Fin.ext (c.eq_of_lt_of_lt (by unfold span; omega)
      (by unfold span; omega)))) h.2
  . rw [h.1,h.2] at eq
    have c := Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_left_cancel' _ eq)
    exact Prod.ext h.2 (Prod.ext (Fin.ext (c.eq_of_lt_of_lt (by unfold span; omega)
      (by unfold span; omega))) h.1)
  . rw [h.1,h.2] at eq
    have c := Nat.ModEq.add_left_cancel' _ (Nat.ModEq.add_left_cancel' _ eq)
    exact Prod.ext h.2 (Prod.ext h.1 (Fin.ext (c.eq_of_lt_of_lt (by unfold span; omega)
      (by unfold span; omega))))

private theorem separate (p q : z.Grid) : z.residue p <> z.span + z.residue q :=
  ne_of_lt ((z.residue_lt p).trans_le (Nat.le_add_right _ _))

private theorem support {i j k : Sum z.Grid z.Grid}
    (h : (z.X i j <> 0 /\ z.X i k <> 0) \/ (z.Y i j <> 0 /\ z.Y i k <> 0) \/
      (z.X j i <> 0 /\ z.X k i <> 0) \/ (z.Y j i <> 0 /\ z.Y k i <> 0))
    (eq : z.offset j = z.offset k) : j = k := by
  rcases j with j | j <;> rcases k with k | k <;> simp [offset, separate,
    Ne.symm (z.separate k j)] at eq
  all_goals
    congr 1
    apply z.same _ _ eq
    cases i <;> simp [X, Y, channelX, channelY, Second.realPart, Second.imagPart,
      Second.left, Second.right,
      Matrix.one_apply, ne_eq] at h <;> grind

theorem offset_X {i j k : Sum z.Grid z.Grid} (hj : z.X i j <> 0) (hk : z.X i k <> 0)
    (eq : z.offset j = z.offset k) : j = k :=
  z.support (.inl (And.intro hj hk)) eq

theorem offset_Y {i j k : Sum z.Grid z.Grid} (hj : z.Y i j <> 0) (hk : z.Y i k <> 0)
    (eq : z.offset j = z.offset k) : j = k :=
  z.support (.inr (.inl (And.intro hj hk))) eq

theorem offset_XT {i j k : Sum z.Grid z.Grid} (hj : z.X j i <> 0) (hk : z.X k i <> 0)
    (eq : z.offset j = z.offset k) : j = k :=
  z.support (.inr (.inr (.inl (And.intro hj hk)))) eq

theorem offset_YT {i j k : Sum z.Grid z.Grid} (hj : z.Y j i <> 0) (hk : z.Y k i <> 0)
    (eq : z.offset j = z.offset k) : j = k :=
  z.support (.inr (.inr (.inr (And.intro hj hk)))) eq

end Young.Eight.Squares
