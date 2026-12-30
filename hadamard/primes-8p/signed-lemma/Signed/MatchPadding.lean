import Signed.MatchSum

/-! Paired copies give the signed padding used in Young 2612.10047,
Section 2.1. The arithmetic uses the same two widths as Eight.order8. -/
noncomputable section
namespace Young.Eight.Rows.Signed
open Matrix Finset OddPart
open scoped Classical

variable {X : Type} [DecidableEq X] {tau : Equiv.Perm X}

theorem Width.add {n b d : Nat} (h : Width n b tau) (k : Width n d tau) :
    Width n (b+d) tau := by
  choose I iFin iDec hI using h
  choose J jFin jDec hJ using k
  cases hI.2 with
  | intro A =>
    cases hJ.2 with
    | intro B =>
      have p := A.directSum B
      have eq : Sum.elim (fun _ : I => fun _ : X => True)
          (fun _ : J => fun _ : X => True) = fun _ => fun _ => True := by
        funext i
        cases i <;> rfl
      rw [eq] at p
      exact Exists.intro (Sum I J) (Exists.intro inferInstance (Exists.intro inferInstance
        (And.intro (by simp [hI.1, hJ.1, Nat.mul_add]) (Nonempty.intro p))))

private def emptyRotation : Rotation (Fin 0) where
  perm := Equiv.refl _
  sign := Fin.elim0
  unit := fun i => i.elim0
  inv := fun i => i.elim0
  neg := fun i => i.elim0

theorem Width.zero (n : Nat) : Width n 0 tau := by
  refine Exists.intro (Fin 0) (Exists.intro inferInstance (Exists.intro inferInstance
    (And.intro (by simp) ?_)))
  exact Nonempty.intro (SignedPattern.mk 0 Fin.elim0 (by ext i; exact i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) emptyRotation emptyRotation
    (fun i => i.elim0) (fun i => i.elim0))

theorem Width.multiple {n b : Nat} (h : Width n b tau) (a : Nat) :
    Width n (a*b) tau := by
  induction a with
  | zero => simpa only [Nat.zero_mul] using (Width.zero (tau := tau) n)
  | succ a ih =>
    rw [Nat.succ_mul]
    exact ih.add h

theorem Width.fit {n b d w : Nat} (h : Width n b tau) (k : Width n d tau)
    (gcd : Dvd.dvd (Nat.gcd b d) w) (le : b*d <= w) : Width n w tau := by
  choose i j eq using Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le b d w gcd
    ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans le)
  rw [<- eq]
  exact (h.multiple i).add (k.multiple j)

private theorem ordinaryPattern [Fintype X] {t b : Nat} (labCount : Fintype.card X = t)
    (h : R t b) : Pattern t (fun _ : Fin (t*b) => fun _ : X => True) := by
  let A := Classical.choice h
  let E : Equiv (Fin (t*b)) (Prod (Fin t) (Fin b)) := finProdFinEquiv.symm
  let L : Equiv (Fin t) X := (Fintype.equivFinOfCardEq labCount).symm
  let V : Matrix (Fin (t*b)) (Fin (t*b)) Real := Matrix.of fun i j =>
    if A.pos i (E j).1 = (E j).2 then A.sign i (E j).1 else 0
  let lab := fun j => L (E j).1
  refine Exists.intro V (Exists.intro lab (And.intro ?_ (And.intro ?_ ?_)))
  . ext i j
    simp only [Matrix.mul_apply, transpose_apply]
    rw [<- E.symm.sum_comp (fun k => V i k * V j k)]
    simp only [E.apply_symm_apply, V, of_apply]
    rw [Fintype.sum_prod_type]
    have inner (l : Fin t) :
        (univ.sum fun k : Fin b => (if A.pos i l = k then A.sign i l else 0) *
          (if A.pos j l = k then A.sign j l else 0)) =
          if A.pos i l = A.pos j l then A.sign i l * A.sign j l else 0 := by
      rw [Finset.sum_eq_single (A.pos i l)]
      . by_cases h : A.pos i l = A.pos j l <;> simp [h, eq_comm]
      . intro k _ hk
        simp [Ne.symm hk]
      . simp
    simp_rw [inner]
    by_cases eq : i = j
    . subst j
      have sq (l : Fin t) := sign_sq (A.unit i l)
      simp [<- pow_two, sq]
    . simpa [Matrix.one_apply, eq] using A.orth i j eq
  . intro i j
    simp only [V, of_apply]
    split
    . exact Or.inr (A.unit i _)
    . exact Or.inl rfl
  . intro i x
    rw [<- E.symm.sum_comp (fun k => if lab k = x then V i k ^ 2 else 0), Fintype.sum_prod_type]
    simp only [lab, V, of_apply, E.apply_symm_apply, ite_true]
    rw [Finset.sum_eq_single (L.symm x)]
    . simp only [L.apply_symm_apply, ite_true]
      rw [Finset.sum_eq_single (A.pos i (L.symm x))]
      . simp [sign_sq (A.unit i (L.symm x))]
      . intro k _ hk
        simp [Ne.symm hk]
      . simp
    . intro l _ hl
      have hL : L l <> x := fun h => hl (L.eq_symm_apply.mpr h)
      simp [hL]
    . simp

theorem pairedWidth [Fintype X] {n b : Nat} (free : Free tau)
    (labCount : Fintype.card X = 2*n) (h : R (2*n) b) :
    Width n (b+b) tau := by
  choose W lab data using ordinaryPattern labCount h
  have A := swapCopies free W lab data.1 data.2.1 data.2.2
  have eq : Sum.elim (fun _ : Fin (2*n*b) => fun _ : X => True)
      (fun _ : Fin (2*n*b) => fun _ : X => True) = fun _ => fun _ => True := by
    funext i
    cases i <;> rfl
  rw [eq] at A
  exact Exists.intro (Sum (Fin (2*n*b)) (Fin (2*n*b))) (Exists.intro inferInstance
    (Exists.intro inferInstance (And.intro (by simp [Nat.mul_add]) (Nonempty.intro A))))

theorem padToOrder [Fintype X] {n d k r : Nat} (free : Free tau)
    (labCount : Fintype.card X = 2*n) (odd : Odd d) (fits : d * B k <= r)
    (w : Width n (4*d) tau) (dy : R (2*n) (2^k)) : Width n (4*r) tau := by
  have B_eq : B k = 2^k + 2^k := by rw [B, pow_succ]; omega
  have pad : Width n (B k) tau := by rw [B_eq]; exact pairedWidth free labCount dy
  have gcd : Dvd.dvd (Nat.gcd (4*d) (B k)) 4 := by
    have cop := (Nat.coprime_two_right.mpr odd).pow_right (k+1)
    have h := Nat.gcd_dvd_left (4*d) (B k)
    exact (cop.symm.coprime_dvd_left (Nat.gcd_dvd_right (4*d) (B k))).dvd_of_dvd_mul_right h
  exact w.fit pad (dvd_mul_of_dvd_left gcd r)
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ fits)

end Young.Eight.Rows.Signed
