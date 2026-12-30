import Eight.Pairing

/- Young 2612.10047, Sections 5.1 and 7. Count both orientations. -/
namespace Young.Eight
open scoped Classical
open Finset

abbrev Counts (L : Type) := (L -> Prop) -> Int

variable {I J L : Type} [Fintype I] [Fintype J]

noncomputable def defect (f : I -> L -> Prop) : Counts L := fun s =>
  univ.sum fun i => (if f i = s then (1 : Int) else 0) -
    (if (fun l => Not (f i l)) = s then 1 else 0)

theorem defect_zero {f : I -> L -> Prop} : defect f = 0 <-> Balanced f := by
  rw [funext_iff]
  simp only [defect, Pi.zero_apply, sum_sub_distrib, sub_eq_zero,
    Balanced, Nat.card_eq_fintype_card, Fintype.card_subtype, <- sum_filter, sum_const, nsmul_eq_mul, mul_one,
    Int.natCast_inj]

theorem defect_add (f : I -> L -> Prop) (g : J -> L -> Prop) :
    defect (Sum.elim f g) = defect f + defect g := by
  funext s
  simp only [defect, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply]
  rfl

variable [DecidableEq L] {n a b : Nat} {F G : Counts L}

/-- A correction uses actual rows of a weighing matrix. -/
def Realizes (n a : Nat) (F : Counts L) : Prop :=
  Exists fun f : Fin a -> L -> Prop => And (Pattern n f) (defect f = F)

theorem Realizes.add (h : Realizes n a F) (k : Realizes n b G) :
    Realizes n (a+b) (F+G) := by
  let f := h.choose
  let g := k.choose
  let e : Equiv (Fin (a+b)) (Sum (Fin a) (Fin b)) := finSumFinEquiv.symm
  refine Exists.intro (fun i => Sum.elim f g (e i))
    (And.intro ((h.choose_spec.1.directSum k.choose_spec.1).reindex e (fun _ _ => Iff.rfl)) ?_)
  rw [<- h.choose_spec.2, <- k.choose_spec.2, <- defect_add]
  funext s
  unfold defect
  apply Fintype.sum_equiv e
  intro i
  rfl

theorem Realizes.width [Fintype L] (h : Realizes n a (0 : Counts L)) (hn : 0 < n)
    (rows : a = 2*n*b) (labels : Fintype.card L = 2*n) : R (2*n) b :=
  (defect_zero.mp h.choose_spec.2).width h.choose_spec.1 hn
    ((Fintype.card_fin a).trans rows) labels

/-- Counts from the initial matrices and the two rounds of corrections.
Here b is one quarter of the common order in Section 6.1. -/
structure Corrections (n B d b s t : Nat) (L : Type) [DecidableEq L] where
  first : Counts L
  ordinary : Counts L
  initialRows : Realizes n (8*n*d) first
  ordinaryRows : Realizes n (16*n*b*s) ordinary
  finalRows : Realizes n (8*n*B*t) (-(first + ordinary))

theorem Corrections.width [Fintype L] {B d s t : Nat}
    (c : Corrections n B d b s t L) (hn : 0 < n) (labels : Fintype.card L = 2*n) :
    R (2*n) (4 * (d + 2*b*s + B*t)) := by
  have h := (c.initialRows.add c.ordinaryRows).add c.finalRows
  rw [add_neg_cancel] at h
  exact h.width hn (by ring) labels

/-- The bound in Section 7.2, with the copy constants left explicit. -/
theorem correction_cost {d b s t B U C : Nat} (hB : 1 <= B) (hU : 1 <= U)
    (hd : d <= U^4) (hb : b <= 2*B*U^2) (hs : s <= C*d*U^4)
    (ht : t <= C*d*B*U^10) :
    d + 2*b*s + B*t <= (1+5*C)*B^2*U^14 := by
  have p1 : U^4 <= B^2 * U^14 := by
    exact (Nat.pow_le_pow_right hU (by decide : 4 <= 14)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))
  have p2 : B * U^10 <= B^2 * U^14 := by
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_right hU (by decide))
  calc
    _ <= U^4 + 2*(2*B*U^2)*(C*U^4*U^4) + B*(C*U^4*B*U^10) := by
      have hs' := hs.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hd))
      have ht' := ht.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right B (Nat.mul_le_mul_left C hd)))
      gcongr
    _ = U^4 + 4*C*(B*U^10) + C*(B^2*U^14) := by ring
    _ <= B^2*U^14 + 4*C*(B^2*U^14) + C*(B^2*U^14) := by gcongr
    _ = _ := by ring

end Young.Eight
