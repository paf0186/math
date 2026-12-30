import Eight.RowGroups

/- Young 2612.10047, Sections 4.5 and 6.2. -/
namespace Young.Eight.Rows
open scoped Classical
open Finset Matrix

variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq X] [Fintype X]
  {n r q L v : Nat} {f : I -> X -> Prop} {F : Counts X}

omit [DecidableEq X] in
theorem atom_neg (p : X -> Prop) : atom (fun l => Not (p l)) = -atom p := by
  funext s
  simp [atom, sub_eq_add_neg]

omit [DecidableEq X] [DecidableEq I] in
theorem defect_atoms (g : I -> X -> Prop) :
    defect g = univ.sum fun i => atom (g i) := by
  funext s
  simp only [defect, Finset.sum_apply, atom]
  apply sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem fair (pat : Pattern n f) (card : Fintype.card I = r) (eq : defect f = F)
    (half : forall x, 2*(univ.filter fun i => f i x).card = r) : Fair n r F := by
  let e : Equiv (Fin r) I := Fintype.equivOfCardEq ((Fintype.card_fin _).trans card.symm)
  refine Exists.intro (fun j => f (e j)) (And.intro
    (pat.reindex e (fun _ _ => Iff.rfl)) (And.intro ?_ ?_))
  . rw [<- eq, defect_atoms, defect_atoms]
    exact e.sum_comp (fun i => atom (f i))
  . intro x
    apply Eq.trans _ (half x)
    congr 1
    simpa only [<- sum_filter, sum_const, smul_eq_mul, mul_one] using
      e.sum_comp (fun i => if f i x then (1 : Nat) else 0)

omit [Fintype X] in
theorem hits_of_columns {W : Matrix I I Real} {lab : I -> X}
    (hn : 0 < n) (gram : W * transpose W = HSMul.hSMul (n : Real) (1 : Matrix I I Real))
    (inc : forall i x, (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
      if f i x then 1 else 0) (x : X) :
    (univ.filter fun i => f i x).card = (univ.filter fun j => lab j = x).card * n := by
  have g := columnGram (Nat.cast_ne_zero.mpr hn.ne') gram
  have diag (j : I) : (univ.sum fun i => W i j ^ 2) = (n : Real) := by
    simpa [sq, Matrix.mul_apply] using congrArg (fun M : Matrix I I Real => M j j) g
  have eq := congrArg (fun t : I -> Real => univ.sum t) (funext fun i => inc i x)
  rw [sum_comm] at eq
  simp only [<- ite_sum_zero, diag, <- sum_filter, sum_const, nsmul_eq_mul, mul_one] at eq
  exact_mod_cast eq.symm

omit [Fintype X] in
theorem half_of_columns {W : Matrix I I Real} {lab : I -> X}
    (hn : 0 < n) (gram : W * transpose W = HSMul.hSMul (n : Real) (1 : Matrix I I Real))
    (inc : forall i x, (univ.sum fun j => if lab j = x then W i j ^ 2 else 0) =
      if f i x then 1 else 0)
    (count : forall x, 2*((univ.filter fun j => lab j = x).card * n) = r) :
    forall x, 2*(univ.filter fun i => f i x).card = r := by
  intro x
  rw [hits_of_columns hn gram inc, count]

theorem scale_eq {V : Type} [AddCommGroup V] (z : Int) (a : V) :
    SMul.smul z a = HSMul.hSMul z a := rfl

noncomputable def groupAt (i : Fin q) (g : Arrays (Fin L)) : Counts (Label q L v) :=
  univ.sum fun s => univ.sum fun b => univ.sum fun S =>
    SMul.smul (g s b S) (atom (ordinary i s b S))

theorem groups_eq (g : Fin q -> Arrays (Fin L)) :
    (groups g : Counts (Label q L v)) = univ.sum fun i => groupAt i (g i) := rfl

variable (i : Fin q) (g h : Arrays (Fin L)) (a b : Vec (Fin (2*v)))

theorem groupAt_add : (groupAt i (g+h) : Counts (Label q L v)) =
    groupAt i g + groupAt i h := by
  simp only [groupAt, scale_eq, Pi.add_apply, add_smul, sum_add_distrib]

theorem groupAt_sub : (groupAt i (g-h) : Counts (Label q L v)) =
    groupAt i g - groupAt i h := by
  simp only [groupAt, scale_eq, Pi.sub_apply, sub_smul, sum_sub_distrib]

theorem groupAt_sum (G : J -> Arrays (Fin L)) :
    (groupAt i (univ.sum G) : Counts (Label q L v)) = univ.sum fun j => groupAt i (G j) := by
  simp only [groupAt, scale_eq, Finset.sum_apply, sum_smul]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  rw [sum_comm]

theorem groupAt_basis (s : Bool) (m : Fin L) (S : Finset (Fin L)) :
    (groupAt i (side s (mark m (basis S))) : Counts (Label q L v)) =
    atom (ordinary i s m S) := by
  unfold groupAt
  rw [sum_eq_single s, sum_eq_single m, sum_eq_single S]
  . simp [scale_eq, side, mark, basis]
  . intro T _ ne
    simp [scale_eq, side, mark, basis, Ne.symm ne]
  . simp
  . intro j _ ne
    simp [scale_eq, side, mark, Ne.symm ne]
  . simp
  . intro t _ ne
    simp [scale_eq, side, Ne.symm ne]
  . simp

theorem extra_add : (extra (a+b) : Counts (Label q L v)) = extra a + extra b := by
  simp only [extra, scale_eq, Pi.add_apply, add_smul, sum_add_distrib]

theorem extra_sub : (extra (a-b) : Counts (Label q L v)) = extra a - extra b := by
  simp only [extra, scale_eq, Pi.sub_apply, sub_smul, sum_sub_distrib]

theorem extra_sum (G : J -> Vec (Fin (2*v))) :
    (extra (univ.sum G) : Counts (Label q L v)) = univ.sum fun j => extra (G j) := by
  simp only [extra, scale_eq, Finset.sum_apply, sum_smul]
  rw [sum_comm]

theorem extra_basis (S : Finset (Fin (2*v))) :
    (extra (basis S) : Counts (Label q L v)) = atom (special S) := by
  unfold extra
  rw [sum_eq_single S]
  . simp [scale_eq, basis]
  . intro T _ ne
    simp [scale_eq, basis, Ne.symm ne]
  . simp

end Young.Eight.Rows
