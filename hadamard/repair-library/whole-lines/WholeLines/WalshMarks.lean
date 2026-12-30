import WholeLines.WalshPlanes
import WholeLines.GraphEdge
import WholeLines.Avoid
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The direction pairing detects adjacency and gives the limiting edge marks. -/

open Finset Matrix Identification Filter Topology
noncomputable section

namespace WholeLines

variable {k l : ℕ}

/-- The binary dot product on the two sets of Walsh coordinates. -/
def walshPairing (x y : Labels k l) : ZMod 2 :=
  dotProduct x.1 y.1 + dotProduct x.2 y.2

private theorem pairing_comm (x y : Labels k l) : walshPairing x y = walshPairing y x := by
  unfold walshPairing
  rw [dotProduct_comm x.1 y.1, dotProduct_comm x.2 y.2]

private def pairingRight (x : Labels k l) : Labels k l →ₗ[ZMod 2] ZMod 2 where
  toFun := walshPairing x
  map_add' y z := by
    simp only [walshPairing, Prod.fst_add, Prod.snd_add, dotProduct_add]
    abel
  map_smul' c y := by
    simp [walshPairing, dotProduct_smul, mul_add]

private theorem pairing_slot_right (x : Labels k l) (p : PlaneData (Labels k l))
    (u : Bits 2) : walshPairing x (planeSlots p u) =
      walshPairing x p.1 + dotProduct (fun i => walshPairing x (p.2 i)) u := by
  change pairingRight x (_ + _) = _
  rw [map_add, map_sum]
  congr 1
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  change pairingRight x (u i • p.2 i) = _
  rw [map_smul]
  exact mul_comm _ _

/-- The two by two pairing matrix of the ordered plane directions. -/
def planePairing (p q : PlaneData (Labels k l)) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun i j => walshPairing (p.2 i) (q.2 j)

private theorem pairing_slot_direction (p q : PlaneData (Labels k l)) (u : Bits 2)
    (j : Fin 2) : walshPairing (planeSlots p u) (q.2 j) =
      walshPairing p.1 (q.2 j) + vecMul u (planePairing p q) j := by
  rw [pairing_comm (planeSlots p u), pairing_slot_right, pairing_comm (q.2 j) p.1]
  conv_lhs => arg 2; rw [dotProduct_comm]
  simp only [vecMul, planePairing, pairing_comm (q.2 j)]

private theorem walsh_slot (p q : PlaneData (Labels k l)) (u z : Bits 2) :
    walsh k l (planeSlots p u) (planeSlots q z) =
      (bitSign (walshPairing (planeSlots p u) q.1) *
        bitSign (dotProduct (fun j => walshPairing p.1 (q.2 j)) z)) *
      bitSign (dotProduct (vecMul u (planePairing p q)) z) := by
  change bitSign (walshPairing (planeSlots p u) (planeSlots q z)) = _
  rw [pairing_slot_right]
  have h : (fun j => walshPairing (planeSlots p u) (q.2 j)) =
      (fun j => walshPairing p.1 (q.2 j)) + vecMul u (planePairing p q) :=
    funext (pairing_slot_direction p q u)
  rw [h, add_dotProduct]
  simp only [bitSign_add]
  ring

private theorem sign_sq (x : ZMod 2) : bitSign x * bitSign x = 1 := by
  simp only [bitSign]
  split <;> norm_num

private theorem corner_dot (p q : PlaneData (Labels k l)) (u v : Bits 2) :
    (Finset.univ.sum fun z : Bits 2 =>
      walsh k l (planeSlots p u) (planeSlots q z) *
      walsh k l (planeSlots p v) (planeSlots q z)) =
    (bitSign (walshPairing (planeSlots p u) q.1) *
      bitSign (walshPairing (planeSlots p v) q.1)) *
      (if vecMul u (planePairing p q) = vecMul v (planePairing p q)
        then (Fintype.card (Bits 2) : ℚ) else 0) := by
  simp_rw [walsh_slot]
  rw [← char_dot, mul_sum]
  apply sum_congr rfl
  intro z _
  generalize hA : bitSign (walshPairing (planeSlots p u) q.1) = A
  generalize hB : bitSign (walshPairing (planeSlots p v) q.1) = B
  generalize hC : dotProduct (fun j => walshPairing p.1 (q.2 j)) z = c
  calc
    _ = A * B * (bitSign c * bitSign c) *
        (bitSign (dotProduct (vecMul u (planePairing p q)) z) *
          bitSign (dotProduct (vecMul v (planePairing p q)) z)) := by ring
    _ = _ := by rw [sign_sq, mul_one]

/-- For two genuine planes, adjacency is precisely invertibility of their direction pairing. -/
theorem walsh_graphEdge_iff_det_ne_zero (p q : PlaneData (Labels k l))
    (hp : planeGenuine p) (hq : planeGenuine q) :
    GraphEdge (walsh k l) (planeSupport p) (planeSupport q) ↔ (planePairing p q).det ≠ 0 := by
  classical
  have hsign (u : Bits 2) : Ne (bitSign (walshPairing (planeSlots p u) q.1)) 0 := by
    unfold bitSign
    split <;> norm_num
  have hdot (u v : Bits 2) :
      Iff ((planeSupport q).sum (fun z =>
        walsh k l (planeSlots p u) z * walsh k l (planeSlots p v) z) = 0)
        (Ne (vecMul u (planePairing p q)) (vecMul v (planePairing p q))) := by
    rw [planeSupport, sum_image hq.injOn, corner_dot]
    by_cases h : vecMul u (planePairing p q) = vecMul v (planePairing p q)
    · simp [h, hsign]
    · simp [h]
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  constructor
  · intro he u v huv
    by_contra hn
    have hm (w : Bits 2) : planeSlots p w ∈ planeSupport p :=
      mem_image.mpr ⟨w, mem_univ _, rfl⟩
    exact (hdot u v).mp (he _ (hm u) _ (hm v) (fun h => hn (hp h))) huv
  · intro hinj i hi j hj hij
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp hj
    exact (hdot u v).mpr (fun h => hij (congrArg (planeSlots p) (hinj h)))

section Probability

private theorem prob_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : Equiv A B) (P : B → Prop) :
    Draw.prob (fun x => P (e x)) = Draw.prob P := by
  unfold Draw.prob
  rw [Fintype.card_congr e, Equiv.sum_comp e (fun x => Draw.ind (P x))]

private theorem prob_prod_average {A B : Type*} [Fintype A] [Fintype B]
    (P : A → B → Prop) :
    Draw.prob (fun x : A × B => P x.1 x.2) =
      (univ.sum fun a => Draw.prob (P a)) / Fintype.card A := by
  unfold Draw.prob
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, sum_div, sum_div]
  simp only [div_div, mul_comm]

private theorem prob_prod_snd {A B : Type*} [Fintype A] [Fintype B] [Nonempty A]
    (P : B → Prop) : Draw.prob (fun x : A × B => P x.2) = Draw.prob P := by
  rw [prob_prod_average (fun (_ : A) => P)]
  simp [nsmul_eq_mul, Fintype.card_ne_zero]

private theorem prob_prod_fst {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    (P : A → Prop) : Draw.prob (fun x : A × B => P x.1) = Draw.prob P := by
  rw [← prob_equiv (Equiv.prodComm B A) (fun x : A × B => P x.1)]
  exact prob_prod_snd P

/-- Separate all translations from the directions in a family of sampled planes. -/
private def splitPlanes (a : ℕ) (I : Type*) :
    Equiv (Fin a → PlaneData I) (((Fin a → I) × (Fin a × Fin 2 → I))) where
  toFun x := (fun i => (x i).1, fun j => (x j.1).2 j.2)
  invFun x i := (x.1 i, fun j => x.2 (i, j))
  left_inv x := rfl
  right_inv x := by cases x; rfl

private theorem dependence_bound {J : Type*} [Fintype J] [DecidableEq J] :
    Draw.prob (fun x : J → Labels k l => Not (LinearIndependent (ZMod 2) x)) ≤
      (Fintype.card (J → ZMod 2) : ℝ) / Fintype.card (Labels k l) := by
  classical
  let E (c : J → ZMod 2) (x : J → Labels k l) : Prop :=
    univ.sum (fun j => c j • x j) = 0
  let S : Finset (J → ZMod 2) := univ.filter (fun c => c ≠ 0)
  have hcover : Draw.prob (fun x : J → Labels k l => Not (LinearIndependent (ZMod 2) x)) ≤
      S.sum (fun c => Draw.prob (E c)) := by
    apply Draw.union_le
    intro x hx
    obtain ⟨c, hc⟩ := Fintype.not_linearIndependent_iff.mp hx
    obtain ⟨i, hi⟩ := hc.right
    refine Exists.intro c (And.intro (mem_filter.mpr (And.intro (mem_univ _) ?_)) hc.left)
    intro h
    exact hi (congrFun h i)
  have hone (c : J → ZMod 2) (hc : Membership.mem S c) :
      Draw.prob (E c) ≤ (Fintype.card (Labels k l) : ℝ)⁻¹ := by
    have hne := (mem_filter.mp hc).2
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hcase : ∀ b : ZMod 2, Or (b = 0) (b = 1) := by decide
    have hj' : c j = 1 := (hcase (c j)).resolve_left hj
    have hsum (x : J → Labels k l) (v : Labels k l) :
        univ.sum (fun i => c i • Function.update x j v i) =
          (univ.erase j).sum (fun i => c i • x i) + v := by
      rw [← sum_erase_add _ _ (mem_univ j), Function.update_self, hj', one_smul]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (ne_of_mem_erase hi)]
    have h := Draw.fresh j (fun _ : J → Labels k l => True) (E c)
      (by simp) (by
        intro x v w hv hw
        change _ = 0 at hv hw
        rw [hsum] at hv hw
        exact add_left_cancel (hv.trans hw.symm))
    have htrue : Draw.prob (fun _ : J → Labels k l => True) = 1 := by
      simp [Draw.prob, Draw.ind]
    rw [htrue, one_mul] at h
    simpa only [true_and] using h
  calc
    _ ≤ S.sum (fun c => Draw.prob (E c)) := hcover
    _ ≤ S.sum (fun _ => (Fintype.card (Labels k l) : ℝ)⁻¹) := sum_le_sum hone
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
      gcongr
      exact Nat.cast_le.mpr (card_le_univ S)

private theorem row_dependence_bound (a : ℕ) :
    Draw.prob (fun x : Fin a → PlaneData (Labels k l) => Not (LinearIndependent (ZMod 2)
      (fun j : Fin a × Fin 2 => (x j.1).2 j.2))) ≤
      (2 : ℝ) ^ (2*a) / Fintype.card (Labels k l) := by
  rw [← prob_equiv (splitPlanes a (Labels k l)).symm]
  change Draw.prob (fun x : ((Fin a → Labels k l) × (Fin a × Fin 2 → Labels k l)) =>
    Not (LinearIndependent (ZMod 2) x.2)) ≤ _
  rw [prob_prod_snd (fun x => ¬ LinearIndependent (ZMod 2) x)]
  simpa [Fintype.card_pi, Fintype.card_prod, ZMod.card, Nat.mul_comm] using
    (dependence_bound (k := k) (l := l) (J := Fin a × Fin 2))

private theorem prob_linear_surjective {A B : Type*}
    [Fintype A] [Fintype B] [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod 2) A] [Module (ZMod 2) B]
    (f : A →ₗ[ZMod 2] B) (hf : Function.Surjective f) (P : B → Prop) :
    Draw.prob (fun x => P (f x)) = Draw.prob P := by
  classical
  let s := Function.surjInv hf
  have hs (y : B) : f (s y) = y := Function.surjInv_eq hf y
  let : Fintype f.ker := Fintype.ofFinite _
  let e : Equiv A ((B × f.ker)) :=
    { toFun := fun x => (f x, Subtype.mk (x - s (f x)) (by simp [hs]))
      invFun := fun x => x.2.val + s x.1
      left_inv := by intro x; exact sub_add_cancel _ _
      right_inv := by
        intro x
        have hx : f x.2.val = 0 := x.2.property
        have hy : f (x.2.val + s x.1) = x.1 := by simp [hx, hs]
        apply Prod.ext hy
        apply Subtype.ext
        change x.2.val + s x.1 - s (f (x.2.val + s x.1)) = x.2.val
        rw [hy, add_sub_cancel_right] }
  change Draw.prob (fun x => P (e x).1) = Draw.prob P
  rw [prob_equiv e (fun x => P x.1), prob_prod_fst]

private theorem pairing_surjective {J : Type*} [Fintype J] (x : J → Labels k l)
    (hx : LinearIndependent (ZMod 2) x) :
    Function.Surjective (fun y j => walshPairing (x j) y) := by
  let e := (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) (ZMod 2) (ZMod 2)).symm
  let M : Matrix J (Sum (Fin k) (Fin l)) (ZMod 2) := fun j => e (x j)
  have hM : LinearIndependent (ZMod 2) M.row := hx.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  intro v
  obtain ⟨y, hy⟩ := hM.mulVec_surjective v
  refine Exists.intro (e.symm y) ?_
  funext j
  have he (z : Labels k l) : e z = Sum.elim z.1 z.2 := by cases z; rfl
  calc
    _ = dotProduct (e (x j)) (e (e.symm y)) := by
      rw [he, he, sumElim_dotProduct_sumElim]
      rfl
    _ = v j := by rw [e.apply_symm_apply]; exact congrFun hy j

abbrev BinaryPairing := Matrix (Fin 2) (Fin 2) (ZMod 2)

/-- A binary pairing contributes an edge exactly when its determinant is nonzero. -/
def determinantMark (M : BinaryPairing) : Bool :=
  decide (Ne (M 0 0 * M 1 1 - M 0 1 * M 1 0) 0)

theorem determinantMark_eq_true_iff (M : BinaryPairing) :
    determinantMark M = true ↔ M.det ≠ 0 := by
  simp [determinantMark, Matrix.det_fin_two]

/-- The sampled determinant incidences. Every sampled triple has a mark. -/
def walshMarkEvent {a b : ℕ} (F : Fin a → Fin b → Bool)
    (rows : Fin a → PlaneData (Labels k l)) (cols : Fin b → PlaneData (Labels k l)) : Prop :=
  ∀ i j, determinantMark (planePairing (rows i) (cols j)) = F i j

/-- On genuine planes the determinant marks give the graph incidences. -/
theorem walshMarkEvent_iff_graphEdge {a b : ℕ} (F : Fin a → Fin b → Bool)
    (rows : Fin a → PlaneData (Labels k l)) (cols : Fin b → PlaneData (Labels k l))
    (hr : ∀ i, planeGenuine (rows i)) (hc : ∀ j, planeGenuine (cols j)) :
    walshMarkEvent F rows cols ↔ ∀ i j,
      GraphEdge (walsh k l) (planeSupport (rows i)) (planeSupport (cols j)) ↔ F i j = true := by
  unfold walshMarkEvent
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [walsh_graphEdge_iff_det_ne_zero _ _ (hr i) (hc j), ← determinantMark_eq_true_iff]
  cases F i j <;> cases determinantMark (planePairing (rows i) (cols j)) <;> simp

/-- The mass of the specified incidence matrix for independent edge marks. -/
def walshMarkMass {a b : ℕ} (F : Fin a → Fin b → Bool) : ℝ :=
  let m := (univ.filter (fun ij : Fin a × Fin b => F ij.1 ij.2 = true)).card
  (3/8 : ℝ)^m * (5/8 : ℝ)^(a*b-m)

private def pairingArray {a b : ℕ} (rows : Fin a → PlaneData (Labels k l)) :
    (Fin b → PlaneData (Labels k l)) →ₗ[ZMod 2]
      (Fin a × Fin b → BinaryPairing) where
  toFun cols ij := planePairing (rows ij.1) (cols ij.2)
  map_add' x y := by
    funext ij u v
    exact map_add (pairingRight ((rows ij.1).2 u)) ((x ij.2).2 v) ((y ij.2).2 v)
  map_smul' c x := by
    funext ij u v
    exact map_smul (pairingRight ((rows ij.1).2 u)) c ((x ij.2).2 v)

private theorem pairingArray_surjective {a b : ℕ} (rows : Fin a → PlaneData (Labels k l))
    (h : LinearIndependent (ZMod 2) (fun j : Fin a × Fin 2 => (rows j.1).2 j.2)) :
    Function.Surjective (pairingArray (b := b) rows) := by
  intro M
  have he := pairing_surjective _ h
  choose y hy using fun (jt : Fin b × Fin 2) =>
    he (fun iu => M (iu.1, jt.1) iu.2 jt.2)
  refine Exists.intro (fun j => (0, fun t => y (j,t))) ?_
  funext ij u v
  exact congrFun (hy (ij.2,v)) (ij.1,u)

private theorem mark_count (s : Bool) :
    (univ.filter (fun M : BinaryPairing => determinantMark M = s)).card =
      if s then 6 else 10 := by
  cases s <;> decide

private theorem prob_one_mark (s : Bool) :
    Draw.prob (fun M : BinaryPairing => determinantMark M = s) =
      if s then (3/8 : ℝ) else 5/8 := by
  have hcard : Fintype.card BinaryPairing = 16 := by decide
  rw [Draw.prob_card, hcard]
  rw [filter_congr_decidable univ (fun M : BinaryPairing => determinantMark M = s)
    (fun _ => Classical.propDecidable _), mark_count]
  cases s <;> norm_num

private theorem prob_pi {J B : Type*} [Fintype J] [DecidableEq J] [Fintype B] (P : J → B → Prop) :
    Draw.prob (fun x : J → B => ∀ j, P j (x j)) =
      univ.prod (fun j => Draw.prob (P j)) := by
  classical
  have h : @Finset.filter (J → B) (fun x => ∀ j, P j (x j))
        (fun _ => Classical.propDecidable _) univ =
      Fintype.piFinset (fun j => @Finset.filter B (P j) (fun _ => Classical.propDecidable _) univ) := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [Draw.prob_card, h, Fintype.card_piFinset, Fintype.card_pi]
  simp only [Nat.cast_prod, ← prod_div_distrib, Draw.prob_card]

private theorem independent_marks_prob {a b : ℕ} (F : Fin a → Fin b → Bool) :
    Draw.prob (fun x : Fin a × Fin b → BinaryPairing =>
      ∀ ij, determinantMark (x ij) = F ij.1 ij.2) = walshMarkMass F := by
  classical
  rw [prob_pi (fun (ij : Fin a × Fin b) M => determinantMark M = F ij.1 ij.2)]
  simp only [prob_one_mark, walshMarkMass]
  let p (ij : Fin a × Fin b) := F ij.1 ij.2 = true
  let S := (univ : Finset (Fin a × Fin b))
  let f (ij : Fin a × Fin b) := if F ij.1 ij.2 then (3/8 : ℝ) else 5/8
  change S.prod f = (3/8 : ℝ)^(S.filter p).card * (5/8 : ℝ)^(a*b-(S.filter p).card)
  have ht : (S.filter p).prod f = (3/8 : ℝ)^(S.filter p).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro ij hi
    have hF : F ij.1 ij.2 = true := (mem_filter.mp hi).2
    simp [f, hF]
  have hf : (S.filter (fun ij => ¬ p ij)).prod f =
      (5/8 : ℝ)^(S.filter (fun ij => ¬ p ij)).card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro ij hi
    have hn := (mem_filter.mp hi).2
    simp [f, show Ne (F ij.1 ij.2) true from hn]
  have hcard : (S.filter (fun ij => ¬ p ij)).card = a*b-(S.filter p).card := by
    have he := card_filter_add_card_filter_not (s := S) p
    rw [show S.card = a*b by simp [S, Fintype.card_prod]] at he
    omega
  rw [← prod_filter_mul_prod_filter_not S p f, ht, hf, hcard]

private theorem prob_marks_of_independent {a b : ℕ} (F : Fin a → Fin b → Bool)
    (rows : Fin a → PlaneData (Labels k l))
    (h : LinearIndependent (ZMod 2) (fun j : Fin a × Fin 2 => (rows j.1).2 j.2)) :
    Draw.prob (walshMarkEvent F rows) = walshMarkMass F := by
  let P (M : Fin a × Fin b → BinaryPairing) : Prop :=
    ∀ ij, determinantMark (M ij) = F ij.1 ij.2
  have he : walshMarkEvent F rows = fun x => P (pairingArray rows x) := by
    funext x
    apply propext
    exact Iff.intro (fun h ij => h ij.1 ij.2) (fun h i j => h (i,j))
  rw [he, prob_linear_surjective _ (pairingArray_surjective rows h)]
  exact independent_marks_prob F

/-- The probability of a linear dependence among the row directions bounds the difference
between the sampled incidence mass and its independent edge mass. -/
theorem walsh_mark_probability {a b : ℕ} (F : Fin a → Fin b → Bool) :
    |Draw.prob (fun x : (Fin a → PlaneData (Labels k l)) ×
        (Fin b → PlaneData (Labels k l)) => walshMarkEvent F x.1 x.2) - walshMarkMass F| ≤
      (2 : ℝ) ^ (2*a) / Fintype.card (Labels k l) := by
  classical
  let R := Fin a → PlaneData (Labels k l)
  let mass (x : R) := Draw.prob (walshMarkEvent F x)
  let bad (x : R) : Prop := Not (LinearIndependent (ZMod 2)
    (fun j : Fin a × Fin 2 => (x j.1).2 j.2))
  have hm : And (0 ≤ walshMarkMass F) (walshMarkMass F ≤ 1) := by
    rw [← independent_marks_prob]
    exact And.intro (Draw.nonneg _) (Draw.le_one _)
  have hcard : (Fintype.card R : ℝ) ≠ 0 := by positivity
  have hdiff : (univ.sum mass) / Fintype.card R - walshMarkMass F =
      (univ.sum fun x => mass x - walshMarkMass F) / Fintype.card R := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [prob_prod_average]
  change abs ((univ.sum mass) / Fintype.card R - walshMarkMass F) ≤ _
  rw [hdiff, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card R)]
  apply le_trans _ (row_dependence_bound a)
  unfold Draw.prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x _
  by_cases hx : bad x
  · rw [Draw.ind, ite_eq_left hx, abs_le]
    constructor <;> linarith [hm.left, hm.right, Draw.nonneg (walshMarkEvent F x),
      Draw.le_one (walshMarkEvent F x)]
  · have hi : LinearIndependent (ZMod 2) (fun j : Fin a × Fin 2 => (x j.1).2 j.2) :=
      not_not.mp hx
    simp [mass, prob_marks_of_independent F x hi, Draw.ind, hi]

/-- With fixed incidence dimensions, the error vanishes as the Walsh order grows. -/
theorem walsh_mark_probability_tendsto {a b : ℕ} (F : Fin a → Fin b → Bool)
    (d e : ℕ → ℕ) (h : Tendsto (fun n => d n + e n) atTop atTop) :
    Tendsto (fun n => Draw.prob (fun x : (Fin a → PlaneData (Labels (d n) (e n))) ×
        (Fin b → PlaneData (Labels (d n) (e n))) => walshMarkEvent F x.1 x.2))
      atTop (𝓝 (walshMarkMass F)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun n => (2 : ℝ)^(2*a) / Fintype.card (Labels (d n) (e n)))
    (fun _ => dist_nonneg) (fun n => ?_) ?_
  · simpa only [Real.dist_eq] using walsh_mark_probability (k := d n) (l := e n) F
  · have hpow : Tendsto (fun n => (2 : ℝ)^(d n + e n)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp h
    simpa only [card_labels, Nat.cast_pow, Nat.cast_ofNat] using
      hpow.const_div_atTop ((2 : ℝ)^(2*a))

end Probability
end WholeLines
