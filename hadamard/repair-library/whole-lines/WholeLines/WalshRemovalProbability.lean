import WholeLines.WalshRemovalPositions

/-! Uniform bounds for collisions and additional closed quadruples. -/

open Finset Identification
open scoped BigOperators

noncomputable section

namespace WholeLines
open Classical

variable {a k l : ℕ}

private abbrev Parameter := Unit ⊕ Fin 2

private def affineCoeff (z : PlaneCoeff) : Parameter → ZMod 2 :=
  Sum.elim (fun _ => 1) z

private theorem partial_affineCoeff (T : Finset PlaneCoeff) (hT : T.Nonempty)
    (hfull : T ≠ univ) : ∃ j, (∑ z ∈ T, affineCoeff z j) = 1 := by
  have h : ∀ U : Finset PlaneCoeff, U.Nonempty → U ≠ univ →
      ∃ j, (∑ z ∈ U, affineCoeff z j) = 1 := by decide
  exact h T hT hfull

private def flatDraw (a : ℕ) (V : Type*) :
    (Fin a × Parameter → V) ≃ (Fin a → PlaneData V) where
  toFun x i := (x (i, .inl ()), fun j => x (i, .inr j))
  invFun d x := x.2.elim (fun _ => (d x.1).1) (d x.1).2
  left_inv x := by
    ext q
    rcases q with ⟨i, ⟨⟩ | j⟩ <;> rfl
  right_inv d := by
    funext i
    exact Prod.eta _

private def positionCoeff (S : Finset (Labels k l)) (j : Fin a × Parameter) :
    RemovalPosition a S → ZMod 2
  | .inl (i, z) => if i = j.1 then affineCoeff z j.2 else 0
  | .inr _ => 0

private def oldValue (S : Finset (Labels k l)) : RemovalPosition a S → Labels k l :=
  Sum.elim (fun _ => 0) Subtype.val

private theorem removalValue_flat (S : Finset (Labels k l))
    (x : Fin a × Parameter → Labels k l) (p : RemovalPosition a S) :
    removalValue S (flatDraw a _ x) p =
      oldValue S p + ∑ j, positionCoeff S j p • x j := by
  rcases p with (⟨i, z⟩ | s)
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Fintype.sum_sum_type]
      simp [removalValue, flatDraw, oldValue, positionCoeff, affineCoeff, planeSlots]
    · intro j _ hji
      simp [positionCoeff, Ne.symm hji]
    · simp
  · simp [removalValue, oldValue, positionCoeff]

private theorem removal_sum_flat (S : Finset (Labels k l)) (T : Finset (RemovalPosition a S))
    (x : Fin a × Parameter → Labels k l) :
    ∑ p ∈ T, removalValue S (flatDraw a _ x) p =
      (∑ p ∈ T, oldValue S p) + ∑ j, (∑ p ∈ T, positionCoeff S j p) • x j := by
  simp_rw [removalValue_flat, sum_add_distrib, sum_smul]
  congr 1
  exact sum_comm

private theorem posCoeff_sum (S : Finset (Labels k l)) (T : Finset (RemovalPosition a S))
    (i : Fin a) (j : Parameter) :
    ∑ p ∈ T, positionCoeff S (i, j) p =
      ∑ z ∈ univ.filter (fun z => Sum.inl (i, z) ∈ T), affineCoeff z j := by
  classical
  calc
    _ = ∑ p ∈ univ.filter (· ∈ T), positionCoeff S (i, j) p := by
      rw [filter_mem_eq_inter, univ_inter]
    _ = ∑ p : RemovalPosition a S, if p ∈ T then positionCoeff S (i, j) p else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ T <;> simp [hp]
    _ = _ := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_filter]
      have hold : (∑ s : S, if Sum.inr s ∈ T then positionCoeff S (i, j) (Sum.inr s) else 0) = 0 := by
        simp [positionCoeff]
      rw [hold, add_zero, sum_eq_single i]
      · apply sum_congr rfl
        intro z _
        by_cases hz : Sum.inl (i, z) ∈ T <;> simp [hz, positionCoeff]
      · intro i' _ hne
        simp [positionCoeff, hne]
      · simp

private theorem removal_nonzero_coeff (S : Finset (Labels k l))
    (T : Finset (RemovalPosition a S)) (hcard : T.card ≤ 4) {p : InsertedSlot a}
    (hp : Sum.inl p ∈ T) (hn : T ≠ removalBlock S p.1) :
    ∃ j, (∑ q ∈ T, positionCoeff S j q) = 1 := by
  let U := univ.filter (fun z : PlaneCoeff => Sum.inl (p.1, z) ∈ T)
  have hU : U.Nonempty := ⟨p.2, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  have hfull : U ≠ univ := by
    intro he
    apply hn (eq_of_subset_of_card_le ?_ ?_).symm
    · intro q hq
      obtain ⟨z, rfl⟩ := mem_removalBlock.mp hq
      have hz : z ∈ U := he.symm ▸ mem_univ z
      exact (mem_filter.mp hz).2
    · simpa using hcard
  obtain ⟨j, hj⟩ := partial_affineCoeff U hU hfull
  exact ⟨(p.1, j), (posCoeff_sum S T p.1 j).trans hj⟩

private theorem removal_sum_prob (S : Finset (Labels k l)) (T : Finset (RemovalPosition a S))
    (hcard : T.card ≤ 4) {p : InsertedSlot a}
    (hp : Sum.inl p ∈ T) (hn : T ≠ removalBlock S p.1) :
    Draw.prob (fun d : Fin a → PlaneData (Labels k l) =>
      ∑ q ∈ T, removalValue S d q = 0) ≤ (Fintype.card (Labels k l) : ℝ)⁻¹ := by
  obtain ⟨j, hj⟩ := removal_nonzero_coeff S T hcard hp hn
  let E (x : Fin a × Parameter → Labels k l) :=
    ∑ q ∈ T, removalValue S (flatDraw a _ x) q = 0
  have he (x : Fin a × Parameter → Labels k l) (v : Labels k l) :
      E (Function.update x j v) ↔
      (∑ p ∈ T, oldValue S p) +
        (∑ i ∈ univ.erase j, (∑ p ∈ T, positionCoeff S i p) • x i) + v = 0 := by
    unfold E
    rw [removal_sum_flat, ← sum_erase_add _ _ (mem_univ j), hj, one_smul,
      Function.update_self, ← add_assoc]
    have hu :
        (∑ i ∈ univ.erase j, (∑ p ∈ T, positionCoeff S i p) • Function.update x j v i) =
        ∑ i ∈ univ.erase j, (∑ p ∈ T, positionCoeff S i p) • x i := by
      apply sum_congr rfl
      intro i hi
      rw [Function.update_of_ne (mem_erase.mp hi).1]
    rw [hu]
  have hf := Draw.fresh j (fun _ => True) E (by simp) (by
    intro x v w hv hw
    exact add_left_cancel ((he x v).mp hv |>.trans ((he x w).mp hw).symm))
  have hprob : Draw.prob E =
      Draw.prob (fun d : Fin a → PlaneData (Labels k l) => ∑ q ∈ T, removalValue S d q = 0) := by
    unfold Draw.prob E
    rw [Fintype.card_congr (flatDraw a (Labels k l))]
    congr 1
    exact Equiv.sum_comp (flatDraw a (Labels k l))
      (fun d => Draw.ind (∑ q ∈ T, removalValue S d q = 0))
  simpa [hprob, Draw.prob_true] using hf

private abbrev Candidate {k l : ℕ} (a : ℕ) (S : Finset (Labels k l)) :=
  InsertedSlot a × Finset (RemovalPosition a S)

private def candidates (a : ℕ) (S : Finset (Labels k l)) : Finset (Candidate a S) :=
  univ ×ˢ (univ.powersetCard 1 ∪ univ.powersetCard 3)

private def candidateEvent (S : Finset (Labels k l)) (e : Candidate a S)
    (d : Fin a → PlaneData (Labels k l)) : Prop :=
  let T := insert (Sum.inl e.1) e.2
  Sum.inl e.1 ∉ e.2 ∧ T ≠ removalBlock S e.1.1 ∧ ∑ p ∈ T, removalValue S d p = 0

private theorem candidateEvent_prob (S : Finset (Labels k l)) (e : Candidate a S)
    (he : e ∈ candidates a S) :
    Draw.prob (candidateEvent S e) ≤ (Fintype.card (Labels k l) : ℝ)⁻¹ := by
  let T := insert (Sum.inl e.1) e.2
  by_cases hb : T = removalBlock S e.1.1
  · have hfalse : candidateEvent S e = fun _ => False := by
      funext d
      change (Sum.inl e.1 ∉ e.2 ∧ T ≠ removalBlock S e.1.1 ∧
        ∑ p ∈ T, removalValue S d p = 0) = False
      simp [hb]
    simp [hfalse, Draw.prob, Draw.ind]
  · have hc : e.2.card = 1 ∨ e.2.card = 3 := by
      simpa [candidates] using he
    have hT : T.card ≤ 4 := (card_insert_le _ _).trans (by omega)
    exact (Draw.mono (fun _ h => h.2.2)).trans
      (removal_sum_prob S T hT (mem_insert_self _ _) hb)

private theorem removalBad_candidate (S : Finset (Labels k l)) (d : Fin a → PlaneData (Labels k l))
    (h : removalBad S d) : ∃ e ∈ candidates a S, candidateEvent S e d := by
  have hc (p : InsertedSlot a) (q : RemovalPosition a S) (hpq : Sum.inl p ≠ q)
      (he : removalValue S d (.inl p) = removalValue S d q) :
      ∃ e ∈ candidates a S, candidateEvent S e d := by
    refine ⟨(p, {q}), by simp [candidates], ?_⟩
    have hn : Sum.inl p ∉ ({q} : Finset (RemovalPosition a S)) := by simpa using hpq
    refine ⟨hn, ?_, ?_⟩
    · intro hblock
      have hh := congrArg card hblock
      simp [card_insert_of_notMem hn] at hh
    · rw [sum_insert hn, sum_singleton, he]
      have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
      ext <;> simp [h2]
  rcases h with h | ⟨T, hT, ⟨p, hp⟩, hn, hsum⟩
  · unfold Function.Injective at h
    push Not at h
    obtain ⟨p, q, he, hne⟩ := h
    cases p with
    | inl p => exact hc p q hne he
    | inr p =>
      cases q with
      | inl q => exact hc q (.inr p) (Ne.symm hne) he.symm
      | inr q => exact False.elim (hne (congrArg Sum.inr (Subtype.ext he)))
  · have hcard : (T.erase (Sum.inl p)).card = 3 := by
      rw [card_erase_of_mem hp, hT]
    refine ⟨(p, T.erase (.inl p)), by simp [candidates, hcard], ?_⟩
    refine ⟨notMem_erase _ _, ?_⟩
    simpa [insert_erase hp] using And.intro (hn p.1) hsum

/-- A collision or additional closed quadruple costs at most this explicit
constant times the cube of the fixed remainder size plus one, divided by the order. -/
theorem removal_bad_le (S : Finset (Labels k l)) :
    Draw.prob (fun d : Fin a → PlaneData (Labels k l) => removalBad S d) ≤
      (4 * (a : ℝ) * ((4 * a + 1)^3 + (4 * a + 1))) * (S.card + 1)^3 /
        Fintype.card (Labels k l) := by
  let N := 4 * a + S.card
  have hN : Fintype.card (RemovalPosition a S) = N := by
    simp [N, PlaneCoeff, ZMod.card, mul_comm]
  have hsize : (candidates a S).card ≤ 4 * a * (N ^ 3 + N) := by
    rw [candidates, card_product, card_univ]
    have hin : Fintype.card (InsertedSlot a) = 4 * a := by
      simp [PlaneCoeff, ZMod.card, mul_comm]
    rw [hin]
    apply Nat.mul_le_mul_left
    refine (card_union_le _ _).trans ?_
    rw [card_powersetCard, card_powersetCard, card_univ, hN, add_comm]
    gcongr
    · exact Nat.choose_le_pow _ _
    · simp
  have hu := Draw.union_le _ (candidates a S) (candidateEvent S) (removalBad_candidate S)
  refine hu.trans ((sum_le_card_nsmul _ _ _ (fun e he => candidateEvent_prob S e he)).trans ?_)
  rw [nsmul_eq_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hcast : ((candidates a S).card : ℝ) ≤ 4 * (a : ℝ) * ((N : ℝ)^3 + N) := by
    exact_mod_cast hsize
  refine hcast.trans ?_
  have hN' : (N : ℝ) ≤ (4 * a + 1) * (S.card + 1) := by
    push_cast [N]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) S.card)]
  have hS : (S.card : ℝ) + 1 ≤ (S.card + 1)^3 := by
    have hs : (1 : ℝ) ≤ S.card + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
    simpa using (pow_le_pow_right₀ hs (show 1 ≤ 3 by decide))
  have hlinear : (N : ℝ) ≤ (4 * a + 1) * (S.card + 1)^3 :=
    hN'.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  calc
    _ ≤ 4 * (a : ℝ) *
        (((4 * a + 1) * (S.card + 1))^3 + (4 * a + 1) * (S.card + 1)^3) := by gcongr
    _ = _ := by ring

end WholeLines
