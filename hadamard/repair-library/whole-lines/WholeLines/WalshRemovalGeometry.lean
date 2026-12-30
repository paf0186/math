import WholeLines.Closed
import WholeLines.Uniform
import WholeLines.WalshPlanes

/-! Closed sets and the encodings of a specified Walsh plane. -/

open Finset Matrix Identification
open scoped BigOperators

noncomputable section

namespace WholeLines

abbrev PlaneCoeff := Fin 2 → ZMod 2

theorem walsh_mem_closedSets {k l : ℕ} {Q : Finset (Labels k l)} :
    Q ∈ closedSets (walsh k l) ↔ Q.card = 4 ∧ ∑ q ∈ Q, q = 0 := by
  classical
  have hprod (j : Labels k l) :
      (∏ q ∈ Q, walsh k l q j) = walsh k l (∑ q ∈ Q, q) j := by
    induction Q using Finset.induction_on with
    | empty => simp [walsh, bitSign]
    | @insert x T hx ih => rw [prod_insert hx, sum_insert hx, walsh_add, ih]
  rw [mem_closedSets]
  simp only [hprod]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h
    let s := ∑ q ∈ Q, q
    have hsign (j : Labels k l) : walsh k l s j = 1 := by
      rw [h j 0]
      simp [walsh, bitSign]
    apply Prod.ext
    · ext i
      have hi := hsign (Pi.single i 1, 0)
      by_contra hn
      simp [walsh, bitSign, show s.1 i ≠ 0 from hn] at hi
      norm_num at hi
    · ext i
      have hi := hsign (0, Pi.single i 1)
      by_contra hn
      simp [walsh, bitSign, show s.2 i ≠ 0 from hn] at hi
      norm_num at hi
  · intro h i j
    simp [h, walsh, bitSign]

section Encoding

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

private theorem binary_add_self (x : V) : x + x = 0 := by
  rw [← one_smul (ZMod 2) x, ← add_smul]
  rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul]

private def coeffOfFin (i : Fin 4) : PlaneCoeff :=
  ![![0, 0], ![1, 0], ![0, 1], ![1, 1]] i

private def coeffEquiv : Fin 4 ≃ PlaneCoeff :=
  Equiv.ofBijective coeffOfFin (by decide)

private theorem slots_zero (p : PlaneData V) :
    planeSlots p (coeffEquiv 0) = p.1 := by
  simp [planeSlots, coeffEquiv, coeffOfFin, Fin.sum_univ_two]

private theorem slots_one (p : PlaneData V) :
    planeSlots p (coeffEquiv 1) = p.1 + p.2 0 := by
  simp [planeSlots, coeffEquiv, coeffOfFin, Fin.sum_univ_two]

private theorem slots_two (p : PlaneData V) :
    planeSlots p (coeffEquiv 2) = p.1 + p.2 1 := by
  simp [planeSlots, coeffEquiv, coeffOfFin, Fin.sum_univ_two]

private theorem slots_three (p : PlaneData V) :
    planeSlots p (coeffEquiv 3) = p.1 + p.2 0 + p.2 1 := by
  simp [planeSlots, coeffEquiv, coeffOfFin, Fin.sum_univ_two, add_assoc]

private theorem slots_fourth (p : PlaneData V) :
    planeSlots p (coeffEquiv 3) =
      planeSlots p (coeffEquiv 0) + planeSlots p (coeffEquiv 1) +
        planeSlots p (coeffEquiv 2) := by
  rw [slots_zero, slots_one, slots_two, slots_three]
  calc
    _ = (p.1 + p.2 0 + p.2 1) + (p.1 + p.1) := by
      rw [binary_add_self, add_zero]
    _ = _ := by abel

theorem planeSlots_sum (p : PlaneData V) : ∑ z, planeSlots p z = 0 := by
  rw [← Equiv.sum_comp coeffEquiv (planeSlots p), Fin.sum_univ_four, slots_fourth]
  have h (z : Fin 4) := binary_add_self (planeSlots p (coeffEquiv z))
  calc
    _ = (planeSlots p (coeffEquiv 0) + planeSlots p (coeffEquiv 0)) +
        (planeSlots p (coeffEquiv 1) + planeSlots p (coeffEquiv 1)) +
        (planeSlots p (coeffEquiv 2) + planeSlots p (coeffEquiv 2)) := by abel
    _ = 0 := by rw [h, h, h, add_zero, add_zero]

private def encodeSlots (f : PlaneCoeff → V) : PlaneData V :=
  (f (coeffEquiv 0), ![f (coeffEquiv 1) - f (coeffEquiv 0),
    f (coeffEquiv 2) - f (coeffEquiv 0)])

private theorem encodeSlots_slots (p : PlaneData V) : encodeSlots (planeSlots p) = p := by
  have hc (x y : V) : x + y - x = y := by abel
  apply Prod.ext
  · exact slots_zero p
  · funext i
    fin_cases i <;> simp [encodeSlots, slots_zero, slots_one, slots_two, hc]

private theorem slots_encodeSlots (f : PlaneCoeff → V) (hf : ∑ z, f z = 0) :
    planeSlots (encodeSlots f) = f := by
  have hc (x y : V) : x + (y - x) = y := by abel
  rw [← Equiv.sum_comp coeffEquiv f, Fin.sum_univ_four] at hf
  have he : f (coeffEquiv 3) = f (coeffEquiv 0) + f (coeffEquiv 1) + f (coeffEquiv 2) := by
    have hd := binary_add_self (f (coeffEquiv 3))
    calc
      _ = (f (coeffEquiv 0) + f (coeffEquiv 1) + f (coeffEquiv 2) +
          f (coeffEquiv 3)) + f (coeffEquiv 3) := by rw [hf, zero_add]
      _ = _ := by rw [add_assoc, hd, add_zero]
  funext z
  obtain ⟨i, rfl⟩ := coeffEquiv.surjective z
  fin_cases i
  · exact slots_zero _
  · simp [slots_one, encodeSlots, hc]
  · simp [slots_two, encodeSlots, hc]
  · change planeSlots (encodeSlots f) (coeffEquiv 3) = f (coeffEquiv 3)
    rw [slots_fourth, slots_zero, slots_one, slots_two, he]
    simp [encodeSlots, hc]

variable [DecidableEq V]

theorem planeSupport_card (p : PlaneData V) (h : planeGenuine p) :
    (planeSupport p).card = 4 := by
  rw [planeSupport, card_image_of_injective _ h, card_univ, ← Fintype.card_congr coeffEquiv]
  exact Fintype.card_fin 4

theorem planeGenuine_of_card {p : PlaneData V} (h : (planeSupport p).card = 4) :
    planeGenuine p := by
  intro x y hxy
  apply (card_image_iff.mp ?_) (mem_univ x) (mem_univ y) hxy
  rw [← planeSupport, h, card_univ, ← Fintype.card_congr coeffEquiv, Fintype.card_fin]

theorem planeSupport_sum (p : PlaneData V) (h : planeGenuine p) :
    ∑ z ∈ planeSupport p, z = 0 := by
  rw [planeSupport, sum_image (fun _ _ _ _ he => h he)]
  exact planeSlots_sum p

theorem plane_encoding_card [Fintype V] (Q : Finset V) (hQ : Q.card = 4)
    (hz : ∑ q ∈ Q, q = 0) :
    Fintype.card {p : PlaneData V // planeSupport p = Q} = 24 := by
  classical
  have hsum (f : {f : PlaneCoeff → V // univ.image f = Q}) : ∑ z, f.val z = 0 := by
    have hinj : Function.Injective f.val := by
      intro x y hxy
      apply (card_image_iff.mp ?_) (mem_univ x) (mem_univ y) hxy
      rw [f.property, hQ, card_univ, ← Fintype.card_congr coeffEquiv, Fintype.card_fin]
    calc
      (∑ z, f.val z) = ∑ q ∈ univ.image f.val, q :=
        (sum_image (f := id) (fun _ _ _ _ he => hinj he)).symm
      _ = 0 := by rw [f.property, hz]
  let e : {p : PlaneData V // planeSupport p = Q} ≃
      {f : PlaneCoeff → V // univ.image f = Q} :=
    { toFun p := ⟨planeSlots p, p.property⟩
      invFun f := ⟨encodeSlots f, by rw [planeSupport, slots_encodeSlots _ (hsum f), f.property]⟩
      left_inv p := by
        apply Subtype.ext
        exact encodeSlots_slots p.val
      right_inv f := by
        apply Subtype.ext
        exact slots_encodeSlots f.val (hsum f) }
  rw [Fintype.card_congr e, Fintype.card_subtype]
  have hc : Fintype.card PlaneCoeff = 4 := by
    rw [← Fintype.card_congr coeffEquiv, Fintype.card_fin]
  rw [Draw.image_count _ _ (hQ.trans hc.symm), hc]
  decide

end Encoding

end WholeLines
