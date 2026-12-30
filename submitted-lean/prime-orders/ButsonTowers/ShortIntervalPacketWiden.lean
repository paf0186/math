import ButsonTowers.ShortIntervalPacket
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace ButsonTowers.ShortIntervalPacket

variable {ι σ δ : Type} [Fintype ι] [Fintype σ] [Fintype δ]
variable [DecidableEq ι] [DecidableEq σ] [DecidableEq δ]

private def axis (e : σ ≃ ι × δ) : σ × Fin 2 ≃ (ι × Fin 2) × δ where
  toFun x := (((e x.1).1,x.2),(e x.1).2)
  invFun y := (e.symm (y.1.1,y.2),y.1.2)
  left_inv x := by simp
  right_inv y := by simp

private def copies (e : σ ≃ ι × δ) :
    Matrix (ι×Fin 2) (ι×Fin 2) ℚ →+* Matrix (σ×Fin 2) (σ×Fin 2) ℚ :=
  (Matrix.reindexRingEquiv ℚ (axis e).symm).toRingHom.comp
    ((Matrix.blockDiagonalRingHom (ι×Fin 2) δ ℚ).comp (Pi.constRingHom _ _))

private theorem copies_apply (e : σ ≃ ι × δ) (M : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (i j : σ×Fin 2) :
    copies e M i j = if (e i.1).2=(e j.1).2 then M ((e i.1).1,i.2) ((e j.1).1,j.2) else 0 :=
  rfl

private theorem copies_transpose (e : σ ≃ ι × δ) (M : Matrix (ι×Fin 2) (ι×Fin 2) ℚ) :
    (copies e M).transpose=copies e M.transpose := by
  ext i j
  simp [Matrix.transpose_apply,copies_apply,eq_comm]

private theorem copies_colours (e : σ ≃ ι × δ) (M : Matrix (ι×Fin 2) (ι×Fin 2) ℚ)
    (h : twoColours M) : twoColours (copies e M) := by
  intro x c
  obtain ⟨j,s,z⟩ := h ((e x.1).1,x.2) c
  refine ⟨e.symm (j,(e x.1).2),by simpa [copies_apply] using s,?_⟩
  intro k ne
  rw [copies_apply]
  split
  next eq =>
    apply z
    intro same
    apply ne
    apply e.injective
    simp [Prod.ext_iff,same,eq]
  next => rfl

theorem widen_certificate {q w v : ℕ} [NeZero q] (s : Certificate q w)
    (other : ∀ t, twoColours (s.taps t).transpose) (le : w≤v) :
    ∃ t : Certificate q v, ∀ j, twoColours (t.taps j).transpose := by
  classical
  let e : Fin (2^v) ≃ Fin (2^w) × Fin (2^(v-w)) :=
    Fintype.equivOfCardEq (by simp [←pow_add,Nat.add_sub_of_le le])
  let f := copies e
  have tr (M) : (f M).transpose=f M.transpose := copies_transpose e M
  refine ⟨⟨fun t => f (s.taps t),fun t => copies_colours e _ (s.colours t),?_,?_⟩,?_⟩
  · simp only [tr,←map_mul,←map_sum,s.energy]
    rw [← Nat.cast_ofNat (R := ℚ) (n:=2),← Nat.cast_mul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul,map_nsmul,map_one]
  · intro j hj
    have id : forward (fun x => f (s.taps x)) j=f (forward s.taps j) := by
      rw [forward,forward,map_sum]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp [tr]
    rw [id,s.lags j hj,map_zero]
  · intro j
    dsimp only
    rw [tr]
    exact copies_colours e _ (other j)

end ButsonTowers.ShortIntervalPacket
