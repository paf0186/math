import Young.Sparse
import ButsonTowers.ShortIntervalPacket

open Finset Matrix ButsonTowers.ShortIntervalPacket
namespace Young

theorem certificateWidth {q w : ℕ} [NeZero q] (s : Certificate q w)
    (col : ∀ t, twoColours (s.taps t)ᵀ) : R (2*q) (2^w) := by
  let I := Fin (2^w) × Fin 2
  let V (i : I × ZMod q) (l : ZMod q × Fin 2) (a : Fin (2^w)) :=
    s.taps (l.1 - i.2) (a,l.2) i.1
  refine sparseWidth (ι := I × ZMod q) (L := ZMod q × Fin 2)
    (by simp [I, ZMod.card]; ring) (by simp [ZMod.card, mul_comm]) V
    (fun i l => col (l.1-i.2) i.1 l.2) ?_
  rintro ⟨i,u⟩ ⟨j,v⟩ ne
  have hg : (∑ t, (s.taps t)ᵀ * s.taps (t+(u-v))) i j = 0 := by
    by_cases he : u = v
    · subst v
      have hij : i ≠ j := fun eq => ne (Prod.ext eq rfl)
      simp only [sub_self, add_zero, s.energy, Matrix.smul_apply, Matrix.one_apply,
        if_neg hij, smul_zero]
    · rw [periodize s.taps (u-v) (sub_ne_zero.mpr he) s.lags]; rfl
  simp only [V, Fintype.sum_prod_type]
  rw [← hg, Matrix.sum_apply]
  apply Fintype.sum_equiv (Equiv.subRight u)
  intro x
  simp only [Equiv.subRight_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_prod_type, show x-u+(u-v) = x-v by abel]
  rw [sum_comm]
end Young
