import ListRepair.Walsh

/-! Rectangular trades for arbitrary binary subspaces.
See Hexagon 2612.04791, Theorem 11.5 and its proof. -/
open Finset Matrix Identification
noncomputable section
namespace ListRepair
open Classical

variable {a b : ℕ} (U : Submodule (ZMod 2) (Labels a b))

def annihilates (v : Labels a b) : Prop := ∀ u ∈ U, walsh a b u v = 1

def subspaceTrade : Matrix (Labels a b) (Labels a b) ℚ :=
  fun u v => if u ∈ U ∧ annihilates U v then -walsh a b u v else walsh a b u v

theorem subspace_diff (u v : Labels a b) :
    subspaceTrade U u v ≠ walsh a b u v ↔ u ∈ U ∧ annihilates U v := by
  unfold subspaceTrade
  rcases walsh_sign u v with h|h <;> rw [h] <;> split <;> norm_num <;> tauto

theorem annihilates_iff (v : Labels a b) :
    annihilates U v ↔ ∀ u ∈ U, u.1 ⬝ᵥ v.1 + u.2 ⬝ᵥ v.2 = 0 := by
  norm_num [annihilates,walsh,bitSign]

theorem subspace_sum (v : Labels a b) :
    (∑ u : U, walsh a b u v) = Fintype.card U * indicator (annihilates U v) := by
  by_cases h : annihilates U v
  · simp [indicator,h,show ∀ u : U, walsh a b u v = 1 from fun u => h u u.property]
  obtain ⟨x,hx,hne⟩ := not_forall.mp (show ¬∀ x : Labels a b, x ∈ U → walsh a b x v = 1
    from h) |>.imp (fun _ => not_imp.mp)
  have he := Equiv.sum_comp (Equiv.addRight (⟨x,hx⟩ : U)) (fun u : U => walsh a b u v)
  have hm := (walsh_sign x v).resolve_left hne
  change (∑ u : U, walsh a b (u.val + x) v) = ∑ u : U, walsh a b u v at he
  simp only [walsh_add,hm,mul_neg_one,sum_neg_distrib] at he
  simpa [indicator,h] using CharZero.neg_eq_self_iff.mp he

theorem subspace_dot (y : Labels a b) :
    (Fintype.card U:ℚ) * (∑ j, indicator (annihilates U j) * walsh a b y j) =
      if y ∈ U then order (Labels a b) else 0 := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,← subspace_sum,Finset.sum_mul]
  rw [sum_comm]
  have e (u : U) : (∑ j, walsh a b u j * walsh a b y j) =
      if (u : Labels a b) = y then order (Labels a b) else 0 := by
    simpa only [Matrix.mul_apply,transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,mul_ite,mul_one,mul_zero] using
      congrArg (fun M : Matrix (Labels a b) (Labels a b) ℚ => M u y)
        (walsh_hadamard a b).2.2
  simp_rw [e]
  by_cases h : y ∈ U
  · rw [ite_eq_left h,sum_eq_single (⟨y,h⟩ : U)]
    · simp
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Subtype.ext he))
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun u _ => ite_eq_right (fun he : u.val = y => h (he ▸ u.property))

theorem subspace_distance :
    size (fun i j => subspaceTrade U i j ≠ walsh a b i j) = (2 : ℚ)^(a+b) := by
  have h := subspace_dot U 0
  have h0 (j : Labels a b) : walsh a b 0 j = 1 := by simp [walsh,bitSign]
  simp only [h0,mul_one,U.zero_mem,ite_true,order,card_labels,Nat.cast_pow,Nat.cast_ofNat] at h
  rw [← h]
  simp only [size,rowCount,subspace_diff]
  have hc : Fintype.card U = (univ.filter (fun i => i ∈ U)).card := by
    exact Fintype.card_subtype _
  rw [hc,← nsmul_eq_mul,← sum_const,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ U <;> simp [indicator,hi]

theorem subspace_cross {x y : Labels a b} (hx : x ∈ U) (hy : y ∉ U) :
    (∑ j, subspaceTrade U x j * subspaceTrade U y j) =
      ∑ j, walsh a b x j * walsh a b y j := by
  have he := subspace_dot U y
  rw [ite_eq_right hy] at he
  have hz := (mul_eq_zero.mp he).resolve_left (by positivity)
  have e (j : Labels a b) :
      subspaceTrade U x j * subspaceTrade U y j = walsh a b x j * walsh a b y j -
        2 * (indicator (annihilates U j) * walsh a b y j) := by
    by_cases h : annihilates U j
    · simp [subspaceTrade,h,hx,hy,indicator,h x hx]
      ring
    · simp [subspaceTrade,h,indicator]
  simp_rw [e]
  rw [sum_sub_distrib,← Finset.mul_sum,hz,mul_zero,sub_zero]

theorem subspace_hadamard : ButsonTowers.IsHadamard (subspaceTrade U) := by
  obtain ⟨hn,_,hg⟩ := walsh_hadamard a b
  refine ⟨hn,?_,?_⟩
  · intro i j
    unfold subspaceTrade
    rcases walsh_sign i j with e|e <;> rw [e] <;> split <;> norm_num
  · rw [← hg]
    ext i k
    simp only [Matrix.mul_apply,transpose_apply]
    by_cases hi : i ∈ U <;> by_cases hk : k ∈ U
    · apply sum_congr rfl
      intro j _
      by_cases h : annihilates U j <;> simp [subspaceTrade,hi,hk,h]
    · exact subspace_cross U hi hk
    · simpa only [mul_comm] using subspace_cross U hk hi
    · simp [subspaceTrade,hi,hk]

theorem subspace_injective (a b : ℕ) :
    Function.Injective (subspaceTrade (a := a) (b := b)) := by
  intro U V h
  have aux (W : Submodule (ZMod 2) (Labels a b)) : annihilates W 0 :=
    fun i _ => by simp [walsh,bitSign]
  ext i
  simpa only [subspace_diff,aux,and_true] using
    (show subspaceTrade U i 0 ≠ walsh a b i 0 ↔ subspaceTrade V i 0 ≠ walsh a b i 0 by rw [h])

end ListRepair
