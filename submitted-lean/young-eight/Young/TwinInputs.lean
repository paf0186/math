import Young.Inputs
import Young.Half
import Young.Results

/-! The Hadamard inputs of the skew pairing, in blocks of side four. -/
open Matrix
namespace Young
namespace TwinInputs

noncomputable def walsh : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;1,-1]

theorem walsh_hadamard : walsh.IsHadamard := by
  refine IsHadamard.of_mul_conjTranspose ?_ ?_ (IsRegular.of_ne_zero (by simp))
  · intro i j
    fin_cases i <;> fin_cases j <;> constructor <;> simp [walsh]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [walsh, Matrix.mul_apply, Fin.sum_univ_two]

theorem walsh_symm (i j : Fin 2) : walsh j i = walsh i j := by
  fin_cases i <;> fin_cases j <;> simp [walsh]

theorem family_symm (side : Bool) {w : ℕ} {p : ℝ} {A B : Matrix (Fin w) (Fin w) ℝ}
    (h : ConferenceBlocks p A B) (i j : Fin w) :
    Quaternion.family side A B j i = Quaternion.family side A B i j := by
  have sa : (A+1)ᵀ = A+1 := by simp [h.symmA]
  have sd : (A-1)ᵀ = A-1 := by simp [h.symmA]
  have ea : (A+1) j i = (A+1) i j := congrFun (congrFun sa i) j
  have ed : (A-1) j i = (A-1) i j := congrFun (congrFun sd i) j
  have eb : B j i = B i j := congrFun (congrFun h.symmB i) j
  rw [Quaternion.family, Quaternion.family, ea, ed, eb]

theorem family_block (side : Bool) {w : ℕ} (hw : 0 < w) {A B : Matrix (Fin w) (Fin w) ℝ}
    (h : ConferenceBlocks ((2*w-1 : ℕ) : ℝ) A B) :
    BlockHadamard (Quaternion.family side A B) :=
  ⟨(Quaternion.familyHadamard side hw h).1, (Quaternion.familyHadamard side hw h).2⟩

theorem twisted {n : ℕ} {P : Fin n → Fin n → Matrix (Fin 4) (Fin 4) ℝ}
    (h : BlockHadamard P) : BlockHadamard fun i j => P i j * Quaternion.twist := by
  have neg {x : ℝ} (hx : x ∈ unitary ℝ) : -x ∈ unitary ℝ := by
    constructor <;> simpa using hx.1
  refine ⟨fun i j a b => ?_, ?_⟩
  · have u := h.unit i j a
    fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four, Quaternion.twist, u, neg]
  · rw [← h.gram]
    ext ⟨i,a⟩ ⟨j,b⟩
    change ∑ x : Fin n × Fin 4, (P i x.1 * Quaternion.twist) a x.2 *
        (P j x.1 * Quaternion.twist) b x.2 = ∑ x : Fin n × Fin 4, P i x.1 a x.2 * P j x.1 b x.2
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : P i k * Quaternion.twist * (P j k * Quaternion.twist)ᵀ = P i k * (P j k)ᵀ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Quaternion.twist,
        Quaternion.twist_orth, Matrix.one_mul]
    exact congrFun (congrFun e a) b

end TwinInputs

open TwinInputs in
set_option linter.unusedVariables false in
theorem twinInputs (u v q : ℕ) (ou : Odd u) (ov : Odd v) (le : 2*u ≤ v)
    (cong : u ≡ v [MOD 4]) (modq : q ≡ 3 [MOD 4]) (pq : q.Prime)
    (pu : (2*u-1).Prime) (pv : (2*v-1).Prime) (pl : (u+v-1).Prime)
    (pa : ((q+1)*(u+v)-2*u-1).Prime) :
    let L := u+v
    let a := (q+1)*L-2*u
    ∃ HL HR HC HA, BlockHadamard (n:=L) HL ∧ BlockHadamard (n:=v) HR ∧
      BlockHadamard (n:=u) HC ∧ BlockHadamard (n:=a) HA ∧ BlocksCommute HA HC ∧
      (∀ i j, HL j i = HL i j) ∧ (∀ i j, HR j i = HR i j) ∧
      (∀ i j x y, (HL i j * (HR x y)ᵀ)ᵀ = HL i j * (HR x y)ᵀ) := by
  intro L a
  obtain ⟨m,hm,om⟩ : ∃ m, L = 2*m ∧ Odd m := by
    obtain ⟨s,hs⟩ := ou
    unfold Nat.ModEq at cong
    exact ⟨(u+v)/2, by omega, by rw [Nat.odd_iff]; omega⟩
  obtain ⟨b,hb,ob⟩ : ∃ b, a = 2*b ∧ Odd b := by
    obtain ⟨s,hs⟩ := ou
    obtain ⟨k,hk⟩ : ∃ k, q+1 = 4*k := ⟨(q+1)/4, by unfold Nat.ModEq at modq; omega⟩
    have big : a = 4*(k*L)-2*u := by simp only [a, hk, Nat.mul_assoc]
    have low : L ≤ k*L := Nat.le_mul_of_pos_left _ (by omega)
    have hL : L = u+v := rfl
    exact ⟨2*(k*L)-u, by omega, by rw [Nat.odd_iff]; omega⟩
  obtain ⟨A,B,hl⟩ := Quaternion.admissibleBlocks (w := m) (.inr ⟨om, hm ▸ pl⟩)
  obtain ⟨C,D,hr⟩ := Quaternion.admissibleBlocks (.inr ⟨ov,pv⟩)
  obtain ⟨E,F,hc⟩ := Quaternion.admissibleBlocks (.inr ⟨ou,pu⟩)
  obtain ⟨G,K,ha⟩ := Quaternion.admissibleBlocks (w := b) (.inr ⟨ob, hb ▸ pa⟩)
  let e : Fin L ≃ Fin 2 × Fin m := (finCongr hm).trans finProdFinEquiv.symm
  let f : Fin a ≃ Fin 2 × Fin b := (finCongr hb).trans finProdFinEquiv.symm
  refine ⟨fun i j => tensorBlocks e walsh (Quaternion.family true A B) i j * Quaternion.twist,
    Quaternion.family false C D, Quaternion.family true E F,
    tensorBlocks f walsh (Quaternion.family false G K),
    twisted ((family_block true om.pos hl).tensor e walsh_hadamard),
    family_block false ov.pos hr, family_block true ou.pos hc,
    (family_block false ob.pos ha).tensor f walsh_hadamard,
    BlocksCommute.tensor f walsh fun i j x y => (Quaternion.familyCommute E F G K x y i j).symm,
    fun i j => ?_, family_symm false hr, fun i j x y => ?_⟩
  · simp only [tensorBlocks, walsh_symm (e i).1, family_symm true hl (e i).2]
  · simp only [tensorBlocks, Matrix.smul_mul, transpose_smul]
    exact congrArg _ (Quaternion.twist_symmetric ..)

end Young
