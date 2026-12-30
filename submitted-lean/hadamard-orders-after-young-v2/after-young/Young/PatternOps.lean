import Young.Pattern
import Young.Auxiliary

open Matrix Finset
namespace Young.Pattern

variable {I J L K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq L] [DecidableEq K] {w : ℕ} {f : I → L → Prop}

theorem reindex (h : Pattern w f) (e : J ≃ I) {g : J → L → Prop}
    (eq : ∀ j l, f (e j) l ↔ g j l) : Pattern w g := by
  classical
  obtain ⟨W,lab,gram,sign,seen⟩ := h
  refine ⟨W.submatrix e e,lab ∘ e,?_,fun i j => sign _ _,?_⟩
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply]
    rw [e.sum_comp (fun k => W (e i) k * W (e j) k)]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrArg (fun M : Matrix I I ℝ => M (e i) (e j)) gram
  · intro j l
    simp only [Function.comp_apply, submatrix_apply]
    rw [e.sum_comp (fun k => if lab k = l then W (e j) k ^ 2 else 0), seen, eq]

theorem embed (h : Pattern w f) (e : L ↪ K) {g : I → K → Prop}
    (eq : ∀ i k, g i k ↔ ∃ l, e l = k ∧ f i l) : Pattern w g := by
  classical
  obtain ⟨W,lab,gram,sign,seen⟩ := h
  refine ⟨W,e ∘ lab,gram,sign,?_⟩
  intro i k
  by_cases hr : ∃ l, e l = k
  · obtain ⟨l,rfl⟩ := hr
    simpa [eq, e.injective.eq_iff] using seen i l
  · push Not at hr
    have no : ¬g i k := fun hk => by obtain ⟨l,hl,_⟩ := (eq i k).mp hk; exact hr l hl
    simp [hr,no]

theorem directSum (h : Pattern w f) {g : J → L → Prop} (k : Pattern w g) :
    Pattern w (Sum.elim f g) := by
  obtain ⟨A,a,ga,sa,ha⟩ := h
  obtain ⟨B,b,gb,sb,hb⟩ := k
  refine ⟨Aux.direct A B,Sum.elim a b,Aux.directGram ga gb,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [Aux.direct,sa,sb]
  · rintro (i|i) l
    · simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, sq, zero_mul, ite_self, sum_const_zero, add_zero]
      have ht := ha i l; simp only [sq] at ht; convert ht using 1 <;> rfl
    · simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, sq, zero_mul, ite_self, sum_const_zero, zero_add]
      have ht := hb i l; simp only [sq] at ht; convert ht using 1 <;> rfl
end Young.Pattern
