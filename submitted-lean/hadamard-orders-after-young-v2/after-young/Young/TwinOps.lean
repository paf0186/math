import Young.Twin

open Matrix Finset
namespace Young

variable {I J L K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [DecidableEq L] [DecidableEq K] {w : ℕ} {f : I → L × F4 → Prop}

theorem Twin.reindex (h : Twin w f) (e : J ≃ I) {g : J → L × F4 → Prop}
    (eq : ∀ j l, f (e j) l ↔ g j l) : Twin w g := by
  classical
  obtain ⟨W,lab,flip,gram,sign,seen,inv,labs,sqs⟩ := h
  refine ⟨W.submatrix e e,lab ∘ e,fun j => e.symm (flip (e j)),?_,fun i j => sign _ _,?_,
    fun j => by simp [inv (e j)],fun j => by simp [labs],fun i j => by simp [sqs]⟩
  · ext i j
    simp only [Matrix.mul_apply, transpose_apply, submatrix_apply]
    rw [e.sum_comp (fun k => W (e i) k * W (e j) k)]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using
      congrArg (fun M : Matrix I I ℝ => M (e i) (e j)) gram
  · intro j l
    simp only [Function.comp_apply, submatrix_apply]
    rw [e.sum_comp (fun k => if lab k = l then W (e j) k ^ 2 else 0), seen, eq]

theorem Twin.embed (h : Twin w f) (e : L ↪ K) {g : I → K × F4 → Prop}
    (eq : ∀ i k, g i k ↔ ∃ l, (e.prodMap (Function.Embedding.refl F4)) l = k ∧ f i l) :
    Twin w g := by
  classical
  obtain ⟨W,lab,flip,gram,sign,seen,inv,labs,sqs⟩ := h
  refine ⟨W,e.prodMap (Function.Embedding.refl F4) ∘ lab,flip,gram,sign,?_,inv,
    fun j => by simp [labs],sqs⟩
  generalize e.prodMap (Function.Embedding.refl F4) = e at eq ⊢
  intro i k
  by_cases hr : ∃ l, e l = k
  · obtain ⟨l,rfl⟩ := hr
    simpa [eq, e.injective.eq_iff] using seen i l
  · push Not at hr
    have no : ¬g i k := fun hk => by obtain ⟨l,hl,_⟩ := (eq i k).mp hk; exact hr l hl
    simp [hr,no]

theorem Twin.directSum (h : Twin w f) {g : J → L × F4 → Prop} (k : Twin w g) :
    Twin w (Sum.elim f g) := by
  obtain ⟨A,a,p,ga,sa,ha,ip,lp,qp⟩ := h
  obtain ⟨B,b,q,gb,sb,hb,iq,lq,qq⟩ := k
  refine ⟨Aux.direct A B,Sum.elim a b,Sum.map p q,Aux.directGram ga gb,?_,?_,?_,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [Aux.direct,sa,sb]
  · rintro (i|i) l
    · simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, sq, zero_mul, ite_self, sum_const_zero, add_zero]
      have ht := ha i l; simp only [sq] at ht; convert ht using 1 <;> rfl
    · simp only [Fintype.sum_sum_type, Aux.direct, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Sum.elim_inl, Sum.elim_inr, sq, zero_mul, ite_self, sum_const_zero, zero_add]
      have ht := hb i l; simp only [sq] at ht; convert ht using 1 <;> rfl
  · rintro (j|j)
    · simp [ip j]
    · simp [iq j]
  · rintro (j|j)
    · simp [lp]
    · simp [lq]
  · rintro (i|i) (j|j) <;> simp [Aux.direct,qp,qq]

end Young
