import Young.Widths

/-! Pairing columns with identical supports halves the number of classes and
doubles the number of positions, taking R(8n,2d) to R(4n,4d). -/
namespace Young

variable {t b : ℕ}

private theorem sign_cases {x : ℝ} (h : x ∈ unitary ℝ) : x = 1 ∨ x = -1 :=
  mul_self_eq_one_iff.mp (by simpa using h.1)

/-- The extra position bit records whether the two signs of a pair agree. -/
noncomputable def Rows.half {ι : Type} (A : Rows ι (2*t) b)
    (e : Fin (2*t) ≃ Fin t × Bool)
    (h : ∀ i k, A.pos i (e.symm (k,true)) = A.pos i (e.symm (k,false))) :
    Rows ι t (2*b) where
  pos i k := finProdFinEquiv
    (if A.sign i (e.symm (k,true)) = A.sign i (e.symm (k,false)) then 0 else 1,
      A.pos i (e.symm (k,true)))
  sign i k := A.sign i (e.symm (k,true))
  unit i k := A.unit i _
  orth i j hij := by
    have ho := A.orth i j hij
    rw [← Equiv.sum_comp e.symm] at ho
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ← h] at ho
    refine (mul_eq_zero.mp (Eq.trans ?_ ho)).resolve_left (two_ne_zero (α := ℝ))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hp : A.pos i (e.symm (k,true)) = A.pos j (e.symm (k,true))
    · simp only [hp, and_true, if_true]
      rcases sign_cases (A.unit i (e.symm (k,true))) with h1 | h1 <;>
      rcases sign_cases (A.unit i (e.symm (k,false))) with h2 | h2 <;>
      rcases sign_cases (A.unit j (e.symm (k,true))) with h3 | h3 <;>
      rcases sign_cases (A.unit j (e.symm (k,false))) with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> norm_num
    · simp [hp]

theorem R.half (A : Rows (Fin (2*t*b)) (2*t) b) (e : Fin (2*t) ≃ Fin t × Bool)
    (h : ∀ i k, A.pos i (e.symm (k,true)) = A.pos i (e.symm (k,false))) :
    R t (2*b) :=
  (A.half e h).toR (finCongr (by ring))

end Young
