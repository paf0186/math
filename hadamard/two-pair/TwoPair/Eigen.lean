module

public import TwoPair.Cosets
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Opposite sign eigenvectors over a quadratic extension

A choice of signs on the parallel lines of one subfield direction gives
one eigenvector. Interchanging a square and a nonsquare direction reverses
the eigenvalue. Compare the subfield construction of Chen reviewed in
Momihara and Xiang, §2 and Theorem 2.7, https://arxiv.org/abs/1905.08470.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {K F : Type} [Field K] [Fintype K] [Field F] [Fintype F] [DecidableEq F]
  {e : K →+* F} {c d : F}

theorem Quadratic.eigen (h : Quadratic e) (hc : IsSign (quadraticChar F c))
    (hd : quadraticChar F d = -quadraticChar F c) :
    ∃ a : Line F → ℤ, (∀ i, IsSign (a i)) ∧
      ∀ i, mix a i = quadraticChar F c * Fintype.card K * a i := by
  classical
  obtain ⟨s,hs,hs'⟩ := sign_sum_one h.odd
  let E := Equiv.ofBijective (coords e c d) (h.axes hc hd)
  let a : Line F → ℤ
    | none => quadraticChar F c
    | some x => s (E.symm x).2
  have inf : a none = quadraticChar F c := rfl
  have atXY (x y) : a (some (coords e c d (x,y))) = s y := by
    change s (E.symm (E (x,y))).2 = s y
    rw [E.symm_apply_apply]
  have byRows (f : F → ℤ) : ∑ x, f x = ∑ y : K, ∑ x : K, f (coords e c d (x,y)) := by
    rw [← E.sum_comp f,Fintype.sum_prod_type,sum_comm]
    rfl
  refine ⟨a,?_,?_⟩
  · rintro (_|x)
    · exact hc
    · exact hs' _
  rintro (_|z)
  · rw [mix,Fintype.sum_option,inf, (coeff_zero (F:=F) none none).mpr rfl,
      quadraticChar_zero,zero_mul,zero_add,byRows]
    simp only [(coeff_none _).1,map_one,one_mul,atXY,sum_const,card_univ,
      nsmul_eq_mul,← mul_sum,hs,mul_one]
    rw [mul_right_comm,hc.sq,one_mul]
  obtain ⟨⟨x,t⟩,rfl⟩ := (h.axes hc hd).surjective z
  rw [mix,Fintype.sum_option,inf,(coeff_none _).2,map_one,one_mul,byRows,atXY]
  simp only [coeff_some,atXY,← sum_mul,h.row hc hd,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum,hs]
  ring

theorem Quadratic.flat (h : Quadratic e) :
    ∃ f : Fin 4 → F × F → ℤ, Sparse.Flat f := by
  obtain ⟨d,hd⟩ := quadraticChar_exists_neg_one h.char
  obtain ⟨a,ha,ea⟩ := h.eigen (c:=1) (d:=d) (.inl (map_one _)) (by rw [map_one,hd])
  obtain ⟨b,hb,eb⟩ := h.eigen (c:=d) (d:=1) (.inr hd) (by rw [map_one,hd,neg_neg])
  apply flat_of_eigen h.odd h.char h.size h.neg_one ha hb
  · simpa only [map_one,one_mul] using ea
  · simpa only [hd,neg_one_mul] using eb

/-- A flat, hence reusable, multiplier at every odd prime fourth power. -/
theorem flat_prime {p : ℕ} (hp : Nat.Prime p) (ho : Odd p) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (f : Fin 4 → G → ℤ), Sparse.Flat f ∧ Fintype.card G = p^4 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p 2
  let : Fintype F := Fintype.ofFinite F
  have he : Fintype.card F = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have h : Quadratic (algebraMap (ZMod p) F) := by
    refine ⟨by rw [ZMod.card,he],by rwa [ZMod.card],?_⟩
    rw [ringChar.eq F p]
    exact fun e => (by rw [e] at ho; exact (by decide : ¬ Odd 2) ho)
  obtain ⟨f,hf⟩ := h.flat
  exact ⟨F × F,inferInstance,inferInstance,inferInstance,f,hf,
    by rw [Fintype.card_prod,he]; ring⟩

end TwoPair.Directions
