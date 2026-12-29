module

public import TwoPair.LineSum
import Mathlib.Tactic.Linarith

/-!
# A pair of opposite sign eigenvectors supplies a flat factor

Take the half-sum and half-difference. The resulting vectors have disjoint
supports and the conference matrix interchanges them up to a scalar. The
signs of the constant terms on either support are free subject to sum one.
-/

@[expose] public section

namespace TwoPair.Directions

open Finset

variable {I : Type} [Fintype I]

/-- Choose signs summing to one on any odd set. -/
theorem assign (S : Finset I) (h : Odd S.card) :
    ∃ d : I → ℤ, (∑ i, d i) = 1 ∧ (∀ i ∈ S, IsSign (d i)) ∧ ∀ i ∉ S, d i = 0 := by
  classical
  obtain ⟨k,hk⟩ := h
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  refine ⟨fun i => (if i ∈ S then 1 else 0) - 2*(if i ∈ T then 1 else 0),?_,?_,?_⟩
  · rw [sum_sub_distrib,← mul_sum]
    have e (A : Finset I) : (univ.filter fun i => i ∈ A) = A := by ext i; simp
    simp only [← sum_filter,e,sum_const,nsmul_eq_mul,mul_one]
    omega
  · intro i hi
    dsimp only
    rw [ite_eq_left hi]
    split <;> unfold IsSign <;> decide
  · intro i hi
    dsimp only
    rw [ite_eq_right hi,ite_eq_right (mt (@ht i) hi)]
    decide

theorem sign_sum_one (ho : Odd (Fintype.card I)) :
    ∃ d : I → ℤ, (∑ i, d i) = 1 ∧ ∀ i, IsSign (d i) := by
  obtain ⟨d,e,h,_⟩ := assign (univ : Finset I) (by rwa [card_univ])
  exact ⟨d,e,fun i => h i (mem_univ _)⟩

def Apart (u v : I → ℤ) :=
  ∀ i, (IsSign (u i) ∧ v i = 0) ∨ (u i = 0 ∧ IsSign (v i))

omit [Fintype I] in
theorem Apart.swap {u v : I → ℤ} (h : Apart u v) : Apart v u := by
  intro i
  rcases h i with ⟨a,b⟩|⟨a,b⟩
  · exact .inr ⟨b,a⟩
  · exact .inl ⟨b,a⟩

def constantOn (u d : I → ℤ) := ∀ i, (u i = 0 → d i = 0) ∧ (IsSign (u i) → IsSign (d i))

theorem constants {u v : I → ℤ} (h : Apart u v) (he : ∑ i, u i ^ 2 = ∑ i, v i ^ 2)
    (hn : ∃ k, Fintype.card I = 4*k+2) :
    ∃ d : I → ℤ, (∑ i, d i) = 1 ∧ constantOn u d := by
  let S := univ.filter (fun i => u i ≠ 0)
  have hs : ∑ i, u i ^ 2 = (S.card : ℤ) := by
    have e (i) : u i ^ 2 = if u i ≠ 0 then 1 else (0:ℤ) := by
      rcases h i with ⟨a,_⟩ | ⟨a,_⟩
      · rw [ite_eq_left a.ne,pow_two,a.sq]
      · simp [a]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,S]
  have ht : (∑ i, u i^2) + (∑ i, v i^2) = (Fintype.card I : ℤ) := by
    rw [← sum_add_distrib]
    have e (i) : u i^2 + v i^2 = 1 := by
      rcases h i with ⟨a,b⟩ | ⟨a,b⟩
      · simp [b,pow_two,a.sq]
      · simp [a,pow_two,b.sq]
    simp [e]
  obtain ⟨k,hk⟩ := hn
  rw [← he,hs] at ht
  obtain ⟨d,e,a,b⟩ := assign S (show Odd S.card from ⟨k,by omega⟩)
  refine ⟨d,e,fun i => ⟨fun hz => b i ?_,fun hu => a i ?_⟩⟩
  · simp [S,hz]
  · simp [S,hu.ne]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem mix_neg (w : Line F → ℤ) (i : Line F) : mix (-w) i = -mix w i := by
  simp only [mix,Pi.neg_apply,mul_neg,sum_neg_distrib]

theorem mix_add (a b : Line F → ℤ) (i : Line F) : mix (a+b) i = mix a i + mix b i := by
  simp only [mix,Pi.add_apply,mul_add,sum_add_distrib]

theorem mix_symm (h : quadraticChar F (-1) = 1) (u v : Line F → ℤ) :
    ∑ i, u i * mix v i = ∑ i, v i * mix u i := by
  simp only [mix,mul_sum]
  rw [sum_comm]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  have e : quadraticChar F (coeff j i) = quadraticChar F (coeff i j) := by
    cases i <;> cases j
    · rfl
    · rw [(coeff_none _).1,(coeff_none _).2]
    · rw [(coeff_none _).1,(coeff_none _).2]
    · rw [coeff_some,coeff_some,← neg_sub,← neg_one_mul,map_mul,h,one_mul]
  rw [e]
  ring

structure Exchange (p : ℕ) (u v : Line F → ℤ) : Prop where
  apart : Apart u v
  first (i) : mix u i = (p:ℤ)*v i
  second (i) : mix v i = (p:ℤ)*u i

theorem Exchange.equal {p : ℕ} {u v : Line F → ℤ} (h : Exchange p u v)
    (hp : 0 < p) (hs : quadraticChar F (-1) = 1) :
    ∑ i, u i^2 = ∑ i, v i^2 := by
  have e := mix_symm hs u v
  have k (x : ℤ) : x * ((p : ℤ) * x) = (p:ℤ) * (x*x) := by ring
  simp only [h.first,h.second,k,← mul_sum] at e
  simp only [pow_two]
  exact mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0) e

theorem exchange_of_eigen {p : ℕ} {a b : Line F → ℤ} (ha : ∀ i, IsSign (a i))
    (hb : ∀ i, IsSign (b i)) (ea : ∀ i, mix a i = (p:ℤ)*a i)
    (eb : ∀ i, mix b i = -(p:ℤ)*b i) : ∃ u v : Line F → ℤ, Exchange p u v := by
  let u i := if a i = b i then a i else 0
  let v i := if a i = b i then 0 else a i
  have he : a = u+v := by funext i; simp [u,v]; split <;> simp
  have hk : b = u + -v := by
    funext i
    simp only [u,v,Pi.add_apply,Pi.neg_apply]
    rcases ha i with x|x <;> rcases hb i with y|y <;> rw [x,y] <;> decide
  have e (i) : mix u i = (p:ℤ)*v i ∧ mix v i = (p:ℤ)*u i := by
    have e₀ := ea i
    have e₁ := eb i
    rw [he,mix_add,Pi.add_apply,mul_add] at e₀
    rw [hk,mix_add,mix_neg,Pi.add_apply,Pi.neg_apply,mul_add,neg_mul,neg_mul_neg] at e₁
    omega
  refine ⟨u,v,fun i => ?_,fun i => (e i).1,fun i => (e i).2⟩
  by_cases h : a i = b i
  · exact Or.inl ⟨by simpa [u,h] using hb i, by simp [v,h]⟩
  · exact Or.inr ⟨by simp [u,h], by simpa [v,h] using ha i⟩

end TwoPair.Directions
