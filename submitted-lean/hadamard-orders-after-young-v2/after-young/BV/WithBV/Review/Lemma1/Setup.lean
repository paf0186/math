/- Source: claude-young-review, Review/Lemma1/Setup.lean. -/
import WithBV.Review.Lemma1.Tera2
import WithBV.Review.Almost.Forms18Of

/-!
# The 18-form sums as sums over a box in `Z^7`

Coordinates `x = (L, L', h, v_1, ..., v_4)` (indices `0, 1, 2, 3..6`). The
forms are `psiZ Mf x j = sum_l Mf_jl x_l - 1` with `Mf` from FormsMat:
`2L-1, 2L'-1` and, for each `i`, `2v_i-1, 2L-4v_i-1, 2(v_i+h)-1,
2L'-4(v_i+h)-1`. `Rm` recovers `2x` from the linear parts.

`box_split` writes a box sum of `A(L,L',h) prod_i B_i(L,L',h,v_i)` as nested
sums; `prod18` groups a product over the 18 forms by slot.
-/

open Finset

namespace Review.Lemma1

open Review.Almost

/-- Recovery matrix: `sum_j Rm_kj Mf_jl = 2 delta_kl`. -/
def Rm (k : Fin 7) (j : Fin 18) : ℤ :=
  if k.val = 0 then (if j.val = 0 then 1 else 0)
  else if k.val = 1 then (if j.val = 1 then 1 else 0)
  else if k.val = 2 then (if j.val = 4 then 1 else if j.val = 2 then -1 else 0)
  else (if j.val = 2 + 4 * (k.val - 3) then 1 else 0)

theorem Rm_Mf : ∀ k l : Fin 7, ∑ j, Rm k j * Mf j l = if k = l then 2 else 0 := by decide

theorem Rm_abs : ∀ k : Fin 7, ∑ j, |Rm k j| ≤ 2 := by decide

theorem Mf_abs : ∀ j : Fin 18, ∑ l, |Mf j l| ≤ 10 := by decide

theorem Mf_minor_cast {P : ℕ} [Fact P.Prime] (hP2 : P ≠ 2) (i j : Fin 18) (hij : i ≠ j) :
    ∃ a b, ((Mf i a : ZMod P) * Mf j b - Mf i b * Mf j a) ≠ 0 := by
  obtain ⟨a, b, h⟩ := Mf_minor i j hij
  refine ⟨a, b, ?_⟩
  have := cast_pow2_ne (p := P) hP2 h
  push_cast at this
  exact this

/-- The coordinate of `v_i`. -/
def vi (i : Fin 4) : Fin 7 := ⟨3 + i.val, by omega⟩

/-- The matrix `Mf` written out. -/
def MfT : Fin 18 → Fin 7 → ℤ :=
  ![![2, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0],
    ![0, 0, 0, 2, 0, 0, 0], ![2, 0, 0, -4, 0, 0, 0], ![0, 0, 2, 2, 0, 0, 0], ![0, 2, -4, -4, 0, 0, 0],
    ![0, 0, 0, 0, 2, 0, 0], ![2, 0, 0, 0, -4, 0, 0], ![0, 0, 2, 0, 2, 0, 0], ![0, 2, -4, 0, -4, 0, 0],
    ![0, 0, 0, 0, 0, 2, 0], ![2, 0, 0, 0, 0, -4, 0], ![0, 0, 2, 0, 0, 2, 0], ![0, 2, -4, 0, 0, -4, 0],
    ![0, 0, 0, 0, 0, 0, 2], ![2, 0, 0, 0, 0, 0, -4], ![0, 0, 2, 0, 0, 0, 2], ![0, 2, -4, 0, 0, 0, -4]]

theorem Mf_eq_T : ∀ j k, Mf j k = MfT j k := by decide

/-- `x = (L, L', h, v)` from its parts. -/
def mk7 (L L' h : ℤ) (v : Fin 4 → ℤ) : Fin 7 → ℤ := ![L, L', h, v 0, v 1, v 2, v 3]

theorem psiZ_slot (L L' h : ℤ) (v : Fin 4 → ℤ) (i : Fin 4) :
    psiZ Mf (mk7 L L' h v) ⟨2 + 4 * i.val, by omega⟩ = 2 * v i - 1 ∧
    psiZ Mf (mk7 L L' h v) ⟨3 + 4 * i.val, by omega⟩ = 2 * L - 4 * v i - 1 ∧
    psiZ Mf (mk7 L L' h v) ⟨4 + 4 * i.val, by omega⟩ = 2 * (v i + h) - 1 ∧
    psiZ Mf (mk7 L L' h v) ⟨5 + 4 * i.val, by omega⟩ = 2 * L' - 4 * (v i + h) - 1 := by
  simp only [psiZ, Mf_eq_T, Fin.sum_univ_seven]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> simp [MfT, mk7] <;> ring

theorem psiZ_01 (L L' h : ℤ) (v : Fin 4 → ℤ) :
    psiZ Mf (mk7 L L' h v) 0 = 2 * L - 1 ∧ psiZ Mf (mk7 L L' h v) 1 = 2 * L' - 1 := by
  simp only [psiZ, Mf_eq_T, Fin.sum_univ_seven]
  simp [MfT, mk7]

/-- A product over the 18 forms, grouped as `f 0 * f 1 * prod_i (four forms of slot i)`. -/
theorem prod18 {M : Type*} [CommMonoid M] (f : Fin 18 → M) :
    ∏ j, f j = f 0 * f 1 * ∏ i : Fin 4,
      (f ⟨2 + 4 * i.val, by omega⟩ * f ⟨3 + 4 * i.val, by omega⟩ *
        f ⟨4 + 4 * i.val, by omega⟩ * f ⟨5 + 4 * i.val, by omega⟩) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.prod_univ_four, mul_one]
  simp only [mul_assoc]
  rfl

/-- Summing over `Fin (n+1) -> Z` in a product box splits off the first coordinate. -/
theorem sum_box_cons {β : Type*} [AddCommMonoid β] {n : ℕ} (S : Finset ℤ)
    (g : (Fin (n + 1) → ℤ) → β) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), g x =
      ∑ a ∈ S, ∑ t ∈ Fintype.piFinset (fun _ : Fin n => S), g (Fin.cons a t) := by
  rw [← sum_product']
  refine sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    simp [mem_product, Fintype.mem_piFinset, hx, Fin.tail]
  · intro p hp
    simp only [mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro x _; simp
  · intro p _; simp
  · intro x _; simp

/-- The box `[-N1, N1]^7` sum of `A(L,L',h) prod_i B_i(L,L',h,v_i)`. -/
theorem box_split {β : Type*} [CommRing β] (N1 : ℕ) (A : ℤ → ℤ → ℤ → β)
    (B : Fin 4 → ℤ → ℤ → ℤ → ℤ → β) :
    ∑ x ∈ boxZ 7 N1, A (x 0) (x 1) (x 2) * ∏ i : Fin 4, B i (x 0) (x 1) (x 2) (x (vi i)) =
      ∑ L ∈ Icc (-(N1 : ℤ)) N1, ∑ L' ∈ Icc (-(N1 : ℤ)) N1, ∑ h ∈ Icc (-(N1 : ℤ)) N1,
        A L L' h * ∏ i : Fin 4, ∑ v ∈ Icc (-(N1 : ℤ)) N1, B i L L' h v := by
  unfold boxZ
  rw [sum_box_cons]; refine sum_congr rfl fun L _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun L' _ => ?_
  rw [sum_box_cons]; refine sum_congr rfl fun h _ => ?_
  rw [prod_univ_sum, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rfl

/-- The box sum in terms of `mk7`. -/
theorem box_mk7 {β : Type*} [AddCommMonoid β] (N1 : ℕ) (g : (Fin 7 → ℤ) → β) :
    ∑ x ∈ boxZ 7 N1, g x = ∑ x ∈ boxZ 7 N1, g (mk7 (x 0) (x 1) (x 2) (fun i => x (vi i))) := by
  exact sum_congr rfl fun x _ => congrArg g (funext fun k => by fin_cases k <;> rfl)

end Review.Lemma1
