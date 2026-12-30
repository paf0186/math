import Young.CompressedSigns
import Young.Lines
import Mathlib.FieldTheory.Finite.GaloisField

/-! The signed permutation lemma: a conference factor for every odd prime power. -/

open Matrix

namespace Young

/-- A conference matrix with a transpose sign, an involution of its index set and
matching row signs give a conference factor. -/
theorem ConferenceFactor.of_involution {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ}
    (hc : Fintype.card ι = q + 1) (C : Conference ι q) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (symm : ∀ i j, C.mat j i = ε * C.mat i j) (π : ι → ι) (inv : Function.Involutive π)
    (s : ι → ℝ) (unit : ∀ i, s i * s i = 1) (turn : ∀ i, s i * s (π i) = -ε)
    (anti : ∀ i j, s i * s j * C.mat (π i) (π j) = -C.mat i j) : ConferenceFactor q := by
  let R : Matrix ι ι ℝ := Matrix.of fun i j => if j = π i then s i else 0
  have left (M : Matrix ι ι ℝ) (i j : ι) : (R * M) i j = s i * M (π i) j := by
    simp [R, Matrix.mul_apply]
  have right (M : Matrix ι ι ℝ) (i j : ι) : (M * R) i j = M i (π j) * s (π j) := by
    have h (k : ι) : j = π k ↔ k = π j :=
      ⟨fun h => by rw [h, inv], fun h => by rw [h, inv]⟩
    simp [R, Matrix.mul_apply, h]
  refine .of_card (D := C.mat) (R := R) (ε := ε) hc ⟨hε, ?_, ?_, ?_, ?_, ?_⟩
    ⟨C.diag, C.sign⟩ ⟨inv.toPerm, s, fun i => ?_, fun i j => rfl⟩
  · ext i j
    simp [Matrix.mul_apply, C.gram, Matrix.one_apply]
  · ext i j
    simp [symm i j]
  · ext i j
    rw [Matrix.neg_apply, left, right]
    have h := anti i (π j)
    rw [inv] at h
    linear_combination s (π j) * h - s i * C.mat (π i) j * unit (π j)
  · ext i j
    rw [left]
    by_cases h : j = i
    · subst h
      simp [R, inv j, turn]
    · simp [R, inv i, h, Ne.symm h]
  · ext i j
    rw [left]
    by_cases h : i = j
    · subst h
      simp [R, unit]
    · simp [R, h, inv.injective.eq_iff]
  · constructor <;> simp [unit]

section Field
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private theorem char_sq {a : F} (ha : a ≠ 0) :
    (quadraticChar F a : ℝ) * quadraticChar F a = 1 := by
  rw [← pow_two]
  exact_mod_cast quadraticChar_sq_one ha

omit [Fintype F] in
private theorem scale_tau {d : F} (i : Option F) :
    Lines.scale d i * Lines.scale d (Lines.tau d i) = d := by
  cases i with
  | none => simp [Lines.scale, Lines.tau]
  | some x =>
    by_cases hx : x = 0
    · simp [hx, Lines.scale, Lines.tau]
    by_cases hd : d = 0
    · simp [hx, hd, Lines.scale, Lines.tau]
    simp [hx, hd, Lines.scale, Lines.tau, mul_div_cancel₀ _ hx]

private theorem factor_symm (h : ringChar F ≠ 2) (hm : quadraticChar F (-1) = 1) :
    ConferenceFactor (Fintype.card F) := by
  obtain ⟨d, hd⟩ := quadraticChar_exists_neg_one h
  have d0 : d ≠ 0 := by
    rintro rfl
    simp at hd
  refine .of_involution (by simp) (paley h) (ε := 1) (.inl rfl) (fun i j => ?_)
    (Lines.tau d) (Lines.tau_inv d0) (fun i => quadraticChar F (Lines.scale d i))
    (fun i => char_sq (Lines.turn_rep d0 i).1) (fun i => ?_) (fun i j => ?_)
  · rw [one_mul, ← Lines.char_rep h hm, ← Lines.char_rep h hm, Lines.char_symm hm]
  · rw [← Int.cast_mul, ← map_mul, scale_tau, hd]
    simp
  · rw [← Lines.char_rep h hm, ← Lines.char_rep h hm, ← Lines.char_scale,
      ← (Lines.turn_rep d0 i).2, ← (Lines.turn_rep d0 j).2, Lines.char_turn hm hd]

/-- The Paley matrix with its infinity row negated. -/
private noncomputable def skewPaley (h : ringChar F ≠ 2) :
    Conference (Option F) (Fintype.card F) where
  mat := Matrix.of fun i j => (if i = none then -1 else 1) * (paley h).mat i j
  diag i := by simp [(paley h).diag]
  sign i j ne := mul_mem (show (if i = none then (-1 : ℝ) else 1) ∈ unitary ℝ by
    split_ifs <;> constructor <;> simp) ((paley h).sign i j ne)
  gram i j := by
    have e (k : Option F) : (if i = none then (-1 : ℝ) else 1) * (paley h).mat i k *
        ((if j = none then -1 else 1) * (paley h).mat j k) =
        (if i = none then -1 else 1) * (if j = none then -1 else 1) *
          ((paley h).mat i k * (paley h).mat j k) := by ring
    simp only [of_apply, e]
    rw [← Finset.mul_sum, (paley h).gram]
    by_cases ij : i = j
    · subst ij
      split_ifs <;> simp
    · simp [ij]

private theorem factor_skew (h : ringChar F ≠ 2) (hm : quadraticChar F (-1) = -1) :
    ConferenceFactor (Fintype.card F) := by
  have neg (a b : F) : (quadraticChar F (b - a) : ℝ) = -quadraticChar F (a - b) := by
    rw [show b - a = -1 * (a - b) by ring, map_mul, hm]
    simp
  refine .of_involution (by simp) (skewPaley h) (ε := -1) (.inr rfl) (fun i j => ?_)
    (Option.map Neg.neg) (fun i => by cases i <;> simp)
    (fun i => if i = none then -1 else 1) (fun i => by split_ifs <;> norm_num)
    (fun i => by cases i <;> simp) (fun i j => ?_)
  · cases i <;> cases j <;> simp [skewPaley, paley, -quadraticChar_apply]
    exact neg _ _
  · cases i <;> cases j <;> simp [skewPaley, paley, -quadraticChar_apply]
    rw [← neg]
    congr 2
    ring

/-- The signed permutation lemma over a finite field of odd characteristic. -/
theorem ConferenceFactor.of_field (h : ringChar F ≠ 2) :
    ConferenceFactor (Fintype.card F) := by
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := F))) with hm | hm
  · exact factor_symm h hm
  · exact factor_skew h hm

end Field

/-- The signed permutation lemma for every odd prime power. -/
theorem ConferenceFactor.of_isPrimePow {q : ℕ} (hq : IsPrimePow q) (ho : Odd q) :
    ConferenceFactor q := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']
  rw [← hc]
  refine ConferenceFactor.of_field ?_
  rw [ringChar.eq (GaloisField p n) p]
  rintro rfl
  exact Nat.not_even_iff_odd.mpr ho (even_two.pow_of_ne_zero hn.ne')

end Young
