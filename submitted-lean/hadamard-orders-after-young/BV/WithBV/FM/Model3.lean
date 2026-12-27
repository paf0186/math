/- Source: claude-review-base, Young/FM/Model3.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import WithBV.FM.Model2
import WithBV.FM.Main

/-! The model sum `Pw C_R` is a constant times the number of points of the
region whose eighteen form values avoid the primes below the cutoffs: every
odd prime `p ≤ z` for all forms, and `z < p ≤ R` for the forms carrying `C_R`.
Modulo `p` this is the condition that the residues of `(L, L', h, v)` avoid
the zero sets of the forms, which is what the local factors count. -/

open Finset

namespace Young.FM
open Young.Review Count1

/-- The value of the `i`-th form at the original coordinates. -/
def formVal (i : Fin 18) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : ℤ :=
  ∑ j, coef i j * orig y j + const i

lemma formVal_cast {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 18)
    (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    ((formVal i y : ℤ) : ZMod p) = dot ((forms18 hp2).A i) (red p y) + (forms18 hp2).B i := by
  simp [formVal, dot, red, forms18]

def fa (k : Fin 4 × Bool) : Fin 18 :=
  ⟨2 + 4 * k.1.val + (if k.2 then 2 else 0), by have := k.1.isLt; split_ifs <;> omega⟩
def fb (k : Fin 4 × Bool) : Fin 18 :=
  ⟨3 + 4 * k.1.val + (if k.2 then 2 else 0), by have := k.1.isLt; split_ifs <;> omega⟩

lemma prod18 (f : Fin 18 → ℝ) : ∏ i, f i = f 0 * f 1 * ∏ k : Fin 4 × Bool, (f (fa k) * f (fb k)) := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fintype.prod_prod_type, Fin.prod_univ_four,
    Fintype.prod_bool, fa, fb, Fin.isValue]
  simp
  ring

lemma cover (i : Fin 18) : i = 0 ∨ i = 1 ∨ ∃ k, i = fa k ∨ i = fb k := by
  revert i; decide

lemma fv0 (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : formVal 0 y = 8 * y.1.1 + 1 := by
  simp [formVal, coef, orig, Fin.sum_univ_succ, const]; ring

lemma fv1 (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : formVal 1 y = 8 * y.1.2 + 1 := by
  simp [formVal, coef, orig, Fin.sum_univ_succ, const]; ring

lemma fva (k : Fin 4 × Bool) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    formVal (fa k) y = 8 * (y.2.2 k.1 + (if k.2 then y.2.1 else 0)) + 1 := by
  rcases k with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [formVal, coef, orig, Fin.sum_univ_succ, const, fa] <;> ring

lemma fvb (k : Fin 4 × Bool) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    formVal (fb k) y = 16 * (if k.2 then y.1.2 else y.1.1) -
      8 * (y.2.2 k.1 + (if k.2 then y.2.1 else 0)) + 1 := by
  rcases k with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [formVal, coef, orig, Fin.sum_univ_succ, const, fb] <;> ring

lemma Bx_mem {Y : ℝ} (hY : 0 ≤ Y) {y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)} (hy : y ∈ Bx Y) :
    y.1.1 ∈ Il Y ∧ y.1.2 ∈ Il Y ∧ ∀ i, y.2.2 i ∈ Iv Y ∧ y.2.2 i + y.2.1 ∈ Iv Y := by
  simp only [Bx, mem_filter, mem_product, Fintype.mem_piFinset] at hy
  exact ⟨hy.1.1.1, hy.1.1.2, fun i => ⟨hy.1.2.2 i, hy.2 i⟩⟩

/-- On the region every form is positive and odd. -/
lemma formVal_pos {Y : ℝ} (hY : 1 ≤ Y) {y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)} (hy : y ∈ Bx Y)
    (i : Fin 18) : 0 < formVal i y ∧ formVal i y % 2 = 1 := by
  obtain ⟨h1, h2, h3⟩ := Bx_mem (by linarith) hy
  rw [mem_Il (by linarith)] at h1 h2
  have hv : ∀ j (b : Bool), 5 * Y ≤ ((4 * (y.2.2 j + (if b then y.2.1 else 0)) + 1 : ℤ) : ℝ) ∧
      ((4 * (y.2.2 j + (if b then y.2.1 else 0)) + 1 : ℤ) : ℝ) ≤ 5.2 * Y := by
    intro j b
    cases b
    · simpa using (mem_Iv (by linarith) _).mp (h3 j).1
    · simpa using (mem_Iv (by linarith) _).mp (h3 j).2
  rcases cover i with rfl | rfl | ⟨k, rfl | rfl⟩
  · rw [fv0]
    have : (0:ℝ) < ((8 * y.1.1 + 1 : ℤ) : ℝ) := by push_cast at h1 ⊢; linarith [h1.1]
    constructor
    · exact_mod_cast this
    · omega
  · rw [fv1]
    have : (0:ℝ) < ((8 * y.1.2 + 1 : ℤ) : ℝ) := by push_cast at h2 ⊢; linarith [h2.1]
    constructor
    · exact_mod_cast this
    · omega
  · rw [fva]
    have a := hv k.1 k.2
    have : (0:ℝ) < ((8 * (y.2.2 k.1 + (if k.2 then y.2.1 else 0)) + 1 : ℤ) : ℝ) := by
      push_cast at a ⊢; linarith [a.1]
    constructor
    · exact_mod_cast this
    · omega
  · rw [fvb]
    have a := hv k.1 k.2
    have hl : 7 * Y ≤ ((8 * (if k.2 then y.1.2 else y.1.1) + 2 : ℤ) : ℝ) := by
      split_ifs
      exacts [h2.1, h1.1]
    have : (0:ℝ) < ((16 * (if k.2 then y.1.2 else y.1.1) -
        8 * (y.2.2 k.1 + (if k.2 then y.2.1 else 0)) + 1 : ℤ) : ℝ) := by
      push_cast at a hl ⊢; linarith [a.2]
    constructor
    · exact_mod_cast this
    · omega

/-- The value of the `i`-th form as a natural number. -/
def mval (i : Fin 18) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) : ℕ := (formVal i y).toNat

/-- The threshold of the `i`-th weight: `R` for `C_R`, `z` for `C_z`. -/
noncomputable def tS (R z : ℝ) (S : Finset (Fin 4 × Bool)) (i : Fin 18) : ℝ :=
  if i ∈ lamForms S then R else z

lemma formsOf_eq (k : Fin 4 × Bool) : formsOf k = {fa k, fb k} := rfl

lemma fa_lam (S : Finset (Fin 4 × Bool)) (k : Fin 4 × Bool) : fa k ∈ lamForms S ↔ k ∉ S := by
  have u : ∀ k k' : Fin 4 × Bool, fa k ∈ formsOf k' → k' = k := by decide
  have n : ∀ k : Fin 4 × Bool, fa k ≠ 0 ∧ fa k ≠ 1 := by decide
  simp only [lamForms, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ((h | h) | ⟨k', hk', h⟩)
    · exact absurd h (n k).1
    · exact absurd h (n k).2
    · rwa [← u k k' h]
  · intro h; exact Or.inr ⟨k, h, by simp [formsOf_eq]⟩

lemma fb_lam (S : Finset (Fin 4 × Bool)) (k : Fin 4 × Bool) : fb k ∈ lamForms S ↔ k ∉ S := by
  have u : ∀ k k' : Fin 4 × Bool, fb k ∈ formsOf k' → k' = k := by decide
  have n : ∀ k : Fin 4 × Bool, fb k ≠ 0 ∧ fb k ≠ 1 := by decide
  simp only [lamForms, mem_union, mem_insert, mem_singleton, mem_biUnion, mem_filter, mem_univ,
    true_and]
  constructor
  · rintro ((h | h) | ⟨k', hk', h⟩)
    · exact absurd h (n k).1
    · exact absurd h (n k).2
    · rwa [← u k k' h]
  · intro h; exact Or.inr ⟨k, h, by simp [formsOf_eq]⟩

lemma zero_lam (S : Finset (Fin 4 × Bool)) : (0 : Fin 18) ∈ lamForms S := by simp [lamForms]
lemma one_lam (S : Finset (Fin 4 × Bool)) : (1 : Fin 18) ∈ lamForms S := by simp [lamForms]

/-- The weights of the model pattern sum at a point of the region are the
eighteen weights `C_{t_i}` at the form values. -/
theorem weight_prod {Y : ℝ} (hY : 1 ≤ Y) (R z : ℝ) (S : Finset (Fin 4 × Bool))
    {y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)} (hy : y ∈ Bx Y) :
    Cz R (Lof y.1.1 - 1) * Cz R (Lof y.1.2 - 1) *
        ∏ k, selw (Cz R) z S (Lof y.1.1) (Lof y.1.2) (qof y) k =
      ∏ i, Cz (tS R z S i) (mval i y) := by
  have pos := fun i => (formVal_pos hY hy i).1
  rw [prod18]
  have e0 : Lof y.1.1 - 1 = mval 0 y := by
    have := pos 0; rw [fv0] at this; simp only [Lof, mval, fv0]; omega
  have e1 : Lof y.1.2 - 1 = mval 1 y := by
    have := pos 1; rw [fv1] at this; simp only [Lof, mval, fv1]; omega
  rw [e0, e1, tS, if_pos (zero_lam S), tS, if_pos (one_lam S)]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  obtain ⟨j, b⟩ := k
  have p0 := pos 0; rw [fv0] at p0
  have p1 := pos 1; rw [fv1] at p1
  have pa := pos (fa (j, b)); rw [fva] at pa
  have pb := pos (fb (j, b)); rw [fvb] at pb
  have va : 2 * (if b then (qof y j).2 else (qof y j).1) - 1 = mval (fa (j, b)) y := by
    simp only [mval, fva, qof, vof]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] at pa ⊢ <;> omega
  have vb : 2 * (if b then Lof y.1.2 else Lof y.1.1) -
      2 * (if b then (qof y j).2 else (qof y j).1) - 1 = mval (fb (j, b)) y := by
    simp only [mval, fvb, qof, vof, Lof]
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, add_zero] at pa pb ⊢ <;> omega
  unfold selw
  simp only
  by_cases hk : (j, b) ∈ S
  · rw [if_pos hk, Bw, va, vb, tS, tS, if_neg (by rw [fa_lam]; simpa),
      if_neg (by rw [fb_lam]; simpa)]
  · rw [if_neg hk, Aww, va, vb, tS, tS, if_pos (by rw [fa_lam]; exact hk),
      if_pos (by rw [fb_lam]; exact hk)]

/-- The primes of the weight `C_t`. -/
noncomputable def Pr (t : ℝ) : Finset ℕ := (range (⌊t⌋₊ + 1)).filter Nat.Prime

lemma Cz_ite (t : ℝ) (m : ℕ) :
    Cz t m = if ∀ l ∈ Pr t, ¬ l ∣ m then ∏ l ∈ Pr t, (1 - 1/(l:ℝ))⁻¹ else 0 := by
  unfold Cz
  rw [← prod_ite_zero]
  refine prod_congr rfl fun l _ => ?_
  split_ifs <;> simp_all

/-- The constant of the model pattern sum. -/
noncomputable def CS (R z : ℝ) (S : Finset (Fin 4 × Bool)) : ℝ :=
  ∏ i, ∏ l ∈ Pr (tS R z S i), (1 - 1/(l:ℝ))⁻¹

lemma prod_Cz (R z : ℝ) (S : Finset (Fin 4 × Bool)) (y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)) :
    ∏ i, Cz (tS R z S i) (mval i y) =
      if ∀ i, ∀ l ∈ Pr (tS R z S i), ¬ l ∣ mval i y then CS R z S else 0 := by
  simp only [Cz_ite]
  rw [prod_ite_zero]
  simp [CS]

/-- The odd primes up to `R`. -/
noncomputable def PR (R : ℝ) : Finset ℕ := (range (⌊R⌋₊ + 1)).filter fun p => p.Prime ∧ p ≠ 2

/-- The forms whose weight sees the prime `p`. -/
noncomputable def Tset (z : ℝ) (S : Finset (Fin 4 × Bool)) (p : ℕ) : Finset (Fin 18) :=
  if p ≤ ⌊z⌋₊ then univ else lamForms S

/-- The residues modulo `p` at which some form of `Tset` vanishes. -/
noncomputable def Bad (z : ℝ) (S : Finset (Fin 4 × Bool)) (p : ℕ) : Finset (Fin 7 → ZMod p) :=
  if h : p.Prime ∧ p ≠ 2 then
    haveI : Fact p.Prime := ⟨h.1⟩
    univ.filter fun x => ∃ i ∈ Tset z S p, (forms18 h.2).zero i x
  else ∅

lemma mem_Bad {z : ℝ} {S : Finset (Fin 4 × Bool)} {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (x : Fin 7 → ZMod p) : x ∈ Bad z S p ↔ ∃ i ∈ Tset z S p, (forms18 hp2).zero i x := by
  unfold Bad
  rw [dif_pos ⟨Fact.out, hp2⟩]
  simp

lemma dvd_iff_zero {Y : ℝ} (hY : 1 ≤ Y) {y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)} (hy : y ∈ Bx Y)
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i : Fin 18) :
    p ∣ mval i y ↔ (forms18 hp2).zero i (red p y) := by
  have pos := (formVal_pos hY hy i).1
  unfold Family.zero
  rw [← formVal_cast, ZMod.intCast_zmod_eq_zero_iff_dvd, mval]
  rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg pos.le]

theorem cond_iff {Y : ℝ} (hY : 1 ≤ Y) {R z : ℝ} (hzR : z ≤ R) (S : Finset (Fin 4 × Bool))
    {y : (ℤ × ℤ) × ℤ × (Fin 4 → ℤ)} (hy : y ∈ Bx Y) :
    (∀ i, ∀ l ∈ Pr (tS R z S i), ¬ l ∣ mval i y) ↔ ∀ p ∈ PR R, red p y ∉ Bad z S p := by
  have fz : ⌊z⌋₊ ≤ ⌊R⌋₊ := Nat.floor_le_floor hzR
  have ft : ∀ i, ⌊tS R z S i⌋₊ ≤ ⌊R⌋₊ := fun i => by unfold tS; split_ifs <;> simp [fz]
  have fz' : ∀ i, ⌊z⌋₊ ≤ ⌊tS R z S i⌋₊ := fun i => by unfold tS; split_ifs <;> simp [fz]
  constructor
  · intro h p hp hbad
    simp only [PR, mem_filter, mem_range] at hp
    haveI : Fact p.Prime := ⟨hp.2.1⟩
    obtain ⟨i, hi, hz⟩ := (mem_Bad hp.2.2 _).mp hbad
    apply h i p _ ((dvd_iff_zero hY hy hp.2.2 i).mpr hz)
    simp only [Pr, mem_filter, mem_range]
    refine ⟨?_, hp.2.1⟩
    unfold Tset at hi
    split_ifs at hi with hpz
    · have := fz' i; omega
    · unfold tS; rw [if_pos hi]; omega
  · intro h i l hl hdvd
    simp only [Pr, mem_filter, mem_range] at hl
    by_cases l2 : l = 2
    · subst l2
      have := (formVal_pos hY hy i)
      simp only [mval] at hdvd
      omega
    haveI : Fact l.Prime := ⟨hl.2⟩
    apply h l (by simp only [PR, mem_filter, mem_range]; exact ⟨by have := ft i; omega, hl.2, l2⟩)
    rw [mem_Bad l2]
    refine ⟨i, ?_, (dvd_iff_zero hY hy l2 i).mp hdvd⟩
    unfold Tset
    split_ifs with hlz
    · exact mem_univ _
    · unfold tS at hl
      split_ifs at hl with hi
      · exact hi
      · omega

/-- The model pattern sum is `CS` times the number of points avoiding the
forbidden residues. -/
theorem model_sum {Y : ℝ} (hY : 1 ≤ Y) {R z : ℝ} (hzR : z ≤ R) (S : Finset (Fin 4 × Bool)) :
    Pw (Cz R) z Y S = CS R z S *
      (((Bx Y).filter fun y => ∀ p ∈ PR R, red p y ∉ Bad z S p).card : ℝ) := by
  unfold Pw
  simp_rw [mul_sum]
  have := reindex (by linarith : (0:ℝ) ≤ Y) (fun L L' _ q =>
    Cz R (L - 1) * Cz R (L' - 1) * ∏ k, selw (Cz R) z S L L' q k)
  rw [show (∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
      ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
        Cz R (L - 1) * Cz R (L' - 1) * (ind h q * ∏ k, selw (Cz R) z S L L' q k)) =
      ∑ L ∈ Ls8 Y, ∑ L' ∈ Ls8 Y, ∑ h ∈ Hs Y,
      ∑ q ∈ Fintype.piFinset (fun _ : Fin 4 => Vs4 Y ×ˢ Vs4 Y),
        ind h q * (Cz R (L - 1) * Cz R (L' - 1) * ∏ k, selw (Cz R) z S L L' q k) by
    simp only [mul_left_comm]]
  rw [this, card_filter]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [weight_prod hY R z S hy, prod_Cz]
  by_cases hA : ∀ i, ∀ l ∈ Pr (tS R z S i), ¬ l ∣ mval i y
  · rw [if_pos hA, if_pos ((cond_iff hY hzR S hy).mp hA), mul_one]
  · rw [if_neg hA, if_neg (fun h => hA ((cond_iff hY hzR S hy).mpr h)), mul_zero]

end Young.FM
