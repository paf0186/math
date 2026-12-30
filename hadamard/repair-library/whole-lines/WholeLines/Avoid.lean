import Mathlib.Tactic

/-! Avoidance by exposing events one at a time on a finite uniform space. -/
open Finset
open scoped BigOperators
noncomputable section
namespace WholeLines.Draw
open Classical

variable {Ω J : Type*} [Fintype Ω]

def ind (p : Prop) : ℝ := if p then 1 else 0

def prob (P : Ω → Prop) : ℝ := (∑ x, ind (P x)) / Fintype.card Ω

theorem prob_card (P : Ω → Prop) :
    prob P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [prob, ind, sum_boole]

theorem nonneg (P : Ω → Prop) : 0 ≤ prob P := by rw [prob_card]; positivity

theorem le_one (P : Ω → Prop) : prob P ≤ 1 := by
  rw [prob_card]
  by_cases h : Fintype.card Ω = 0
  · simp [h]
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast card_le_univ _

theorem mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : prob P ≤ prob Q := by
  rw [prob_card, prob_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h x (mem_filter.mp hx).2⟩

theorem split (P Q : Ω → Prop) :
    prob P = prob (fun x => P x ∧ Q x) + prob (fun x => P x ∧ ¬Q x) := by
  unfold prob
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : Q x <;> simp [ind, h]

theorem union_le (P : Ω → Prop) (S : Finset J) (E : J → Ω → Prop)
    (h : ∀ x, P x → ∃ j ∈ S, E j x) : prob P ≤ ∑ j ∈ S, prob (E j) := by
  unfold prob
  rw [← sum_div, sum_comm (s := S)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro x _
  have hn (j : J) (_ : j ∈ S) : 0 ≤ ind (E j x) := by unfold ind; split <;> norm_num
  by_cases hp : P x
  · obtain ⟨j,hj,he⟩ := h x hp
    simpa [ind, hp, he] using single_le_sum hn hj
  · simp [ind, hp]

def avoid (E : J → Ω → Prop) (S : Finset J) (x : Ω) := ∀ j ∈ S, ¬ E j x

theorem drop_neighbors (E : J → Ω → Prop) (S : Finset J) (D : J → Prop) [DecidablePred D] (P : Ω → Prop) :
    prob (fun x => P x ∧ avoid E (S.filter D) x) ≤
      prob (fun x => P x ∧ avoid E S x) +
      ∑ j ∈ S.filter (fun j => ¬D j), prob (fun x => P x ∧ E j x) := by
  rw [split _ (avoid E S)]
  apply add_le_add
  · exact mono fun x h => ⟨h.1.1,h.2⟩
  · apply union_le
    intro x hx
    have h := hx.2
    unfold avoid at h
    push Not at h
    obtain ⟨j,hj,he⟩ := h
    exact ⟨j, mem_filter.mpr ⟨hj, fun hd => hx.1.2 j (mem_filter.mpr ⟨hj,hd⟩) he⟩,
      hx.1.1,he⟩

theorem step_error (E : J → Ω → Prop) (S : Finset J) (D : J → Prop) [DecidablePred D] (i : J)
    {q : ℝ} (hq : 0 ≤ q) (hi : prob (E i) ≤ q)
    (hj : ∀ j ∈ S, prob (E j) ≤ q)
    (hind : prob (fun x => E i x ∧ avoid E (S.filter D) x) =
      prob (E i) * prob (avoid E (S.filter D)))
    (hp : ∀ j ∈ S, ¬D j → prob (fun x => E i x ∧ E j x) ≤ q^2) :
    |prob (avoid E (insert i S)) - (1 - prob (E i)) * prob (avoid E S)| ≤
      (S.filter (fun j => ¬D j)).card * q^2 := by
  let T := S.filter (fun j => ¬D j)
  have hsmall : ∀ x, avoid E S x → avoid E (S.filter D) x :=
    fun x hx j hj => hx j (mem_filter.mp hj).1
  have h1 := drop_neighbors E S D (E i)
  have h2 := drop_neighbors E S D (fun _ => True)
  simp only [true_and] at h2
  have h3 := mono hsmall
  have h4 : prob (fun x => E i x ∧ avoid E S x) ≤ prob (E i) * prob (avoid E (S.filter D)) := by
    rw [← hind]
    exact mono fun x hx => ⟨hx.1,hsmall x hx.2⟩
  have h5 : (∑ j ∈ T, prob (E j)) ≤ T.card * q := by
    simpa using sum_le_card_nsmul T (fun j => prob (E j)) q fun j h => hj j (mem_filter.mp h).1
  have h6 : (∑ j ∈ T, prob (fun x => E i x ∧ E j x)) ≤ T.card * q^2 := by
    simpa using sum_le_card_nsmul T (fun j => prob (fun x => E i x ∧ E j x)) (q^2)
      fun j h => hp j (mem_filter.mp h).1 (mem_filter.mp h).2
  have h7 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h5 _)) (nonneg (E i))
  have h8 := mul_le_mul_of_nonneg_left hi (mul_nonneg (Nat.cast_nonneg (α := ℝ) T.card) hq)
  have h9 := mul_le_mul_of_nonneg_left h3 (nonneg (E i))
  have hs : prob (avoid E S) = prob (fun x => E i x ∧ avoid E S x) +
      prob (avoid E (insert i S)) := by
    rw [split _ (E i)]
    congr 1
    · simp only [and_comm]
    · congr 1
      funext x
      simp [avoid, and_comm]
  rw [hind] at h1
  change _ ≤ (T.card : ℝ) * q^2
  change _ ≤ _ + ∑ j ∈ T, _ at h1
  apply abs_le.mpr
  constructor <;> linarith only [h1,h4,h6,h7,h8,h9,hs]


theorem exp_step {p : ℝ} (hp : 0 ≤ p) :
    |(1-p) - Real.exp (-p)| ≤ p^2 := by
  have he := Real.add_one_le_exp (-p)
  have hl := Real.add_one_le_exp p
  have hx := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-p)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hx
  exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left he hp], by nlinarith⟩

theorem avoidance_bound [Nonempty Ω] (E : J → Ω → Prop) (S : Finset J)
    (D : J → J → Prop) [∀ i, DecidablePred (D i)] {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hE : ∀ i ∈ S, prob (E i) = p)
    (hind : ∀ i ∈ S, ∀ T ⊆ S, prob (fun x => E i x ∧ avoid E (T.filter (D i)) x) =
      prob (E i) * prob (avoid E (T.filter (D i))))
    (hj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬D i j → prob (fun x => E i x ∧ E j x) ≤ q^2)
    (m : ℕ) (hm : ∀ i ∈ S, (S.filter (fun j => ¬D i j)).card ≤ m) :
    |prob (avoid E S) - Real.exp (-(S.card : ℝ) * p)| ≤ S.card * ((m:ℝ)+1) * q^2 := by
  have aux (T : Finset J) (hT : T ⊆ S) :
      |prob (avoid E T) - Real.exp (-(T.card : ℝ) * p)| ≤ T.card * ((m:ℝ)+1) * q^2 := by
    induction T using Finset.induction_on with
    | empty =>
      have h : avoid E ∅ = fun _ => True := by funext x; simp [avoid]
      have hpos : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [h, prob, ind, hpos]
    | @insert i T hi ih =>
      obtain ⟨hiS,hTS⟩ := insert_subset_iff.mp hT
      specialize ih hTS
      have he := step_error E T (D i) i (hp.trans hpq) ((hE i hiS).le.trans hpq)
        (fun j h => (hE j (hTS h)).le.trans hpq) (hind i hiS T hTS)
        (fun j h => hj i hiS j (hTS h) (by rintro rfl; contradiction))
      rw [hE i hiS] at he
      have hc : (T.filter (fun j => ¬D i j)).card ≤ m :=
        (card_le_card (filter_subset_filter _ hTS)).trans (hm i hiS)
      have he' := he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg q))
      let a := Real.exp (-(T.card : ℝ)*p)
      have ha : |a| ≤ 1 := by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by simp) hp
      have hp1 : p ≤ 1 := (hE i hiS).symm.le.trans (le_one _)
      have h1 : |1-p| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
      have hb := mul_le_mul (exp_step hp) ha (abs_nonneg _) (sq_nonneg p)
      have hd := mul_le_mul h1 ih (abs_nonneg _) zero_le_one
      rw [← abs_mul, mul_one] at hb
      rw [← abs_mul, one_mul] at hd
      have hsq : p^2 ≤ q^2 := by gcongr
      have heq : Real.exp (-((insert i T).card : ℝ)*p) = Real.exp (-p) * a := by
        unfold a
        rw [← Real.exp_add, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        congr 1
        ring
      rw [heq,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      unfold a at *
      rw [abs_le] at he' hd hb ⊢
      constructor <;> linarith only [he'.1,he'.2,hd.1,hd.2,hb.1,hb.2,hsq]
  exact aux S (Subset.refl _)

section Product
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

def exchange (S : Finset K) : Equiv.Perm ((K → I) × (K → I)) where
  toFun x := (fun k => if k ∈ S then x.2 k else x.1 k,
              fun k => if k ∈ S then x.1 k else x.2 k)
  invFun x := (fun k => if k ∈ S then x.2 k else x.1 k,
               fun k => if k ∈ S then x.1 k else x.2 k)
  left_inv x := by ext k <;> by_cases h : k ∈ S <;> simp [h]
  right_inv x := by ext k <;> by_cases h : k ∈ S <;> simp [h]

theorem independent [Nonempty I] (S : Finset K) (P Q : (K → I) → Prop)
    (hP : ∀ x y, (∀ k ∈ S, x k = y k) → (P x ↔ P y))
    (hQ : ∀ x y, (∀ k ∉ S, x k = y k) → (Q x ↔ Q y)) :
    prob (fun x => P x ∧ Q x) = prob P * prob Q := by
  let f (z : (K → I) × (K → I)) := ind (P z.1 ∧ Q z.1)
  have he (x y : K → I) : f (exchange S (x,y)) = ind (Q x) * ind (P y) := by
    have hp := hP (exchange S (x,y)).1 y (by intro k hk; simp [exchange,hk])
    have hq := hQ (exchange S (x,y)).1 x (by intro k hk; simp [exchange,hk])
    unfold f
    rw [hp,hq]
    by_cases h : Q x <;> simp [ind,h]
  have h := Equiv.sum_comp (exchange (I := I) S) f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [he, ← mul_sum, ← sum_mul, f, sum_const, card_univ, nsmul_eq_mul] at h
  unfold prob
  have hn : (Fintype.card (K → I) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  nlinarith only [h]

def refresh (k : K) : Equiv.Perm ((K → I) × I) where
  toFun x := (Function.update x.1 k x.2, x.1 k)
  invFun x := (Function.update x.1 k x.2, x.1 k)
  left_inv x := by simp
  right_inv x := by simp

theorem fresh [Nonempty I] (k : K) (P Q : (K → I) → Prop)
    (hp : ∀ x a, P (Function.update x k a) ↔ P x)
    (hq : ∀ x a b, Q (Function.update x k a) → Q (Function.update x k b) → a = b) :
    prob (fun x => P x ∧ Q x) ≤ prob P * (Fintype.card I : ℝ)⁻¹ := by
  let f (z : (K → I) × I) := ind (P z.1 ∧ Q z.1)
  have he (x : K → I) : (∑ a, f (refresh k (x,a))) ≤ ind (P x) := by
    simp only [f, refresh, Equiv.coe_fn_mk, hp]
    by_cases h : P x
    · simp only [h,true_and, ind, ite_true, sum_boole]
      exact_mod_cast card_le_one.mpr fun a ha b hb => hq x a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
    · simp [ind,h]
  have h := sum_le_sum (s := univ) (fun x _ => he x)
  rw [← Fintype.sum_prod_type (f := fun z => f (refresh k z)),
    Equiv.sum_comp (refresh k) f,Fintype.sum_prod_type] at h
  simp only [f, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hK : 0 < (Fintype.card (K → I) : ℝ) := by positivity
  unfold prob
  field_simp
  nlinarith only [h]

end Product
end WholeLines.Draw
