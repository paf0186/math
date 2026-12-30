/- Source: claude-review-base, Young/FM/Local.lean. -/
-- Copied unchanged from ~/young-work/review-base/fm (claude-review-base).
import Mathlib

/-! Local factors for systems of affine forms modulo a prime.

For affine forms on `(ZMod p)^n` with nonzero, pairwise independent linear
parts, the average of `∏_{i ∈ T} (p/(p-1)) 1[ψ_i x ≠ 0]` is within
`5^|T| / p^2` of one (four-density.tex, Lemma "forms": "the normalized
factors are `1 + O(1/p^2)` by pairwise independence of linear parts"). -/

open Finset BigOperators

namespace Young.FM

variable {p n : ℕ} [hp : Fact p.Prime]

def dot (a x : Fin n → ZMod p) : ZMod p := ∑ k, a k * x k

lemma dot_add (a x y : Fin n → ZMod p) : dot a (x + y) = dot a x + dot a y := by
  simp [dot, mul_add, sum_add_distrib]

lemma dot_smul (a x : Fin n → ZMod p) (t : ZMod p) : dot a (t • x) = t * dot a x := by
  simp [dot, mul_sum]; congr 1; ext k; ring

/-- All fibers of `x ↦ dot a x` have the same size when some `u` has `dot a u = 1`. -/
lemma card_fiber_one (a : Fin n → ZMod p) (b : ZMod p) (u : Fin n → ZMod p)
    (hu : dot a u = 1) :
    p * ((univ : Finset (Fin n → ZMod p)).filter (fun x => dot a x + b = 0)).card = p ^ n := by
  classical
  set F : ZMod p → Finset (Fin n → ZMod p) := fun c => univ.filter (fun x => dot a x + b = c)
  have eqc : ∀ c, (F c).card = (F 0).card := by
    intro c
    refine card_bij (fun x _ => x - c • u) ?_ ?_ ?_
    · intro x hx
      simp only [F, mem_filter, mem_univ, true_and] at hx ⊢
      rw [sub_eq_add_neg, dot_add, ← neg_smul, dot_smul, hu]; rw [← hx]; ring
    · intro x _ y _ h; simpa using h
    · intro y hy
      refine ⟨y + c • u, ?_, by simp⟩
      simp only [F, mem_filter, mem_univ, true_and] at hy ⊢
      rw [dot_add, dot_smul, hu]; rw [add_right_comm, hy]; ring
  have tot : ∑ c : ZMod p, (F c).card = p ^ n := by
    rw [← card_eq_sum_card_fiberwise (f := fun x => dot a x + b) (t := univ) (by simp)]
    simp [Fintype.card_fun, ZMod.card]
  rw [sum_congr rfl (fun c _ => eqc c), sum_const, card_univ, ZMod.card, smul_eq_mul] at tot
  exact tot

/-- Two forms with dual vectors: the common zero set has `p^n / p^2` points. -/
lemma card_fiber_two (a a' : Fin n → ZMod p) (b b' : ZMod p) (u w : Fin n → ZMod p)
    (hu : dot a u = 1) (hu' : dot a' u = 0) (hw : dot a w = 0) (hw' : dot a' w = 1) :
    p ^ 2 * ((univ : Finset (Fin n → ZMod p)).filter
      (fun x => dot a x + b = 0 ∧ dot a' x + b' = 0)).card = p ^ n := by
  classical
  set F : ZMod p × ZMod p → Finset (Fin n → ZMod p) :=
    fun c => univ.filter (fun x => (dot a x + b, dot a' x + b') = c)
  have eqc : ∀ c, (F c).card = (F 0).card := by
    intro c
    refine card_bij (fun x _ => x - (c.1 • u + c.2 • w)) ?_ ?_ ?_
    · intro x hx
      simp only [F, mem_filter, mem_univ, true_and, Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero] at hx ⊢
      rw [sub_eq_add_neg, dot_add, dot_add, neg_add, dot_add, dot_add, ← neg_smul, ← neg_smul,
        dot_smul, dot_smul, dot_smul, dot_smul, hu, hu', hw, hw']
      constructor
      · rw [← hx.1]; ring
      · rw [← hx.2]; ring
    · intro x _ y _ h; simpa using h
    · intro y hy
      refine ⟨y + (c.1 • u + c.2 • w), ?_, by simp⟩
      simp only [F, mem_filter, mem_univ, true_and, Prod.ext_iff, Prod.fst_zero,
        Prod.snd_zero] at hy ⊢
      rw [dot_add, dot_add, dot_add, dot_add, dot_smul, dot_smul, dot_smul, dot_smul,
        hu, hu', hw, hw']
      constructor
      · rw [show dot a y + (c.1 * 1 + c.2 * 0) + b = (dot a y + b) + c.1 by ring, hy.1, zero_add]
      · rw [show dot a' y + (c.1 * 0 + c.2 * 1) + b' = (dot a' y + b') + c.2 by ring, hy.2,
          zero_add]
  have tot : ∑ c : ZMod p × ZMod p, (F c).card = p ^ n := by
    rw [← card_eq_sum_card_fiberwise (f := fun x => (dot a x + b, dot a' x + b')) (t := univ)
      (by simp)]
    simp [Fintype.card_fun, ZMod.card]
  rw [sum_congr rfl (fun c _ => eqc c), sum_const, card_univ, Fintype.card_prod, ZMod.card,
    smul_eq_mul] at tot
  have : F 0 = univ.filter (fun x => dot a x + b = 0 ∧ dot a' x + b' = 0) := by
    ext x; simp [F, Prod.ext_iff]
  rw [← this, ← tot]; ring

variable {ι : Type*} [DecidableEq ι]

/-- Data of a family of affine forms with dual vectors. -/
structure Family (p n : ℕ) [Fact p.Prime] (ι : Type*) where
  A : ι → Fin n → ZMod p
  B : ι → ZMod p
  one : ∀ i, ∃ u, dot (A i) u = 1
  two : ∀ i j, i ≠ j → ∃ u w, dot (A i) u = 1 ∧ dot (A j) u = 0 ∧ dot (A i) w = 0 ∧ dot (A j) w = 1

namespace Family
variable (F : Family p n ι)

def zero (i : ι) (x : Fin n → ZMod p) : Prop := dot (F.A i) x + F.B i = 0

instance (i : ι) (x : Fin n → ZMod p) : Decidable (F.zero i x) := by unfold zero; infer_instance

/-- The normalised local factor `E ∏_{i∈T} (p/(p-1)) 1[ψ_i ≠ 0]`. -/
noncomputable def ep (T : Finset ι) : ℝ :=
  (∑ x : Fin n → ZMod p, ∏ i ∈ T, (if F.zero i x then 0 else (p:ℝ) / (p - 1))) / (p:ℝ) ^ n

/-- The count of common zeros over `K`. -/
lemma count_K (K : Finset ι) :
    ((univ.filter (fun x => ∀ k ∈ K, F.zero k x)).card : ℝ) * (p:ℝ) ^ (min K.card 2) ≤ (p:ℝ) ^ n := by
  classical
  have p0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  rcases Nat.lt_or_ge K.card 2 with hK | hK
  · interval_cases h : K.card
    · rw [card_eq_zero.mp h]; simp [Fintype.card_fun, ZMod.card]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h
      obtain ⟨u, hu⟩ := F.one i
      have := card_fiber_one (F.A i) (F.B i) u hu
      have e : (univ.filter (fun x => ∀ k ∈ ({i} : Finset ι), F.zero k x)) =
          univ.filter (fun x => dot (F.A i) x + F.B i = 0) := by
        ext x; simp [zero]
      rw [e]; simp only [min_eq_left (show 1 ≤ 2 by norm_num), pow_one]
      have : ((p * (univ.filter (fun x => dot (F.A i) x + F.B i = 0)).card : ℕ) : ℝ) = (p:ℝ)^n := by
        rw [this]; push_cast; ring
      push_cast at this; linarith
  · obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (by omega : 1 < K.card)
    obtain ⟨u, w, h1, h2, h3, h4⟩ := F.two i j hij
    have c2 := card_fiber_two (F.A i) (F.A j) (F.B i) (F.B j) u w h1 h2 h3 h4
    have sub : univ.filter (fun x => ∀ k ∈ K, F.zero k x) ⊆
        univ.filter (fun x => dot (F.A i) x + F.B i = 0 ∧ dot (F.A j) x + F.B j = 0) := by
      intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact ⟨hx i hi, hx j hj⟩
    have le := card_le_card sub
    rw [min_eq_right hK]
    have c2r : (p:ℝ)^2 * ((univ.filter (fun x => dot (F.A i) x + F.B i = 0 ∧
        dot (F.A j) x + F.B j = 0)).card : ℝ) = (p:ℝ)^n := by exact_mod_cast c2
    have : ((univ.filter (fun x => ∀ k ∈ K, F.zero k x)).card : ℝ) ≤
        (univ.filter (fun x => dot (F.A i) x + F.B i = 0 ∧ dot (F.A j) x + F.B j = 0)).card := by
      exact_mod_cast le
    nlinarith [pow_pos p0 2]

/-- `g_i = (p/(p-1)) 1[ψ_i ≠ 0] - 1`. -/
noncomputable def g (i : ι) (x : Fin n → ZMod p) : ℝ :=
  (if F.zero i x then 0 else (p:ℝ) / (p - 1)) - 1

omit F in
lemma p_ge : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le

lemma abs_g_le (i : ι) (x : Fin n → ZMod p) :
    |F.g i x| ≤ 1 / ((p:ℝ) - 1) + (if F.zero i x then 1 else 0) := by
  have h2 : (2:ℝ) ≤ p := p_ge
  have p1 : (0:ℝ) < p - 1 := by linarith
  unfold g
  split_ifs
  · have : (0:ℝ) ≤ 1 / ((p:ℝ) - 1) := by positivity
    rw [show (0:ℝ) - 1 = -1 by ring, abs_neg, abs_one]; linarith
  · rw [show (p:ℝ) / (p - 1) - 1 = 1 / (p - 1) by field_simp; ring, add_zero]
    exact le_of_eq (abs_of_pos (by positivity))

lemma sum_g (i : ι) : ∑ x : Fin n → ZMod p, F.g i x = 0 := by
  classical
  have h2 : (2:ℝ) ≤ p := p_ge
  have p1 : (0:ℝ) < p - 1 := by linarith
  obtain ⟨u, hu⟩ := F.one i
  have c1 := card_fiber_one (F.A i) (F.B i) u hu
  set Z := (univ.filter (fun x : Fin n → ZMod p => dot (F.A i) x + F.B i = 0)).card
  have hZ : (p:ℝ) * Z = (p:ℝ) ^ n := by exact_mod_cast c1
  unfold g
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  push_cast
  have e : ((univ.filter (fun x : Fin n → ZMod p => ¬ F.zero i x)).card : ℝ) = (p:ℝ) ^ n - Z := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod p)))
      (p := fun x => F.zero i x)
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    have hz : (univ.filter (fun x : Fin n → ZMod p => F.zero i x)).card = Z := by
      simp only [Z, zero]
    rw [hz] at this
    push_cast
    have : ((univ.filter (fun x : Fin n → ZMod p => ¬ F.zero i x)).card : ℝ) + Z = (p:ℝ)^n := by
      exact_mod_cast (by omega : (univ.filter (fun x : Fin n → ZMod p => ¬ F.zero i x)).card + Z = p^n)
    linarith
  rw [e]
  have p0 : (p:ℝ) ≠ 0 := by linarith
  field_simp
  linear_combination (-(1:ℝ)) * hZ

lemma sum_prod_ind (K : Finset ι) :
    ∑ x : Fin n → ZMod p, ∏ i ∈ K, (if F.zero i x then (1:ℝ) else 0) =
      (univ.filter (fun x => ∀ k ∈ K, F.zero k x)).card := by
  classical
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_ite_zero]
  split_ifs <;> simp

/-- Terms with at least two forms are `O(p^n / p^2)`. -/
lemma S_bound (J : Finset ι) (hJ : 2 ≤ J.card) :
    |∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x| ≤ (p:ℝ) ^ n * 4 ^ J.card / (p:ℝ) ^ 2 := by
  classical
  have h2 : (2:ℝ) ≤ p := p_ge
  have p0 : (0:ℝ) < p := by linarith
  have p1 : (0:ℝ) < p - 1 := by linarith
  set α : ℝ := 1 / ((p:ℝ) - 1)
  have α0 : 0 ≤ α := by positivity
  have α2 : α ≤ 2 / p := by
    rw [div_le_div_iff₀ p1 p0]; linarith
  calc |∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x|
      ≤ ∑ x : Fin n → ZMod p, ∏ i ∈ J, (α + (if F.zero i x then 1 else 0)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
        rw [abs_prod]
        exact prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => F.abs_g_le i x)
    _ = ∑ K ∈ J.powerset, α ^ (J.card - K.card) *
          ((univ.filter (fun x => ∀ k ∈ K, F.zero k x)).card : ℝ) := by
        simp_rw [add_comm α, prod_add]
        rw [sum_comm]
        refine sum_congr rfl fun K hK => ?_
        rw [← sum_prod_ind, mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [prod_const, card_sdiff, inter_eq_left.mpr (mem_powerset.mp hK), mul_comm]
    _ ≤ ∑ K ∈ J.powerset, (p:ℝ) ^ n * 2 ^ J.card / (p:ℝ) ^ 2 := by
        refine sum_le_sum fun K hK => ?_
        have sub := mem_powerset.mp hK
        have kc := card_le_card sub
        have cK := F.count_K K
        set N : ℝ := ((univ.filter (fun x => ∀ k ∈ K, F.zero k x)).card : ℝ)
        have N0 : 0 ≤ N := by positivity
        set m := J.card - K.card
        set e := min K.card 2
        have me : 2 ≤ m + e := by
          simp only [m, e]; omega
        have hαm : α ^ m ≤ 2 ^ m / (p:ℝ) ^ m := (pow_le_pow_left₀ α0 α2 m).trans_eq (div_pow 2 (p:ℝ) m)
        have N' : N ≤ (p:ℝ) ^ n / (p:ℝ) ^ e := by rw [le_div_iff₀ (pow_pos p0 e)]; exact cK
        calc α ^ m * N ≤ (2 ^ m / (p:ℝ) ^ m) * ((p:ℝ) ^ n / (p:ℝ) ^ e) :=
              mul_le_mul hαm N' N0 (by positivity)
          _ = (p:ℝ) ^ n * 2 ^ m / (p:ℝ) ^ (m + e) := by rw [pow_add]; field_simp
          _ ≤ (p:ℝ) ^ n * 2 ^ J.card / (p:ℝ) ^ 2 := by
              apply div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
                (by positivity) (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) me)
    _ = (p:ℝ) ^ n * 4 ^ J.card / (p:ℝ) ^ 2 := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast
        rw [show (4:ℝ) = 2 * 2 by norm_num, mul_pow]; ring

lemma S_bound' (J : Finset ι) (hJ : J.Nonempty) :
    |∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x| ≤ (p:ℝ) ^ n * 4 ^ J.card / (p:ℝ) ^ 2 := by
  rcases Nat.lt_or_ge J.card 2 with h | h
  · have h1 : J.card = 1 := by have := hJ.card_pos; omega
    obtain ⟨i, rfl⟩ := card_eq_one.mp h1
    simp only [prod_singleton, F.sum_g i, abs_zero]
    positivity
  · exact F.S_bound J h

/-- The local factor is `1 + O(5^|T| / p^2)`. -/
theorem ep_bound (T : Finset ι) : |F.ep T - 1| ≤ 5 ^ T.card / (p:ℝ) ^ 2 := by
  classical
  have h2 : (2:ℝ) ≤ p := p_ge
  have p0 : (0:ℝ) < p := by linarith
  have pn : (0:ℝ) < (p:ℝ) ^ n := pow_pos p0 n
  have expand : ∑ x : Fin n → ZMod p, ∏ i ∈ T, (if F.zero i x then 0 else (p:ℝ) / (p - 1)) =
      ∑ J ∈ T.powerset, ∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← prod_one_add]
    refine prod_congr rfl fun i _ => ?_
    unfold g; ring
  have split : ∑ J ∈ T.powerset, ∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x =
      (p:ℝ) ^ n + ∑ J ∈ T.powerset.erase ∅, ∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x := by
    rw [← add_sum_erase _ _ (empty_mem_powerset T)]
    simp [Fintype.card_fun, ZMod.card]
  have rest : |∑ J ∈ T.powerset.erase ∅, ∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x| ≤
      (p:ℝ) ^ n * 5 ^ T.card / (p:ℝ) ^ 2 := by
    calc _ ≤ ∑ J ∈ T.powerset.erase ∅, |∑ x : Fin n → ZMod p, ∏ i ∈ J, F.g i x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ J ∈ T.powerset.erase ∅, (p:ℝ) ^ n * 4 ^ J.card / (p:ℝ) ^ 2 := by
          refine sum_le_sum fun J hJ => F.S_bound' J ?_
          exact nonempty_iff_ne_empty.mpr (ne_of_mem_erase hJ)
      _ ≤ ∑ J ∈ T.powerset, (p:ℝ) ^ n * 4 ^ J.card / (p:ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity)
      _ = (p:ℝ) ^ n * 5 ^ T.card / (p:ℝ) ^ 2 := by
          rw [← sum_div, ← mul_sum]
          have : ∑ J ∈ T.powerset, (4:ℝ) ^ J.card = 5 ^ T.card := by
            have := prod_one_add (s := T) (f := fun _ => (4:ℝ))
            simp only [prod_const] at this
            rw [← this]; norm_num
          rw [this]
  unfold ep
  rw [expand, split, add_div, div_self pn.ne', add_sub_cancel_left, abs_div, abs_of_pos pn,
    div_le_iff₀ pn]
  calc _ ≤ (p:ℝ) ^ n * 5 ^ T.card / (p:ℝ) ^ 2 := rest
    _ = _ := by ring

end Family
end Young.FM
