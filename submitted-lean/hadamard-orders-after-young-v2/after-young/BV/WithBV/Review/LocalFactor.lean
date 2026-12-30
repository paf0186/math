/- Source: claude-young-review, Review/LocalFactor.lean. -/
import Mathlib

/-!
# Counting zeros of affine forms over `ZMod p`

`card_fiber`: a surjective linear map `V -> W` over a finite field has all
fibers of size `q^(dim V - dim W)`. Instances: one nonzero form has
`p^(n-1)` zeros, two forms with a nonzero 2 by 2 minor have `p^(n-2)`
common zeros. These are the counts behind the local factors
`1 + O(1/p^2)` of the eighteen-form system (almost.tex Section 3).
-/

open Finset Module

namespace Review.LocalFactor

variable {K V W : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]
  [Fintype V] [DecidableEq V] [DecidableEq W]

theorem card_fiber (f : V →ₗ[K] W) (hf : Function.Surjective f) (w : W) :
    (univ.filter fun x => f x = w).card = Fintype.card K ^ (finrank K V - finrank K W) := by
  classical
  obtain ⟨x0, hx0⟩ := hf w
  -- the fiber is a translate of the kernel
  have e : (univ.filter fun x => f x = w).card = Fintype.card (LinearMap.ker f) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1 - x0, by
          have := (mem_filter.mp x.2).2
          simp [LinearMap.mem_ker, map_sub, this, hx0]⟩
        invFun := fun k => ⟨k.1 + x0, by
          simp [LinearMap.mem_ker.mp k.2, hx0]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun k => by ext; simp }
  rw [e, Module.card_eq_pow_finrank (K := K)]
  congr 1
  have rn := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at rn
  omega

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}

/-- The linear part `x -> sum_j a_j x_j`. -/
def lin (a : Fin n → ZMod p) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp [mul_add, sum_add_distrib]
  map_smul' c x := by simp [mul_sum, mul_left_comm]

theorem lin_surj (a : Fin n → ZMod p) (ha : a ≠ 0) : Function.Surjective (lin a) := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
  intro y
  refine ⟨Pi.single j (y / a j), ?_⟩
  simp only [lin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_eq_single j]
  · simp only [Pi.single_eq_same]; exact mul_div_cancel₀ y hj
  · intro k _ hk; simp [hk]
  · simp

/-- One nonzero affine form has `p^(n-1)` zeros. -/
theorem card_zero_one (a : Fin n → ZMod p) (ha : a ≠ 0) (c : ZMod p) :
    (univ.filter fun x : Fin n → ZMod p => ∑ j, a j * x j + c = 0).card = p ^ (n - 1) := by
  classical
  have := card_fiber (lin a) (lin_surj a ha) (-c)
  rw [ZMod.card, finrank_fin_fun, Module.finrank_self] at this
  rw [← this]
  congr 1; ext x; simp [lin, eq_neg_iff_add_eq_zero]

/-- The pair of linear parts as one map to `ZMod p × ZMod p`. -/
def lin2 (a b : Fin n → ZMod p) : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p × ZMod p :=
  (lin a).prod (lin b)

theorem lin2_surj (a b : Fin n → ZMod p) (i j : Fin n) (hm : a i * b j - a j * b i ≠ 0) :
    Function.Surjective (lin2 a b) := by
  classical
  have hij : i ≠ j := by rintro rfl; exact hm (by ring)
  intro ⟨s, t⟩
  set D := a i * b j - a j * b i
  refine ⟨Pi.single i ((s * b j - t * a j) / D) + Pi.single j ((t * a i - s * b i) / D), ?_⟩
  show ((lin a) _, (lin b) _) = (s, t)
  simp only [lin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
    mul_add, sum_add_distrib, Prod.mk.injEq]
  have si : ∀ (c : Fin n → ZMod p) (k : Fin n) (y : ZMod p),
      ∑ l, c l * (Pi.single k y : Fin n → ZMod p) l = c k * y := by
    intro c k y; rw [sum_eq_single k] <;> simp_all
  rw [si, si, si, si]
  constructor <;> field_simp <;> ring

/-- Two forms with a nonzero 2 by 2 minor have `p^(n-2)` common zeros. -/
theorem card_zero_two (a b : Fin n → ZMod p) (i j : Fin n) (hm : a i * b j - a j * b i ≠ 0)
    (c d : ZMod p) :
    (univ.filter fun x : Fin n → ZMod p =>
      ∑ k, a k * x k + c = 0 ∧ ∑ k, b k * x k + d = 0).card = p ^ (n - 2) := by
  classical
  have := card_fiber (lin2 a b) (lin2_surj a b i j hm) (-c, -d)
  rw [ZMod.card, finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at this
  rw [← this]
  congr 1; ext x
  simp [lin2, lin, eq_neg_iff_add_eq_zero]

/-! ## Bonferroni over a family of forms -/

variable {m : ℕ} (A : Fin m → Fin n → ZMod p) (C : Fin m → ZMod p)

/-- The value of form `i` at `x`. -/
def ψ (i : Fin m) (x : Fin n → ZMod p) : ZMod p := ∑ k, A i k * x k + C i

open Classical in
/-- Points where no form in `S` vanishes. -/
noncomputable def Nfree (S : Finset (Fin m)) : ℕ :=
  (univ.filter fun x : Fin n → ZMod p => ∀ i ∈ S, ψ A C i x ≠ 0).card

/-- Pointwise Bonferroni: `1 - m <= [m = 0] <= 1 - m + C(m, 2)` for counts `m`. -/
theorem bonf_point (k : ℕ) :
    (1 : ℤ) - k ≤ (if k = 0 then 1 else 0) ∧
      (if k = 0 then (1 : ℤ) else 0) ≤ 1 - k + (k.choose 2 : ℤ) := by
  rcases k with _ | _ | k
  · simp
  · simp
  · refine ⟨by push_cast; linarith [Nat.cast_nonneg (α := ℤ) k], ?_⟩
    simp only [Nat.succ_ne_zero, if_false]
    have : k + 1 ≤ (k + 1 + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; omega
    have : ((k + 1 : ℕ) : ℤ) ≤ ((k + 1 + 1).choose 2 : ℕ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith

open Classical in
theorem sum_ind_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ∑ x, (if P x then (1 : ℤ) else 0) = ((univ.filter P).card : ℤ) := by
  rw [sum_boole]

open Classical in
theorem Nfree_bounds (S : Finset (Fin m)) (hA : ∀ i, A i ≠ 0)
    (hM : ∀ i j, i ≠ j → ∃ k l, A i k * A j l - A i l * A j k ≠ 0) :
    (p ^ n : ℤ) - S.card * p ^ (n - 1) ≤ Nfree A C S ∧
      (Nfree A C S : ℤ) ≤ p ^ n - S.card * p ^ (n - 1) + S.card.choose 2 * p ^ (n - 2) := by
  set Z : (Fin n → ZMod p) → ℕ := fun x => (S.filter fun i => ψ A C i x = 0).card
  have hN : (Nfree A C S : ℤ) = ∑ x : Fin n → ZMod p, (if Z x = 0 then (1 : ℤ) else 0) := by
    simp only [sum_boole]
    unfold Nfree
    congr 2; ext x
    simp only [mem_filter, mem_univ, true_and, Z, card_eq_zero, filter_eq_empty_iff]
  have h1 : ∑ x : Fin n → ZMod p, (Z x : ℤ) = S.card * p ^ (n - 1) := by
    have e : ∀ x, (Z x : ℤ) = ∑ i ∈ S, (if ψ A C i x = 0 then (1 : ℤ) else 0) := by
      intro x; simp only [Z]; rw [card_filter]; push_cast; rfl
    simp only [e]
    rw [sum_comm]
    have : ∀ i ∈ S, ∑ x : Fin n → ZMod p, (if ψ A C i x = 0 then (1 : ℤ) else 0) = p ^ (n - 1) := by
      intro i _
      simp only [sum_boole]
      exact_mod_cast card_zero_one (A i) (hA i) (C i)
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  have h2 : ∑ x : Fin n → ZMod p, ((Z x).choose 2 : ℤ) = S.card.choose 2 * p ^ (n - 2) := by
    have e : ∀ x, ((Z x).choose 2 : ℤ) =
        ∑ T ∈ S.powersetCard 2, (if ∀ i ∈ T, ψ A C i x = 0 then (1 : ℤ) else 0) := by
      intro x
      have : (S.filter fun i => ψ A C i x = 0).powersetCard 2 =
          (S.powersetCard 2).filter (fun T => ∀ i ∈ T, ψ A C i x = 0) := by
        ext T; simp only [mem_powersetCard, mem_filter, subset_iff]
        aesop
      simp only [Z]
      rw [← card_powersetCard, this, card_filter]; push_cast; rfl
    simp only [e]
    rw [sum_comm]
    have : ∀ T ∈ S.powersetCard 2,
        ∑ x : Fin n → ZMod p, (if ∀ i ∈ T, ψ A C i x = 0 then (1 : ℤ) else 0) = p ^ (n - 2) := by
      intro T hT
      obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hT).2
      obtain ⟨k, l, hkl⟩ := hM i j hij
      simp only [sum_boole]
      have := card_zero_two (A i) (A j) k l hkl (C i) (C j)
      have e2 : (univ.filter fun x : Fin n → ZMod p => ∀ i' ∈ ({i, j} : Finset (Fin m)),
          ψ A C i' x = 0) = (univ.filter fun x : Fin n → ZMod p =>
          ∑ k, A i k * x k + C i = 0 ∧ ∑ k, A j k * x k + C j = 0) := by
        ext x; simp [ψ]
      rw [e2, this]; push_cast; ring
    rw [sum_congr rfl this, sum_const, card_powersetCard, nsmul_eq_mul]
  have card : (Fintype.card (Fin n → ZMod p) : ℤ) = p ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; ring
  constructor
  · rw [hN]
    calc (p ^ n : ℤ) - S.card * p ^ (n - 1) = ∑ x : Fin n → ZMod p, ((1 : ℤ) - Z x) := by
          rw [sum_sub_distrib, h1, sum_const, card_univ, ← card]; simp
      _ ≤ _ := sum_le_sum fun x _ => (bonf_point (Z x)).1
  · rw [hN]
    calc ∑ x : Fin n → ZMod p, (if Z x = 0 then (1 : ℤ) else 0)
        ≤ ∑ x : Fin n → ZMod p, ((1 : ℤ) - Z x + (Z x).choose 2) :=
          sum_le_sum fun x _ => (bonf_point (Z x)).2
      _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, h1, h2, sum_const, card_univ, ← card]; simp

/-! ## The local factor -/

open Real

/-- The local factor at `p`: the average over `(Z/p)^n` of
`prod_{i in S} (1 - 1/p)^(-1) 1[psi_i(x) != 0]`. -/
noncomputable def Eloc (S : Finset (Fin m)) : ℝ :=
  (∑ x : Fin n → ZMod p, ∏ i ∈ S, ((1 - 1 / (p : ℝ))⁻¹ *
    (if ψ A C i x ≠ 0 then 1 else 0))) / (p : ℝ) ^ n

theorem Eloc_eq (S : Finset (Fin m)) :
    Eloc A C S = (1 - 1 / (p : ℝ))⁻¹ ^ S.card * (Nfree A C S : ℝ) / (p : ℝ) ^ n := by
  classical
  unfold Eloc Nfree
  congr 1
  rw [card_filter, Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib, prod_const]
  congr 1
  by_cases h : ∀ i ∈ S, ψ A C i x ≠ 0
  · rw [if_pos h, prod_eq_one fun i hi => if_pos (h i hi)]; simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨i, hi, hz⟩ := h
    rw [prod_eq_zero hi (by simp [hz])]; simp

/-- `|E_p(S) - 1| <= 400/p^2` for `p >= 37` and `|S| <= 18`. -/
theorem Eloc_near_one (S : Finset (Fin m)) (hS : S.card ≤ 18) (hp37 : 37 ≤ p) (hn : 2 ≤ n)
    (hA : ∀ i, A i ≠ 0) (hM : ∀ i j, i ≠ j → ∃ k l, A i k * A j l - A i l * A j k ≠ 0) :
    |Eloc A C S - 1| ≤ 400 / (p : ℝ) ^ 2 := by
  obtain ⟨lo, hi⟩ := Nfree_bounds A C S hA hM
  set k := S.card
  have pR : (37 : ℝ) ≤ p := by exact_mod_cast hp37
  have p0 : (0 : ℝ) < p := by linarith
  have kR : (k : ℝ) ≤ 18 := by exact_mod_cast hS
  have k0 : (0 : ℝ) ≤ k := by positivity
  have pn : (p : ℝ) ^ n = p ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  have pn2 : (p : ℝ) ^ n = p ^ (n - 2) * p ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have pnpos : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  set r := (Nfree A C S : ℝ) / (p : ℝ) ^ n
  have rlo : 1 - k / p ≤ r := by
    have : ((p : ℝ) ^ n - k * p ^ (n - 1)) ≤ Nfree A C S := by exact_mod_cast lo
    rw [le_div_iff₀ pnpos]
    have e : (1 - (k : ℝ) / p) * (p : ℝ) ^ n = (p : ℝ) ^ n - k * p ^ (n - 1) := by
      rw [pn]; field_simp
    linarith
  have rhi : r ≤ 1 - k / p + k ^ 2 / (2 * p ^ 2) := by
    have : (Nfree A C S : ℝ) ≤ (p : ℝ) ^ n - k * p ^ (n - 1) + k.choose 2 * p ^ (n - 2) := by
      exact_mod_cast hi
    have ch : (k.choose 2 : ℝ) ≤ k ^ 2 / 2 := by
      rw [Nat.cast_choose_two]; nlinarith
    rw [div_le_iff₀ pnpos]
    have e : (1 - (k : ℝ) / p + k ^ 2 / (2 * p ^ 2)) * (p : ℝ) ^ n =
        (p : ℝ) ^ n - k * p ^ (n - 1) + k ^ 2 / 2 * p ^ (n - 2) := by
      rw [pn2]; rw [show (p : ℝ) ^ (n - 1) = p ^ (n - 2) * p by
        rw [← pow_succ]; congr 1; omega]
      field_simp
    have : (k.choose 2 : ℝ) * p ^ (n - 2) ≤ k ^ 2 / 2 * p ^ (n - 2) :=
      mul_le_mul_of_nonneg_right ch (by positivity)
    linarith
  have p1 : (0 : ℝ) < p - 1 := by linarith
  set c := (1 - 1 / (p : ℝ))⁻¹
  have hc : c = 1 + 1 / (p - 1) := by
    simp only [c]
    rw [show (1 : ℝ) - 1 / p = (p - 1) / p by field_simp, inv_div]
    field_simp; ring
  have c0 : 0 < c := by rw [hc]; positivity
  have hE : Eloc A C S = c ^ k * r := by rw [Eloc_eq]; simp only [r]; ring
  rw [hE, abs_le]
  constructor
  · -- c^k >= 1 + k/p, r >= 1 - k/p >= 0
    have b1 : 1 + k / (p : ℝ) ≤ c ^ k := by
      have := one_add_mul_le_pow (a := 1 / (p : ℝ)) (by
        have : (0 : ℝ) ≤ 1 / p := by positivity
        linarith) k
      have : (1 : ℝ) + 1 / p ≤ c := by
        rw [hc]; gcongr; linarith
      calc 1 + k / (p : ℝ) = 1 + k * (1 / p) := by ring
        _ ≤ (1 + 1 / p) ^ k := by assumption
        _ ≤ c ^ k := pow_le_pow_left₀ (by positivity) this k
    have r0 : 0 ≤ 1 - k / (p : ℝ) := by
      rw [sub_nonneg, div_le_one p0]; linarith
    have : (1 + k / (p : ℝ)) * (1 - k / p) ≤ c ^ k * r :=
      mul_le_mul b1 rlo r0 (by positivity)
    have e : (1 + k / (p : ℝ)) * (1 - k / p) = 1 - k ^ 2 / p ^ 2 := by field_simp; ring
    have : (k : ℝ) ^ 2 / p ^ 2 ≤ 400 / p ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
    linarith
  · -- c^k <= exp(k/(p-1)), r <= exp(-k/p + k^2/(2p^2))
    have b1 : c ^ k ≤ exp (k / (p - 1)) := by
      rw [hc]
      calc (1 + 1 / ((p : ℝ) - 1)) ^ k ≤ exp (1 / ((p : ℝ) - 1)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / ((p : ℝ) - 1))]) k
        _ = exp (k / (p - 1)) := by rw [← exp_nat_mul]; ring_nf
    have b2 : r ≤ exp (-(k / (p : ℝ)) + k ^ 2 / (2 * p ^ 2)) := by
      linarith [add_one_le_exp (-(k / (p : ℝ)) + k ^ 2 / (2 * p ^ 2))]
    have r0 : 0 ≤ r := by positivity
    set u := (k : ℝ) / (p - 1) + (-(k / (p : ℝ)) + k ^ 2 / (2 * p ^ 2))
    have hu : c ^ k * r ≤ exp u := by
      rw [exp_add]; exact mul_le_mul b1 b2 r0 (by positivity)
    have u0 : 0 ≤ u := by
      simp only [u]
      have : (k : ℝ) / p ≤ k / (p - 1) := div_le_div_of_nonneg_left k0 p1 (by linarith)
      have : 0 ≤ (k : ℝ) ^ 2 / (2 * p ^ 2) := by positivity
      linarith
    have ub : u ≤ 198 / (p : ℝ) ^ 2 := by
      simp only [u]
      have e : (k : ℝ) / (p - 1) - k / p = k / (p * (p - 1)) := by field_simp; ring
      have h1 : (k : ℝ) / (p * (p - 1)) ≤ 2 * k / p ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_nonneg (mul_nonneg k0 p0.le) (show (0 : ℝ) ≤ (p : ℝ) - 2 by linarith)
        nlinarith
      have h2 : (k : ℝ) ^ 2 / (2 * p ^ 2) ≤ 162 / p ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hk2 : (k : ℝ) ^ 2 ≤ 324 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hk2 (sq_nonneg (p : ℝ))]
      have h3 : 2 * (k : ℝ) / p ^ 2 ≤ 36 / p ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have : (198 : ℝ) / p ^ 2 = 36 / p ^ 2 + 162 / p ^ 2 := by ring
      linarith
    have u1 : u ≤ 1 := by
      have : (198 : ℝ) / p ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      linarith
    have := abs_exp_sub_one_le (x := u) (by rw [abs_of_nonneg u0]; exact u1)
    rw [abs_of_nonneg u0] at this
    have := (abs_le.mp this).2
    have : (396 : ℝ) / p ^ 2 ≤ 400 / p ^ 2 := by gcongr; norm_num
    have h2u : 2 * u ≤ 396 / (p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left ub (by norm_num : (0 : ℝ) ≤ 2)
      have e : 2 * (198 / (p : ℝ) ^ 2) = 396 / p ^ 2 := by ring
      linarith
    linarith

theorem Eloc_nonneg (S : Finset (Fin m)) : 0 ≤ Eloc A C S := by
  unfold Eloc
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun x _ => prod_nonneg fun i _ => ?_
  have : (0 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hp.out.pos)]; exact_mod_cast hp.out.one_lt.le
    have : 0 ≤ 1 - 1 / (p : ℝ) := by linarith
    positivity
  split_ifs <;> positivity

/-- `E_p(S) <= 2^|S|`. -/
theorem Eloc_le (S : Finset (Fin m)) : Eloc A C S ≤ 2 ^ S.card := by
  rw [Eloc_eq]
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have c2 : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by
      have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
      linarith) (by norm_num)]
    have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
    linarith
  have c0 : 0 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
    exact inv_nonneg.mpr (by linarith)
  have Nle : (Nfree A C S : ℝ) ≤ (p : ℝ) ^ n := by
    have : Nfree A C S ≤ Fintype.card (Fin n → ZMod p) := card_le_univ _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have pn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  rw [mul_div_assoc]
  calc (1 - 1 / (p : ℝ))⁻¹ ^ S.card * ((Nfree A C S : ℝ) / p ^ n)
      ≤ 2 ^ S.card * 1 := by
        apply mul_le_mul (pow_le_pow_left₀ c0 c2 _) _ (by positivity) (by positivity)
        rw [div_le_one pn]; exact Nle
    _ = 2 ^ S.card := mul_one _

end Review.LocalFactor
