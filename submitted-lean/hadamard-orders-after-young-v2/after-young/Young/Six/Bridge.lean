/- Source: claude-six-products, Six/Bridge.lean and Three/Bridge.lean. -/
import Young.Six.Section1

/-!
# Product representations from circle integrals

The exponential sum of `Young/Fourier.lean`, taken over the factor lists of
`A A'` with uniform weights, is `U`. Positivity gives the Fourier input
for either three or six products.
-/

open Real Finset MeasureTheory

namespace Young.Six
namespace Setup
variable (σ : Setup)

/-- The factor list `[F, p_1, ..., p_k]` of `A`. -/
noncomputable def toList (ω : ℕ × (Fin σ.k → ℕ)) : List ℕ := ω.1 :: List.ofFn ω.2

/-- The factor list of `A A'`. -/
noncomputable def pairList (p : (ℕ × (Fin σ.k → ℕ)) × (ℕ × (Fin σ.k → ℕ))) : List ℕ :=
  σ.toList p.1 ++ σ.toList p.2

theorem toList_length (ω : ℕ × (Fin σ.k → ℕ)) : (σ.toList ω).length = σ.k + 1 := by
  simp [toList]

theorem toList_prod (ω : ℕ × (Fin σ.k → ℕ)) : (σ.toList ω).prod = σ.A ω := by
  simp [toList, A, List.prod_ofFn]

theorem toList_injective : Function.Injective σ.toList := by
  intro a b hab
  simp only [toList, List.cons.injEq] at hab
  exact Prod.ext hab.1 (List.ofFn_injective hab.2)

theorem pairList_injective : Function.Injective σ.pairList := by
  intro a b hab
  obtain ⟨h1, h2⟩ := List.append_inj hab (by simp [toList_length])
  exact Prod.ext (σ.toList_injective h1) (σ.toList_injective h2)

theorem pairList_prod (p : (ℕ × (Fin σ.k → ℕ)) × (ℕ × (Fin σ.k → ℕ))) :
    (σ.pairList p).prod = σ.A p.1 * σ.A p.2 := by
  simp [pairList, List.prod_append, toList_prod]

/-- The factor lists of `A A'`. -/
noncomputable def S : Finset (List ℕ) := (σ.Ω ×ˢ σ.Ω).image σ.pairList

/-- Uniform weights. -/
noncomputable def w : List ℕ → ℂ := fun _ => 1 / (σ.Ω.card : ℂ) ^ 2

theorem fourier_eq (n : ℤ) (θ : ℝ) :
    AddCircle.fourier n (θ : Explicit.CircleOne) = e (n * θ) := by
  rw [AddCircle.fourier_coe_apply, e]
  congr 1
  push_cast
  ring

theorem expSum_eq (θ : ℝ) :
    Explicit.exponentialSum σ.S σ.w (θ : Explicit.CircleOne) = σ.U θ := by
  unfold Explicit.exponentialSum S U
  rw [sum_image (fun a _ b _ hab => σ.pairList_injective hab), sum_product, div_eq_mul_inv,
    sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun ω' _ => ?_
  rw [w, fourier_eq, pairList_prod]
  push_cast
  ring_nf

theorem integral_eq_pow (q n : ℕ) :
    (∫ x : Explicit.CircleOne, Explicit.exponentialSum σ.S σ.w x ^ q * AddCircle.fourier (-(n:ℤ)) x
      ∂AddCircle.haarAddCircle) = ∫ θ in (0:ℝ)..1, σ.U θ ^ q * e (-(n * θ)) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [σ.expSum_eq, fourier_eq]
  push_cast
  ring_nf

theorem integral_eq (n : ℕ) :
    (∫ x : Explicit.CircleOne, Explicit.exponentialSum σ.S σ.w x ^ 6 * AddCircle.fourier (-(n:ℤ)) x
      ∂AddCircle.haarAddCircle) = ∫ θ in (0:ℝ)..1, σ.U θ ^ 6 * e (-(n * θ)) :=
  σ.integral_eq_pow 6 n

theorem A_le (ω) (hω : ω ∈ σ.Ω) : (σ.A ω : ℝ) ≤ X σ.h σ.m := by
  have B := σ.basic
  obtain ⟨hF, hP⟩ := mem_product.1 hω
  have mem : ∀ i, ω.2 i ∈ σ.P := fun i => Fintype.mem_piFinset.mp hP i
  have bp := σ.b_pos
  have prod_le : ∏ i, (ω.2 i : ℝ) ≤ (σ.b : ℝ) ^ σ.k := by
    rw [← Fin.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun i _ => by exact_mod_cast σ.le _ (mem i))
  have hD : (σ.D0 : ℝ) * (σ.b : ℝ) ^ σ.k = X σ.h σ.m := by
    unfold D0; field_simp
  unfold A
  push_cast
  rw [← hD]
  exact mul_le_mul (B.F_mem _ hF).2 prod_le (by positivity) (by linarith [B.b_le_D0])

theorem pair_le (p) (hp : p ∈ σ.Ω ×ˢ σ.Ω) : σ.A p.1 * σ.A p.2 ≤ σ.m := by
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  have a1 := σ.A_le _ h1
  have a2 := σ.A_le _ h2
  have B := σ.basic
  have N2 : X σ.h σ.m ^ 2 ≤ σ.m := by
    rw [← B.N_eq, N]
    have hp := h_pos σ.h_cases
    have h2 : (2:ℝ) ≤ σ.h := by rcases σ.h_cases with h | h <;> rw [h] <;> norm_num
    rw [div_le_iff₀ hp]
    have : (0:ℝ) ≤ σ.m := by positivity
    nlinarith
  have : (σ.A p.1 * σ.A p.2 : ℝ) ≤ σ.m := by
    calc (σ.A p.1 * σ.A p.2 : ℝ) ≤ X σ.h σ.m * X σ.h σ.m :=
          mul_le_mul a1 a2 (by positivity) (X_pos σ.h_cases σ.large).le
      _ = X σ.h σ.m ^ 2 := by ring
      _ ≤ _ := N2
  exact_mod_cast this

/-- Every factor is below `2^(2r+2)`. -/
theorem factor_lt (ω) (hω : ω ∈ σ.Ω) (a : ℕ) (ha : a ∈ σ.toList ω) :
    0 < a ∧ a < 2 ^ (2 * σ.r' + 2) := by
  have B := σ.basic
  obtain ⟨hF, hP⟩ := mem_product.1 hω
  have bp := σ.b_pos
  have b2 : (σ.b : ℝ) ≤ 2 ^ (σ.r' + 1) := by
    have : (σ.b : ℝ) ≤ 2 * (P0 σ.h σ.m : ℝ) := by exact_mod_cast σ.b_le
    rw [P0_eq] at this; rw [pow_succ]; linarith
  simp only [toList, List.mem_cons, List.mem_ofFn] at ha
  rcases ha with rfl | ⟨i, rfl⟩
  · obtain ⟨lo, hi⟩ := B.F_mem _ hF
    have D := σ.D0_large
    constructor
    · have : (0:ℝ) < ω.1 := by linarith
      exact_mod_cast this
    · have : (ω.1 : ℝ) < 2 ^ (2 * σ.r' + 2) := by
        calc (ω.1 : ℝ) ≤ σ.D0 := hi
          _ < (σ.b : ℝ) ^ 2 := B.D0_lt
          _ ≤ (2 ^ (σ.r' + 1)) ^ 2 := by gcongr
          _ = 2 ^ (2 * σ.r' + 2) := by rw [← pow_mul]; ring_nf
      exact_mod_cast this
  · have mem : ω.2 i ∈ σ.P := Fintype.mem_piFinset.mp hP i
    constructor
    · exact (σ.prime _ mem).pos
    · have : (ω.2 i : ℝ) < 2 ^ (2 * σ.r' + 2) := by
        calc (ω.2 i : ℝ) ≤ σ.b := by exact_mod_cast σ.le _ mem
          _ ≤ 2 ^ (σ.r' + 1) := b2
          _ < 2 ^ (2 * σ.r' + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
      exact_mod_cast this

end Setup

/-- `2r + 2 ≤ bits j` in the range `bits j < s ≤ bits (j+1)`. -/
theorem r_bits {h m j : ℕ} (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1)
    (hi : m.log2 + 1 ≤ Explicit.bits (j + 1)) : 2 * r h m + 2 ≤ Explicit.bits j := by
  set s := m.log2 + 1
  set L := Explicit.bits j / 130
  have sL : (s : ℝ) ≤ 2 ^ L := by exact_mod_cast hi.trans (Explicit.next_bits j)
  have sp : (0:ℝ) < s := by positivity
  have logs : logb 2 (s : ℝ) ≤ L := by
    have := (Real.logb_le_logb (b := 2) (by norm_num) sp (by positivity)).mpr sL
    rwa [logb_two_pow] at this
  have tp : 0 < t h m := by linarith [t_gt' hh large]
  have th : t h m < s / 2 := by linarith [t_hi hh large]
  have logt : logb 2 (t h m) ≤ logb 2 (s : ℝ) - 1 := by
    have := (Real.logb_le_logb (b := 2) (by norm_num) tp (by positivity)).mpr th.le
    rw [Real.logb_div sp.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at this
    exact this
  have rh := r_hi' hh large
  have : (2 * r h m + 2 : ℝ) ≤ 128 * L := by linarith
  have : 2 * r h m + 2 ≤ 128 * L := by exact_mod_cast this
  have : 128 * L ≤ Explicit.bits j := by
    have := Nat.div_mul_le_self (Explicit.bits j) 130
    omega
  omega

theorem fourierPower_of_circlePos {q : ℕ} (hq : q = 3 ∨ q = 6)
    (H : ∀ σ : Setup, σ.h = q → σ.CirclePos) : Explicit.FourierPower q := by
  intro j n hn lo hi
  have large : 3900 < n.log2 + 1 := lt_of_le_of_lt (Explicit.min_bits j) lo
  obtain ⟨σ, eq, rfl⟩ := exists_setup q n hq large
  have hh := σ.h_cases
  have B := σ.basic
  have rb := r_bits hh large hi
  refine ⟨σ.k, t σ.h σ.m, σ.r', σ.S, σ.w, t_lo hh large, t_hi hh large, r_lo', B.kr_le,
    ?_, ?_⟩
  · intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hl
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    refine ⟨by simp [Setup.pairList, Setup.toList_length]; ring, ?_, ?_⟩
    · rw [σ.pairList_prod]; exact σ.pair_le p hp
    · intro a ha
      simp only [Setup.pairList, List.mem_append] at ha
      have key : 0 < a ∧ a < 2 ^ (2 * σ.r' + 2) := by
        rcases ha with ha | ha
        · exact σ.factor_lt _ h1 a ha
        · exact σ.factor_lt _ h2 a ha
      exact ⟨key.1, key.2.trans_le (Nat.pow_le_pow_right (by norm_num) rb)⟩
  · rw [σ.integral_eq_pow]
    have pos := H σ eq
    unfold Setup.CirclePos at pos
    rwa [eq] at pos

theorem fourierInput_of_circlePos (H : ∀ σ : Setup, σ.h = 6 → σ.CirclePos) :
    Explicit.FourierInput :=
  fourierPower_of_circlePos (Or.inr rfl) H

theorem six_of_circlePos (H : ∀ σ : Setup, σ.h = 6 → σ.CirclePos) : Explicit.SixProducts :=
  Explicit.six_of_fourier (fourierInput_of_circlePos H)

end Young.Six
