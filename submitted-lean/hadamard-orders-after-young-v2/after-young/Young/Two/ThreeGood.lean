/- Source: claude-six-products and codex-young-two, Young/Two/ThreeGood.lean. -/
import Young.Two.GoodCount
import Young.Two.Cubic
import Young.Filler.Bridge
import Young.Filler.Minor
import Young.Filler.DecayFinal
import Young.Filler.Main
import Young.Filler.Cubic.Bridge

/-!
# two.tex Section 5: three products of good factors for every input

For a predicate `G` with few failures, the setup of Section 1 with good primes and
good fillers satisfies `circlePos3G`, so every `n` is a sum of three products of
`G`-factors.
-/

open Real Finset
open Young.Explicit.GolayLevels
open scoped Classical

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

namespace Young.Filler

theorem r_ge_690 {h m : ℕ} (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) : 690 ≤ r h m :=
  r_ge' hh large

/-- The bad fillers of a setup with `F = Ffull.filter G`, relative to `Ffull`. -/
theorem Setup.bad_ratio (σ : Setup) (hb : σ.Basic) (G : ℕ → Prop) {Bp : ℕ} (few : FewW G Bp)
    (hB : 2 * σ.r' + 4 ≤ Bp) :
    ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) * (σ.r' : ℝ) ^ 11 ≤ 12 * (σ.Ffull.card : ℝ) := by
  have hD8 : (2 : ℝ) ^ 8 ≤ σ.D0 :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) (σ.D0_ge hb)
  have hD256 : (256 : ℝ) ≤ σ.D0 := by norm_num at hD8; exact hD8
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈σ.D0 / 2⌉₊ := ⟨_, rfl⟩
  have hA1 : σ.D0 / 2 ≤ A := hA ▸ Nat.le_ceil _
  have hA2 : (A : ℝ) < σ.D0 / 2 + 1 := hA ▸ Nat.ceil_lt_add_one (by linarith)
  have hA0 : 0 < A := by
    have : (0 : ℝ) < A := by linarith
    exact_mod_cast this
  have hb2 : (σ.b : ℝ) ≤ 2 ^ (σ.r' + 1) := by
    have : (σ.b : ℝ) ≤ 2 * P0 σ.h σ.m := by exact_mod_cast σ.b_le
    rw [σ.P0_cast] at this; rw [pow_succ]; linarith
  have hAup : A < 2 ^ (2 * σ.r' + 2) := by
    have : (A : ℝ) < 2 ^ (2 * σ.r' + 2) := by
      calc (A : ℝ) < σ.D0 / 2 + 1 := hA2
        _ ≤ σ.D0 := by linarith
        _ < (σ.b : ℝ) ^ 2 := hb.D0_lt
        _ ≤ (2 ^ (σ.r' + 1)) ^ 2 := by gcongr
        _ = 2 ^ (2 * σ.r' + 2) := by rw [← pow_mul]; ring_nf
    exact_mod_cast this
  have hlog : A.log2 < 2 * σ.r' + 2 := (Nat.log2_lt hA0.ne').mpr hAup
  have hAlo : 2 ^ (σ.r' - 1) ≤ A := by
    have hP : (2 : ℝ) ^ σ.r' ≤ σ.b := by
      rw [← σ.P0_cast]; exact_mod_cast hb.P0_lt_b.le
    have : (2 : ℝ) ^ (σ.r' - 1) ≤ A := by
      have e : (2 : ℝ) ^ σ.r' = 2 * 2 ^ (σ.r' - 1) := by
        rw [← pow_succ']; congr 1; have := hb.r_ge; omega
      linarith [hb.b_le_D0]
    exact_mod_cast this
  have hsr : σ.r' ≤ A.log2 + 1 := by
    have := (Nat.le_log2 hA0.ne').mpr hAlo
    omega
  have hf := filler_bad G few hD8 (by rw [← hA]; omega)
  rw [← σ.Ffull_eq, ← hA] at hf
  have hrs : (σ.r' : ℝ) ^ 11 ≤ ((A.log2 + 1 : ℕ) : ℝ) ^ 11 := by
    have : (σ.r' : ℝ) ≤ ((A.log2 + 1 : ℕ) : ℝ) := by exact_mod_cast hsr
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 11
  have h0 : (0 : ℝ) ≤ ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) := Nat.cast_nonneg _
  calc ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) * (σ.r' : ℝ) ^ 11
      ≤ ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) * ((A.log2 + 1 : ℕ) : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_left hrs h0
    _ ≤ 12 * (σ.Ffull.card : ℝ) := hf

/-- A good setup for three products. -/
theorem good_setup3 (G : ℕ → Prop) {Bp : ℕ} (few : FewW G Bp) (n : ℕ)
    (large : 3900 < n.log2 + 1) (hBp : 2 * r 3 n + 4 ≤ Bp) :
    ∃ σ : Setup, σ.h = 3 ∧ σ.m = n ∧ (∀ p ∈ σ.P, G p) ∧ σ.F = σ.Ffull.filter G ∧
      2 * (1 - ((σ.Ω.card : ℝ) / σ.Ωf.card) ^ 2) * (σ.r' : ℝ) ^ 6 ≤ 1 := by
  have hr := r_ge_690 (Or.inl rfl : (3 : ℕ) = 3 ∨ 3 = 6) large
  -- excluded primes
  have hp : (((Ioc (P0 3 n) (2 * P0 3 n)).filter (fun p => p.Prime ∧ ¬ G p)).card : ℝ) *
      ((r 3 n : ℝ) + 1) ≤ 0.01 * P0 3 n := by
    have h1 := prime_bad G few (r := r 3 n) (by omega) (by omega)
    have h1' : (((Ioc (P0 3 n) (2 * P0 3 n)).filter (fun p => p.Prime ∧ ¬ G p)).card : ℝ) *
        ((r 3 n : ℝ) + 1) ^ 11 ≤ 2 * (P0 3 n : ℝ) := by
      have h2 := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at h2
      have e : (P0 3 n : ℝ) = 2 ^ r 3 n := P0_eq
      rw [e, show (2 : ℝ) * 2 ^ r 3 n = 2 ^ (r 3 n + 1) by ring]
      exact h2
    have hr1 : (691 : ℝ) ≤ (r 3 n : ℝ) + 1 := by
      have : (690 : ℝ) ≤ r 3 n := by exact_mod_cast hr
      linarith
    have hc0 : (0 : ℝ) ≤ (((Ioc (P0 3 n) (2 * P0 3 n)).filter (fun p => p.Prime ∧ ¬ G p)).card : ℝ) :=
      Nat.cast_nonneg _
    generalize (((Ioc (P0 3 n) (2 * P0 3 n)).filter (fun p => p.Prime ∧ ¬ G p)).card : ℝ) = c
      at h1' hc0 ⊢
    generalize ((r 3 n : ℝ) + 1) = R at h1' hr1 ⊢
    have hP0 : (0 : ℝ) < P0 3 n := by unfold P0; positivity
    have h10 : (200 : ℝ) ≤ R ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr1 10)
    have e : c * R ^ 11 = (c * R) * R ^ 10 := by ring
    rw [e] at h1'
    by_contra hlt
    rw [not_le] at hlt
    have h3 : 0.01 * (P0 3 n : ℝ) * R ^ 10 < c * R * R ^ 10 :=
      mul_lt_mul_of_pos_right hlt (by positivity)
    have h4 : 0.01 * (P0 3 n : ℝ) * 200 ≤ 0.01 * (P0 3 n : ℝ) * R ^ 10 :=
      mul_le_mul_of_nonneg_left h10 (by positivity)
    linarith only [h1', h3, h4]
  -- excluded fillers
  have hf : ∀ b : ℕ, P0 3 n < b → b ≤ 2 * P0 3 n →
      (b : ℝ) ≤ X 3 n / (b : ℝ) ^ (⌊t 3 n / logb 2 b⌋₊ - 1) →
      X 3 n / (b : ℝ) ^ (⌊t 3 n / logb 2 b⌋₊ - 1) < (b : ℝ) ^ 2 →
      ((FullF 3 n b).filter fun f => ¬ G f).card * 16 ≤ (FullF 3 n b).card := by
    intro b hb1 hb2 hD1 hD2
    set D := X 3 n / (b : ℝ) ^ (⌊t 3 n / logb 2 b⌋₊ - 1)
    have hP : (2 : ℝ) ^ r 3 n < b := by rw [← P0_eq]; exact_mod_cast hb1
    have h690 : (2 : ℝ) ^ 8 ≤ 2 ^ r 3 n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hD8 : (2 : ℝ) ^ 8 ≤ D := by linarith
    have hD256 : (256 : ℝ) ≤ D := by norm_num at hD8; exact hD8
    obtain ⟨A, hA⟩ : ∃ A : ℕ, A = ⌈D / 2⌉₊ := ⟨_, rfl⟩
    have hA1 : D / 2 ≤ A := hA ▸ Nat.le_ceil _
    have hA0 : 0 < A := by
      have : (0 : ℝ) < A := by linarith
      exact_mod_cast this
    have hb2' : (b : ℝ) ≤ 2 ^ (r 3 n + 1) := by
      have : (b : ℝ) ≤ 2 * P0 3 n := by exact_mod_cast hb2
      rw [P0_eq] at this; rw [pow_succ]; linarith
    have hAup : A < 2 ^ (2 * r 3 n + 2) := by
      have hA2 : (A : ℝ) < D / 2 + 1 := hA ▸ Nat.ceil_lt_add_one (by linarith)
      have : (A : ℝ) < 2 ^ (2 * r 3 n + 2) := by
        calc (A : ℝ) < D / 2 + 1 := hA2
          _ ≤ D := by linarith
          _ < (b : ℝ) ^ 2 := hD2
          _ ≤ (2 ^ (r 3 n + 1)) ^ 2 := by gcongr
          _ = 2 ^ (2 * r 3 n + 2) := by rw [← pow_mul]; ring_nf
      exact_mod_cast this
    have hlog : A.log2 < 2 * r 3 n + 2 := (Nat.log2_lt hA0.ne').mpr hAup
    have hfb := filler_bad G few hD8 (by rw [← hA]; omega)
    rw [← hA] at hfb
    have hs2 : 2 ≤ A.log2 + 1 := by
      have : 2 ^ 2 ≤ A := by
        have : (2 : ℝ) ^ 2 ≤ A := by linarith
        exact_mod_cast this
      have := (Nat.le_log2 hA0.ne').mpr this
      omega
    have h11 : (2048 : ℝ) ≤ ((A.log2 + 1 : ℕ) : ℝ) ^ 11 := by
      have : (2 : ℝ) ≤ ((A.log2 + 1 : ℕ) : ℝ) := by exact_mod_cast hs2
      calc (2048 : ℝ) = 2 ^ 11 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 11
    have hc : (((Icc A ⌊D⌋₊).filter fun f => ¬ G f).card : ℝ) * 16 ≤ (Icc A ⌊D⌋₊).card := by
      have h0 : (0 : ℝ) ≤ ((Icc A ⌊D⌋₊).filter fun f => ¬ G f).card := Nat.cast_nonneg _
      have h5 := mul_le_mul_of_nonneg_left h11 h0
      have h6 : (0 : ℝ) ≤ (Icc A ⌊D⌋₊).card := Nat.cast_nonneg _
      linarith only [h5, hfb, h6]
    have hc' : ((Icc A ⌊D⌋₊).filter fun f => ¬ G f).card * 16 ≤ (Icc A ⌊D⌋₊).card := by
      exact_mod_cast hc
    rw [hA] at hc'
    exact hc'
  obtain ⟨σ, h3, hm, hP, hF⟩ := exists_setup_good 3 n (Or.inl rfl) large G G hp hf
  refine ⟨σ, h3, hm, hP, hF, ?_⟩
  -- `2(1 - α^2) r^6 ≤ 1`
  have hb := σ.basic
  have hB : 2 * σ.r' + 4 ≤ Bp := by
    have : σ.r' = r 3 n := by simp only [Setup.r', h3, hm]
    rw [this]; exact hBp
  have hbad := σ.bad_ratio hb G few hB
  have hPk : (0 : ℝ) < (σ.P.card : ℝ) ^ σ.k := by
    have := σ.card_P_pos hb; positivity
  have hFf : (0 : ℝ) < σ.Ffull.card := by
    have h1 := σ.Ffull_card
    have := σ.D0_large
    linarith
  have hsplit : (σ.F.card : ℝ) + ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) = σ.Ffull.card := by
    rw [hF]; exact_mod_cast card_filter_add_card_filter_not (s := σ.Ffull) (p := G)
  have hα : (σ.Ω.card : ℝ) / σ.Ωf.card = σ.F.card / σ.Ffull.card := by
    rw [σ.card_Ω, Setup.Ωf, card_product, Setup.Pi, Fintype.card_piFinset, prod_const,
      card_univ, Fintype.card_fin]
    push_cast
    field_simp
  rw [hα]
  set β := ((σ.Ffull.filter fun f => ¬ G f).card : ℝ) / σ.Ffull.card
  have hβ0 : 0 ≤ β := by positivity
  have hFr : (σ.F.card : ℝ) / σ.Ffull.card = 1 - β := by
    simp only [β]; field_simp; linarith
  rw [hFr]
  have hr690 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast hb.r_ge
  have hβr : β * (σ.r' : ℝ) ^ 11 ≤ 12 := by
    simp only [β]; rw [div_mul_eq_mul_div, div_le_iff₀ hFf]; linarith
  have h1 : 2 * (1 - (1 - β) ^ 2) ≤ 4 * β := by
    have e : 2 * (1 - (1 - β) ^ 2) = 4 * β - 2 * β ^ 2 := by ring
    rw [e]; linarith only [sq_nonneg β]
  have hr5 : (48 : ℝ) ≤ (σ.r' : ℝ) ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hr690 5)
  have hr6 : 0 ≤ (σ.r' : ℝ) ^ 6 := by positivity
  calc 2 * (1 - (1 - β) ^ 2) * (σ.r' : ℝ) ^ 6 ≤ 4 * β * (σ.r' : ℝ) ^ 6 :=
        mul_le_mul_of_nonneg_right h1 hr6
    _ ≤ 1 := by
        have e : 4 * β * (σ.r' : ℝ) ^ 6 * (σ.r' : ℝ) ^ 5 = 4 * (β * (σ.r' : ℝ) ^ 11) := by ring
        by_contra hlt
        rw [not_le] at hlt
        have h5 : (0 : ℝ) < (σ.r' : ℝ) ^ 5 := by positivity
        have h7 := mul_lt_mul_of_pos_right hlt h5
        linarith only [h7, e, hβr, hr5]

/-- The factors of a sample point are good. -/
theorem Setup.good_factor (σ : Setup) (G : ℕ → Prop) (hP : ∀ p ∈ σ.P, G p)
    (hF : σ.F = σ.Ffull.filter G) {ω : ℕ × (Fin σ.k → ℕ)} (hω : ω ∈ σ.Ω) {a : ℕ}
    (ha : a ∈ σ.toList ω) : G a := by
  obtain ⟨h1, h2⟩ := mem_product.1 hω
  simp only [Setup.toList, List.mem_cons, List.mem_ofFn] at ha
  rcases ha with rfl | ⟨i, rfl⟩
  · rw [hF] at h1; exact (mem_filter.1 h1).2
  · exact hP _ (Fintype.mem_piFinset.mp h2 i)

/-- two.tex Section 5: every input with `3900 < s ≤ Bc` bits is a sum of three products of
good factors, if `2r+4 ≤ Bp` throughout. -/
theorem threeProducts {Bp Bc : ℕ}
    (hsize : ∀ n : ℕ, 3900 < n.log2 + 1 → n.log2 + 1 ≤ Bc → 2 * r 3 n + 4 ≤ Bp) :
    ThreeProducts Bp Bc := by
  intro G few _ n _ big hbc
  obtain ⟨σ, h3, rfl, hP, hF, hgood⟩ := good_setup3 G few n big (hsize n big hbc)
  have hh := σ.h_cases
  have B := σ.basic
  have pos := σ.circlePos3G h3 B (σ.arcDecay B) (σ.offArc B (σ.atomBound B)) (σ.iDecay B) hgood
  unfold Setup.CirclePos at pos
  rw [h3] at pos
  obtain ⟨L, len, eq, mem⟩ := Explicit.fourier_support σ.S σ.w 3 (-(σ.m : ℤ)) (by
    intro hz
    rw [σ.integral_eq_pow 3 σ.m] at hz
    rw [hz, Complex.zero_re] at pos
    exact lt_irrefl _ pos)
  obtain ⟨L1, L2, L3, rfl⟩ := List.length_eq_three.mp len
  have hsum : L1.prod + L2.prod + L3.prod = σ.m := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at eq
    omega
  -- the length condition
  have hk : σ.k * 1380 < σ.m.log2 + 1 := by
    have h1 := B.kr_le
    have h2 : (690 : ℝ) ≤ σ.r' := by exact_mod_cast B.r_ge
    have h3' := t_hi hh σ.large
    have hk0 : (0 : ℝ) ≤ σ.k := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h2 hk0
    have : (σ.k : ℝ) * 1380 < ((σ.m.log2 + 1 : ℕ) : ℝ) := by linarith only [h1, h3', h4]
    exact_mod_cast this
  have hBp := hsize σ.m big hbc
  have hr : σ.r' = r 3 σ.m := by simp only [Setup.r', h3]
  -- each list
  have hlist : ∀ l ∈ [L1, L2, L3], l.length = 2 * σ.k + 2 ∧
      ∀ a ∈ l, 0 < a ∧ a < 2 ^ Bp ∧ G a := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem l hl)
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    refine ⟨by simp [Setup.pairList, Setup.toList_length]; ring, fun a ha => ?_⟩
    simp only [Setup.pairList, List.mem_append] at ha
    have key : 0 < a ∧ a < 2 ^ (2 * σ.r' + 2) ∧ G a := by
      rcases ha with ha | ha
      · exact ⟨(σ.factor_lt _ h1 a ha).1, (σ.factor_lt _ h1 a ha).2,
          σ.good_factor G hP hF h1 ha⟩
      · exact ⟨(σ.factor_lt _ h2 a ha).1, (σ.factor_lt _ h2 a ha).2,
          σ.good_factor G hP hF h2 ha⟩
    refine ⟨key.1, key.2.1.trans_le (Nat.pow_le_pow_right (by norm_num) ?_), key.2.2⟩
    rw [hr]; omega
  obtain ⟨l1, g1⟩ := hlist L1 (by simp)
  obtain ⟨l2, g2⟩ := hlist L2 (by simp)
  obtain ⟨l3, g3⟩ := hlist L3 (by simp)
  refine ⟨2 * σ.k + 2, L1, L2, L3, by omega, l1, l2, l3, by omega, hsum, fun a ha => ?_⟩
  simp only [List.mem_append] at ha
  rcases ha with (ha | ha) | ha
  · exact g1 a ha
  · exact g2 a ha
  · exact g3 a ha

/-- For three products of at most `2^E` bits, `2r + 4 ≤ 128 E + 6`. -/
theorem r_size {n E : ℕ} (big : 3900 < n.log2 + 1) (hE : n.log2 + 1 ≤ 2 ^ E) :
    2 * r 3 n + 4 ≤ 128 * E + 6 := by
  have hh : (3 : ℕ) = 3 ∨ 3 = 6 := Or.inl rfl
  have h1 := r_hi' hh big
  have h2 := t_hi hh big
  have h3 := t_gt' hh big
  have ht : t 3 n ≤ (2 : ℝ) ^ E := by
    have : ((n.log2 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ E := by exact_mod_cast hE
    linarith
  have hl : logb 2 (t 3 n) ≤ E := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) ht
    rwa [logb_two_pow] at this
  have : (r 3 n : ℝ) ≤ 64 * E + 1 := by linarith
  have : (2 * r 3 n + 4 : ℝ) ≤ 128 * E + 6 := by linarith
  exact_mod_cast this

/-- two.tex Section 5 at the top level: `ThreeProducts (2^32000) cap`. -/
theorem threeProducts_cap : ThreeProducts (2 ^ 32000) Explicit.Balanced.cap := by
  refine threeProducts fun n big hbc => ?_
  have hc : Explicit.Balanced.cap = 2 ^ (2 ^ Explicit.Balanced.topIndex) := rfl
  rw [hc] at hbc
  have h := r_size big hbc
  rw [Explicit.Balanced.topIndex_eq] at h
  have e : (2 : ℕ) ^ 32000 = 2 ^ 10 * 2 ^ 31990 := by rw [← pow_add]
  have hY : 1 ≤ (2 : ℕ) ^ 31990 := Nat.one_le_two_pow
  rw [e]
  generalize (2 : ℕ) ^ 31990 = Y at h hY ⊢
  omega

end Young.Filler
