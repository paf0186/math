/- Source: claude-young-review, Review/Almost/Holder1.lean. -/
import WithBV.Review.Almost.Holder1Bounds

/-!
# `Holder1` from Young's Lemma 5.2 (almost.tex Section 3)

After `holder1_reorg`, each `g` contributes `<< g^(-4/3)`: for small odd
`g` by `Acl_small` and `Bh_le`, for large `g` by `Acl_large` with a factor
`Delta (log Y)^2 Y^(-37/3000)` that tends to zero. Even `g` contribute
nothing. The sum of `g^(-4/3)` is bounded.
-/

open Finset Real Filter

namespace Review.Almost

open Review.Elementary

/-- Size facts in terms of `u = log Y = (log X)^(9/10)`. -/
theorem ev_h1 (Cst : ℝ) (hC : 0 ≤ Cst) : ∀ᶠ X : ℕ in atTop,
    15 ≤ Y X ∧ 2 * (Δ X : ℝ) ≤ Y X ^ (1 / 10 : ℝ) ∧
    Cst * Δ X * log (15 * Y X) ^ 2 ≤ Y X ^ (37 / 3000 : ℝ) := by
  set a : ℝ := 37 / 3000
  have t9 : Tendsto (fun X : ℕ => log (X : ℝ) ^ (9 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_logX
  set U0 : ℝ := max 48000 (1920 * (Cst + 1) / a ^ 5 + 1)
  filter_upwards [t9.eventually_ge_atTop U0, tendsto_logX.eventually_ge_atTop 1,
    ev_loglog_ge 0] with X hu hl hll
  set l := log (X : ℝ)
  set u := l ^ (9 / 10 : ℝ)
  have u48 : (48000 : ℝ) ≤ u := le_trans (le_max_left _ _) hu
  have uC : 1920 * (Cst + 1) / a ^ 5 + 1 ≤ u := le_trans (le_max_right _ _) hu
  have u1 : (1 : ℝ) ≤ u := by linarith
  have hY : Y X = exp u := rfl
  have lu : l = u ^ (10 / 9 : ℝ) := by
    simp only [u]; rw [← rpow_mul (by linarith)]; norm_num
  have l2 : l ≤ u ^ 2 := by
    rw [lu, show (u ^ 2 : ℝ) = u ^ (2 : ℝ) by norm_cast]
    exact rpow_le_rpow_of_exponent_le u1 (by norm_num)
  have Δb : (Δ X : ℝ) ≤ 4 * u ^ 2 := by
    have h1 : (Δ X : ℝ) ≤ 2 * (log l + 1) := Δ_le X hll
    have : log l ≤ l - 1 := log_le_sub_one_of_pos (by linarith)
    nlinarith
  have lY : log (15 * Y X) ≤ 2 * u := by
    rw [log_mul (by norm_num) (Y_pos X).ne', hY, log_exp]
    have : log (15 : ℝ) ≤ 3 := by
      rw [log_le_iff_le_exp (by norm_num)]
      have := add_one_le_exp (3 : ℝ)
      have h := exp_one_gt_d9
      have e3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [e3]; nlinarith [pow_le_pow_left₀ (by norm_num) h.le 3]
    linarith
  have lY0 : 0 ≤ log (15 * Y X) := log_nonneg (by rw [hY]; linarith [add_one_le_exp u])
  refine ⟨?_, ?_, ?_⟩
  · rw [hY]; have := pow_div_factorial_le_exp u (by linarith) 3
    norm_num [Nat.factorial] at this
    nlinarith
  · -- 2 Delta <= 8 u^2 <= exp(u/10)
    rw [hY, ← exp_mul]
    have e := pow_div_factorial_le_exp (u * (1 / 10)) (by positivity) 3
    norm_num [Nat.factorial] at e
    have : 8 * u ^ 2 ≤ u ^ 3 / 6000 := by
      rw [le_div_iff₀ (by norm_num), show u ^ 3 = u * u ^ 2 by ring]
      have : 0 ≤ u ^ 2 := by positivity
      nlinarith
    nlinarith
  · rw [hY, ← exp_mul]
    have a0 : 0 < a := by norm_num
    have e := pow_div_factorial_le_exp (u * a) (by positivity) 5
    have f : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [f, mul_pow] at e
    have a5 : 0 < a ^ 5 := by positivity
    have hu5 : 1920 * (Cst + 1) ≤ u * a ^ 5 := by
      have := (div_le_iff₀ a5).mp (show 1920 * (Cst + 1) / a ^ 5 ≤ u by linarith)
      linarith
    have u4 : 0 ≤ u ^ 4 := by positivity
    have key : Cst * (4 * u ^ 2) * (2 * u) ^ 2 ≤ u ^ 5 * a ^ 5 / 120 := by
      rw [le_div_iff₀ (by norm_num), show u ^ 5 * a ^ 5 = u ^ 4 * (u * a ^ 5) by ring]
      have := mul_le_mul_of_nonneg_left hu5 u4
      nlinarith
    have Δ0 : (0 : ℝ) ≤ Δ X := by positivity
    calc Cst * Δ X * log (15 * exp u) ^ 2 ≤ Cst * (4 * u ^ 2) * (2 * u) ^ 2 := by
          rw [← hY]
          gcongr
      _ ≤ _ := key.trans e

theorem rpow_small (g : ℝ) (hg : 0 < g) :
    g ^ (4 / 3 : ℝ) * g ^ (1 / 3 : ℝ) = g ^ (-(4 / 3) : ℝ) * g ^ 3 := by
  rw [← rpow_add hg, show (g ^ 3 : ℝ) = g ^ (3 : ℝ) by norm_cast, ← rpow_add hg]; norm_num

theorem rpow_large (g : ℝ) (hg : 0 < g) :
    g ^ (4 / 3 : ℝ) * g ^ (1 / 100 : ℝ) = g ^ (-(4 / 3) : ℝ) * g ^ (-(97 / 300) : ℝ) * g ^ 3 := by
  rw [← rpow_add hg, show (g ^ 3 : ℝ) = g ^ (3 : ℝ) by norm_cast, ← rpow_add hg, ← rpow_add hg]
  norm_num

/-- Small odd `g`: the normalized contribution is at most `Bs g^(-4/3)`. -/
theorem small_term {X g : ℕ} (hg : Odd g) {Ks Cg : ℝ} {e : ℕ} (hKs : 0 < Ks)
    (hA : ∀ c, Acl X g c ≤ Ks * Y X * G g ^ e / (Δ X * g))
    (hG : G g ^ (2 * e + 2) ≤ Cg * (g : ℝ) ^ (1 / 3 : ℝ)) :
    (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
      (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g) ≤
    3.6 * exp 24 * Ks ^ 2 * Cg * (g : ℝ) ^ (-(4 / 3) : ℝ) := by
  have Yp := Y_pos X
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have gp : (0 : ℝ) < g := by exact_mod_cast hg.pos
  set A0 := Ks * Y X * G g ^ e / (Δ X * g)
  have A00 : 0 ≤ A0 := by have := one_le_G g; positivity
  have sumA : ∑ c ∈ range (2 * Δ X), Acl X g c ^ 2 ≤ 2 * Δ X * A0 ^ 2 := by
    calc ∑ c ∈ range (2 * Δ X), Acl X g c ^ 2 ≤ ∑ _c ∈ range (2 * Δ X), A0 ^ 2 :=
          sum_le_sum fun c _ => pow_le_pow_left₀ (Acl_nonneg X g c) (hA c) 2
      _ = 2 * Δ X * A0 ^ 2 := by simp
  have hB := Bh_le X g hg
  have B0 : 0 ≤ Bh X g := by
    unfold Bh; exact sum_nonneg fun h _ => by split_ifs <;> positivity
  have g43 : 0 ≤ (g : ℝ) ^ (4 / 3 : ℝ) := by positivity
  have Cg0 : 0 ≤ Cg := by
    have := one_le_G g
    have h1 : (0 : ℝ) < G g ^ (2 * e + 2) := by positivity
    have : (0 : ℝ) < (g : ℝ) ^ (1 / 3 : ℝ) := by positivity
    nlinarith
  calc (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
        (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g)
      ≤ (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) * (2 * Δ X * A0 ^ 2) *
          (18 * exp 24 * G g ^ 2 * (0.1 * Y X / (Δ X * g)))) := by
        gcongr
    _ = 3.6 * exp 24 * Ks ^ 2 * G g ^ (2 * e + 2) * ((g : ℝ) ^ (4 / 3 : ℝ) / g ^ 3) := by
        simp only [A0]; field_simp; ring
    _ ≤ 3.6 * exp 24 * Ks ^ 2 * (Cg * (g : ℝ) ^ (1 / 3 : ℝ)) * ((g : ℝ) ^ (4 / 3 : ℝ) / g ^ 3) := by
        gcongr
    _ = 3.6 * exp 24 * Ks ^ 2 * Cg * (g : ℝ) ^ (-(4 / 3) : ℝ) := by
        have := rpow_small g gp
        field_simp
        rw [mul_assoc Cg, mul_comm ((g : ℝ) ^ (1 / 3 : ℝ)), this]; ring

/-- Large odd `g > Y^(1/10)`: the normalized contribution is at most
`Cst Delta log(15Y)^2 Y^(-37/3000) g^(-4/3)`. -/
theorem large_term {X g : ℕ} (hg : Odd g) {C2 : ℝ} (hC2 : 0 < C2)
    (hG : ∀ k : ℕ, 1 ≤ k → G k ^ 2 ≤ C2 * (k : ℝ) ^ (1 / 100 : ℝ)) (hY : 1 ≤ Y X)
    (hbig : Y X ^ (1 / 10 : ℝ) < g) :
    (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
      (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g) ≤
    (91 * (8 : ℝ) ^ (1 / 50 : ℝ) * exp 24 * C2 ^ 3) * Δ X * log (15 * Y X) ^ 2 *
      Y X ^ (-(37 / 3000) : ℝ) * (g : ℝ) ^ (-(4 / 3) : ℝ) := by
  have Yp := Y_pos X
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have gp : (0 : ℝ) < g := by exact_mod_cast hg.pos
  have hA := Acl_large X g hg.pos C2 (1 / 100) (by norm_num) hG hY
  have hB := Bh_le X g hg
  have Gg := hG g hg.pos
  have B0 : 0 ≤ Bh X g := by
    unfold Bh; exact sum_nonneg fun h _ => by split_ifs <;> positivity
  have l0 : 0 ≤ log (15 * Y X) := log_nonneg (by linarith)
  have gpow : (g : ℝ) ^ (-(97 / 300) : ℝ) ≤ Y X ^ (-(97 / 3000) : ℝ) := by
    have := rpow_le_rpow_of_nonpos (by positivity) hbig.le (show (-(97 / 300) : ℝ) ≤ 0 by norm_num)
    rwa [← rpow_mul Yp.le, show (1 / 10 : ℝ) * (-(97 / 300)) = -(97 / 3000) by norm_num] at this
  have Y8 : ((8 * Y X) ^ (1 / 100 : ℝ)) ^ 2 = (8 : ℝ) ^ (1 / 50 : ℝ) * Y X ^ (60 / 3000 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul (by positivity), mul_rpow (by norm_num) Yp.le]
    norm_num
  have Yc : Y X ^ (60 / 3000 : ℝ) * Y X ^ (-(97 / 3000) : ℝ) = Y X ^ (-(37 / 3000) : ℝ) := by
    rw [← rpow_add Yp]; norm_num
  set E8 := (8 * Y X) ^ (1 / 100 : ℝ)
  have E80 : 0 ≤ E8 := by positivity
  have p0 : 0 ≤ (g : ℝ) ^ (-(4 / 3) : ℝ) := by positivity
  have pY : 0 ≤ Y X ^ (60 / 3000 : ℝ) := by positivity
  have p8 : 0 ≤ (8 : ℝ) ^ (1 / 50 : ℝ) := by positivity
  calc (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
        (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g)
      ≤ (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
          (log (15 * Y X) * (C2 * E8) * (7.1 * Y X / g)) ^ 2 *
          (18 * exp 24 * (C2 * (g : ℝ) ^ (1 / 100 : ℝ)) * (0.1 * Y X / (Δ X * g)))) := by
        gcongr
        exact hB.trans (by gcongr)
    _ = 90.738 * exp 24 * C2 ^ 3 * Δ X * log (15 * Y X) ^ 2 * E8 ^ 2 *
          ((g : ℝ) ^ (4 / 3 : ℝ) * (g : ℝ) ^ (1 / 100 : ℝ) / g ^ 3) := by
        field_simp; ring
    _ = 90.738 * exp 24 * C2 ^ 3 * Δ X * log (15 * Y X) ^ 2 * ((8 : ℝ) ^ (1 / 50 : ℝ) *
          Y X ^ (60 / 3000 : ℝ)) * ((g : ℝ) ^ (-(4 / 3) : ℝ) * (g : ℝ) ^ (-(97 / 300) : ℝ)) := by
        rw [Y8, rpow_large g gp]; field_simp
    _ ≤ 91 * exp 24 * C2 ^ 3 * Δ X * log (15 * Y X) ^ 2 * ((8 : ℝ) ^ (1 / 50 : ℝ) *
          Y X ^ (60 / 3000 : ℝ)) * ((g : ℝ) ^ (-(4 / 3) : ℝ) * Y X ^ (-(97 / 3000) : ℝ)) := by
        gcongr
        norm_num
    _ = (91 * (8 : ℝ) ^ (1 / 50 : ℝ) * exp 24 * C2 ^ 3) * Δ X * log (15 * Y X) ^ 2 *
          Y X ^ (-(37 / 3000) : ℝ) * (g : ℝ) ^ (-(4 / 3) : ℝ) := by
        rw [← Yc]; ring

/-- almost.tex Section 3: the first Holder integral is bounded, from Young's Lemma 5.2. -/
theorem holder1 (y52 : Review.Published.YoungLemma52One) : Holder1 := by
  obtain ⟨Ks, hKs, e, hsmall⟩ := Acl_small y52
  obtain ⟨Cg, hCg, hGg⟩ := Review.GBounds.G_pow_le (2 * e + 2) (1 / 3) (by norm_num)
  obtain ⟨C2, hC2, hG2⟩ := Review.GBounds.G_pow_le 2 (1 / 100) (by norm_num)
  obtain ⟨Kt, hKt⟩ := Review.GBounds.sum_rpow_le
  set Bs := 3.6 * exp 24 * Ks ^ 2 * Cg
  set Cst := 91 * (8 : ℝ) ^ (1 / 50 : ℝ) * exp 24 * C2 ^ 3
  have Bs0 : 0 ≤ Bs := by positivity
  refine ⟨(Bs + 1) * (|Kt| + 1), by positivity, ?_⟩
  filter_upwards [ev_h1 Cst (by positivity)] with X ⟨hY15, h2Δ, hCst⟩
  have Yp := Y_pos X
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have c0 : 0 ≤ (Δ X : ℝ) ^ 2 / Y X ^ 3 := by positivity
  have per : ∀ g ∈ Icc 1 (2 * X + 1), (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
      (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g) ≤ (Bs + 1) * (g : ℝ) ^ (-(4 / 3) : ℝ) := by
    intro g hg
    have gpos : 0 < g := (mem_Icc.mp hg).1
    have gp : (0 : ℝ) < g := by exact_mod_cast gpos
    have rp : 0 ≤ (g : ℝ) ^ (-(4 / 3) : ℝ) := by positivity
    rcases Nat.even_or_odd g with ev | od
    · have : ∑ c ∈ range (2 * Δ X), Acl X g c ^ 2 = 0 :=
        sum_eq_zero fun c _ => by rw [Acl_even ev c]; ring
      rw [this, mul_zero, zero_mul, mul_zero]; positivity
    · by_cases sm : (g : ℝ) ≤ Y X ^ (1 / 10 : ℝ)
      · have hm : ((2 * Δ X * g : ℕ) : ℝ) ≤ Y X ^ (1 / 5 : ℝ) := by
          push_cast
          have : Y X ^ (1 / 5 : ℝ) = Y X ^ (1 / 10 : ℝ) * Y X ^ (1 / 10 : ℝ) := by
            rw [← rpow_add Yp]; norm_num
          rw [this]
          exact mul_le_mul h2Δ sm gp.le (by positivity)
        have hA : ∀ c, Acl X g c ≤ Ks * Y X * G g ^ e / (Δ X * g) := fun c =>
          hsmall X g c od hY15 hm
        refine (small_term od hKs hA (hGg g gpos)).trans ?_
        have hBs : Bs = 3.6 * exp 24 * Ks ^ 2 * Cg := rfl
        exact mul_le_mul_of_nonneg_right (by rw [← hBs]; linarith) rp
      · have big : Y X ^ (1 / 10 : ℝ) < g := lt_of_not_ge sm
        refine (large_term od hC2 hG2 (by linarith) big).trans ?_
        have : Cst * Δ X * log (15 * Y X) ^ 2 * Y X ^ (-(37 / 3000) : ℝ) ≤ 1 := by
          rw [rpow_neg Yp.le, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact hCst
        calc Cst * Δ X * log (15 * Y X) ^ 2 * Y X ^ (-(37 / 3000) : ℝ) * (g : ℝ) ^ (-(4 / 3) : ℝ)
            ≤ 1 * (g : ℝ) ^ (-(4 / 3) : ℝ) := mul_le_mul_of_nonneg_right this rp
          _ ≤ (Bs + 1) * (g : ℝ) ^ (-(4 / 3) : ℝ) := mul_le_mul_of_nonneg_right (by linarith) rp
  calc (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
        bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ)
      ≤ (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ g ∈ Icc 1 (2 * X + 1), (g : ℝ) ^ (4 / 3 : ℝ) *
          (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g :=
        mul_le_mul_of_nonneg_left (holder1_reorg X) c0
    _ = ∑ g ∈ Icc 1 (2 * X + 1), (Δ X : ℝ) ^ 2 / Y X ^ 3 * ((g : ℝ) ^ (4 / 3 : ℝ) *
          (∑ c ∈ range (2 * Δ X), Acl X g c ^ 2) * Bh X g) := by rw [mul_sum]
    _ ≤ ∑ g ∈ Icc 1 (2 * X + 1), (Bs + 1) * (g : ℝ) ^ (-(4 / 3) : ℝ) := sum_le_sum per
    _ = (Bs + 1) * ∑ g ∈ Icc 1 (2 * X + 1), (g : ℝ) ^ (-(4 / 3) : ℝ) := by rw [mul_sum]
    _ ≤ (Bs + 1) * (|Kt| + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith [hKt (Icc 1 (2 * X + 1)), le_abs_self Kt]

end Review.Almost
