/- Source: claude-young-review, Review/Almost/DiagBound.lean. -/
import WithBV.Review.Almost.Diagonal

/-!
# The diagonal is `o(X M^2)` (almost.tex Section 3)

The diagonal has `O(XY)` terms of size `O_z((log X)^8)`, while
`X M^2 = X Y^2 / Delta^4`, and `Y = exp((log X)^(9/10))` beats every power
of `log X`.
-/

open Finset Real Filter

namespace Review.Almost

theorem Δ_le (X : ℕ) (h : 0 ≤ log (log (X : ℝ))) : (Δ X : ℝ) ≤ 2 * (log (log (X : ℝ)) + 1) := by
  unfold Δ
  set m := ⌈log (log (X : ℝ))⌉₊
  have hm : (m : ℝ) ≤ log (log (X : ℝ)) + 1 := (Nat.ceil_lt_add_one h).le
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · have lt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h1
    have pos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) h1
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [hd] at lt ⊢
    simp only [Nat.pred_succ] at lt
    have : 2 ^ d.succ ≤ 2 * m := by rw [pow_succ]; omega
    have : ((2 ^ d.succ : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast this
    calc ((2 ^ d.succ : ℕ) : ℝ) ≤ 2 * m := this
      _ ≤ _ := by linarith
  · rw [Nat.clog_of_right_le_one h1]; norm_num; linarith

/-- An upper bound `c_z` for the Cramer weight. -/
noncomputable def cz (z : ℕ) : ℝ := ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

theorem Cz_le (z m : ℕ) : Cz z m ≤ cz z := by
  unfold Cz cz
  apply Finset.prod_le_prod
  · intro p hp; split_ifs
    · rfl
    · have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact this
      positivity
  · intro p hp; split_ifs
    · have : (1 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; exact this
      positivity
    · rfl

theorem cz_nonneg (z : ℕ) : 0 ≤ cz z := (Cz_nonneg z 0).trans (Cz_le z 0)

theorem lam_le_of {m K : ℕ} (h : m ≤ K) : lam m ≤ log K := by
  unfold lam; split_ifs with hp
  · exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast h)
  · exact log_natCast_nonneg K

theorem card_window (a w : ℝ) (ha : 0 ≤ a) (hw : 0 ≤ w) (s : Finset ℕ)
    (hs : ∀ n ∈ s, a ≤ n ∧ (n : ℝ) ≤ a + w) : (s.card : ℝ) ≤ w + 1 := by
  have sub : s ⊆ Icc ⌈a⌉₊ ⌊a + w⌋₊ := by
    intro n hn
    obtain ⟨h1, h2⟩ := hs n hn
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have c := card_le_card sub
  rw [Nat.card_Icc] at c
  have f1 := Nat.floor_le (by linarith : 0 ≤ a + w)
  have f2 := Nat.le_ceil a
  rcases le_or_gt ⌈a⌉₊ (⌊a + w⌋₊ + 1) with h | h
  · have : (s.card : ℝ) ≤ ((⌊a + w⌋₊ + 1 - ⌈a⌉₊ : ℕ) : ℝ) := by exact_mod_cast c
    rw [Nat.cast_sub h] at this; push_cast at this; linarith
  · have : s.card = 0 := by omega
    rw [this]; push_cast; linarith

theorem card_Lset (X : ℕ) : ((Lset X).card : ℝ) ≤ 0.1 * Y X + 1 := by
  classical
  have Yp := Y_pos X
  apply card_window (7 * Y X) (0.1 * Y X) (by positivity) (by positivity)
  intro n hn
  obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hn
  exact ⟨h1, by linarith⟩

theorem card_vset (X L : ℕ) : ((vset X L).card : ℝ) ≤ 0.1 * Y X + 1 := by
  classical
  have Yp := Y_pos X
  apply card_window (2.5 * Y X) (0.1 * Y X) (by positivity) (by positivity)
  intro n hn
  obtain ⟨-, h1, h2, -⟩ := mem_filter.mp hn
  exact ⟨h1, by linarith⟩

theorem card_qset (X : ℕ) : ((qset X).card : ℝ) ≤ Q X / 3 + 1 := by
  classical
  have Q0 : 0 ≤ Q X / 3 := by unfold Q; have := Y_pos X; positivity
  have := card_window 0 (Q X / 3) le_rfl Q0 (qset X) (by
    intro n hn
    obtain ⟨-, -, h2, -⟩ := mem_filter.mp hn
    exact ⟨by positivity, by linarith⟩)
  linarith

/-- The diagonal sum, bounded by sizes. -/
theorem diag_le (z X : ℕ) (hX : 1 ≤ X) :
    ∑ L ∈ Lset X, bL L ^ 2 * (∑ q ∈ qset X, lam q ^ 2) * (∑ v ∈ vset X L, Dz z L v ^ 2) ≤
      (0.1 * Y X + 1) * log (4 * X) ^ 2 * ((Q X / 3 + 1) * log (4 * X) ^ 2) *
        ((0.1 * Y X + 1) * (log (4 * X) ^ 2 + cz z ^ 2) ^ 2) := by
  classical
  set ℓ := log (4 * (X : ℝ))
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have ℓ0 : 0 ≤ ℓ := log_nonneg (by linarith)
  have lam1 : ∀ m : ℕ, m ≤ 4 * X → lam m ≤ ℓ := by
    intro m hm
    have := lam_le_of hm
    push_cast at this
    exact this
  have lamb : ∀ m : ℕ, m ≤ 4 * X → lam m ^ 2 ≤ ℓ ^ 2 :=
    fun m hm => pow_le_pow_left₀ (lam_nonneg m) (lam1 m hm) 2
  have qsum : ∑ q ∈ qset X, lam q ^ 2 ≤ (Q X / 3 + 1) * ℓ ^ 2 := by
    calc ∑ q ∈ qset X, lam q ^ 2 ≤ ∑ _q ∈ qset X, ℓ ^ 2 := sum_le_sum fun q hq => lamb q (by
          have := mem_range.mp (mem_filter.mp hq).1; omega)
      _ = (qset X).card * ℓ ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_qset X) (sq_nonneg _)
  have Dbound : ∀ L ∈ Lset X, ∀ v ∈ vset X L, Dz z L v ^ 2 ≤ (ℓ ^ 2 + cz z ^ 2) ^ 2 := by
    intro L hL v hv
    have hL2 := mem_range.mp (mem_filter.mp hL).1
    have hv2 := mem_range.mp (mem_filter.mp hv).1
    have b1 : |B L v| ≤ ℓ ^ 2 := by
      unfold B
      rw [abs_of_nonneg (mul_nonneg (lam_nonneg _) (lam_nonneg _)), sq]
      exact mul_le_mul (lam1 _ (by omega)) (lam1 _ (by omega)) (lam_nonneg _) ℓ0
    have b2 : |Bz z L v| ≤ cz z ^ 2 := by
      unfold Bz
      rw [abs_of_nonneg (mul_nonneg (Cz_nonneg _ _) (Cz_nonneg _ _)), sq]
      exact mul_le_mul (Cz_le _ _) (Cz_le _ _) (Cz_nonneg _ _) (cz_nonneg z)
    have : |Dz z L v| ≤ ℓ ^ 2 + cz z ^ 2 := by
      unfold Dz; exact (abs_sub _ _).trans (add_le_add b1 b2)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have vsum : ∀ L ∈ Lset X, ∑ v ∈ vset X L, Dz z L v ^ 2 ≤
      (0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2 := by
    intro L hL
    calc ∑ v ∈ vset X L, Dz z L v ^ 2 ≤ ∑ _v ∈ vset X L, (ℓ ^ 2 + cz z ^ 2) ^ 2 :=
          sum_le_sum fun v hv => Dbound L hL v hv
      _ = (vset X L).card * (ℓ ^ 2 + cz z ^ 2) ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (card_vset X L) (sq_nonneg _)
  have Qn : 0 ≤ (Q X / 3 + 1) * ℓ ^ 2 := by
    have : 0 ≤ Q X := by unfold Q; have := Y_pos X; positivity
    positivity
  calc ∑ L ∈ Lset X, bL L ^ 2 * (∑ q ∈ qset X, lam q ^ 2) * (∑ v ∈ vset X L, Dz z L v ^ 2)
      ≤ ∑ _L ∈ Lset X, ℓ ^ 2 * ((Q X / 3 + 1) * ℓ ^ 2) *
          ((0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2) := by
        apply sum_le_sum
        intro L hL
        have hL2 := mem_range.mp (mem_filter.mp hL).1
        have bb : bL L ^ 2 ≤ ℓ ^ 2 := lamb _ (by omega)
        have qs0 : 0 ≤ ∑ q ∈ qset X, lam q ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        have vs0 : 0 ≤ ∑ v ∈ vset X L, Dz z L v ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        gcongr
        exact vsum L hL
    _ = (Lset X).card * (ℓ ^ 2 * ((Q X / 3 + 1) * ℓ ^ 2) *
          ((0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2)) := by simp
    _ ≤ _ := by
        have : 0 ≤ ℓ ^ 2 * ((Q X / 3 + 1) * ℓ ^ 2) *
            ((0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2) := by
          have := Y_pos X; positivity
        calc _ ≤ (0.1 * Y X + 1) * (ℓ ^ 2 * ((Q X / 3 + 1) * ℓ ^ 2) *
              ((0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2)) :=
              mul_le_mul_of_nonneg_right (card_Lset X) this
          _ = _ := by ring

/-- The diagonal is `o(X M^2)` for each fixed `z`. -/
theorem diag_small (z : ℕ) (η : ℝ) (hη : 0 < η) : ∀ᶠ X : ℕ in atTop,
    ∑ L ∈ Lset X, bL L ^ 2 * (∑ q ∈ qset X, lam q ^ 2) * (∑ v ∈ vset X L, Dz z L v ^ 2) ≤
      η * X * M X ^ 2 := by
  set K : ℝ := 10486 * (Nat.factorial 15 : ℝ) / η
  have t15 : Filter.Tendsto (fun X : ℕ => log (X : ℝ) ^ (1.5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_logX
  filter_upwards [eventually_ge_atTop 4, ev_Y_sq, ev_loglog_ge 0,
    t15.eventually_ge_atTop K, tendsto_logX.eventually_ge_atTop (log 4 + cz z),
    tendsto_logX.eventually_ge_atTop ((10 : ℝ) ^ (10 : ℝ))] with X hX4 hY hll hK hcz hbig
  refine (diag_le z X (by omega)).trans ?_
  set l := log (X : ℝ)
  set ℓ := log (4 * (X : ℝ))
  have Xp : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have l0 : 0 < l := log_pos (by linarith)
  have ℓl : ℓ = log 4 + l := log_mul (by norm_num) (by positivity)
  have l4 : log 4 ≤ l := log_le_log (by norm_num) Xp
  have ℓ2 : ℓ ≤ 2 * l := by linarith
  have ℓ0 : 0 ≤ ℓ := by linarith [log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have czℓ : cz z ≤ ℓ := by
    have := log_nonneg (show (1 : ℝ) ≤ 4 by norm_num); linarith
  have Yp := Y_pos X
  -- Y >= 10
  have Y10 : 10 ≤ Y X := by
    have t4 : (4 : ℝ) ≤ l ^ (9 / 10 : ℝ) := by
      have h := rpow_le_rpow (by norm_num) hbig (by norm_num : (0 : ℝ) ≤ 9 / 10)
      rw [← rpow_mul (by norm_num)] at h
      have : (4 : ℝ) ≤ (10 : ℝ) ^ ((10 : ℝ) * (9 / 10)) := by norm_num
      linarith
    set t := l ^ (9 / 10 : ℝ)
    have e := pow_div_factorial_le_exp t (by linarith) 3
    have f : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [f] at e
    have : (64 : ℝ) ≤ t ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) t4 3; norm_num at this; linarith
    show 10 ≤ exp t
    linarith
  have XY : Q X / 3 + 1 ≤ X / Y X := by
    unfold Q
    have : 3 ≤ (X : ℝ) / Y X := by
      rw [le_div_iff₀ Yp]; nlinarith
    linarith
  have hM : M X ^ 2 = Y X ^ 2 / (Δ X : ℝ) ^ 4 := by unfold M; ring
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have Δb : (Δ X : ℝ) ≤ 2 * ℓ := by
    have h1 : (Δ X : ℝ) ≤ 2 * (log l + 1) := Δ_le X hll
    have : log l ≤ l - 1 := log_le_sub_one_of_pos l0
    have := log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  -- Y >= l^13.5 / 15!
  have Ybig : 10486 * l ^ 12 ≤ η * Y X := by
    have t : (l ^ (9 / 10 : ℝ)) ^ 15 = l ^ 12 * l ^ (1.5 : ℝ) := by
      rw [← rpow_natCast, ← rpow_mul l0.le, ← rpow_natCast (x := l) 12, ← rpow_add l0]; norm_num
    have := pow_div_factorial_le_exp (l ^ (9 / 10 : ℝ)) (rpow_nonneg l0.le _) 15
    rw [t] at this
    have hK' : K ≤ l ^ (1.5 : ℝ) := hK
    have f0 : (0 : ℝ) < Nat.factorial 15 := by positivity
    have l12 : 0 ≤ l ^ 12 := by positivity
    have : 10486 * l ^ 12 * (Nat.factorial 15 : ℝ) ≤ η * (l ^ 12 * l ^ (1.5 : ℝ)) := by
      have : 10486 * (Nat.factorial 15 : ℝ) ≤ η * l ^ (1.5 : ℝ) := by
        rw [div_le_iff₀ hη] at hK'; linarith
      nlinarith
    have hYe : Y X = exp (l ^ (9 / 10 : ℝ)) := rfl
    rw [hYe]
    rw [div_le_iff₀ f0] at *
    nlinarith
  rw [hM]
  rw [show η * X * (Y X ^ 2 / (Δ X : ℝ) ^ 4) = X * Y X * (η * Y X) / (Δ X : ℝ) ^ 4 by ring]
  rw [le_div_iff₀ (by positivity)]
  have Q0 : 0 ≤ Q X / 3 + 1 := by unfold Q; positivity
  have a1 : 0.1 * Y X + 1 ≤ 0.2 * Y X := by linarith
  have a2 : (ℓ ^ 2 + cz z ^ 2) ^ 2 ≤ 4 * ℓ ^ 4 := by
    have : cz z ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (cz_nonneg z) czℓ 2
    nlinarith
  have Δ4 : (Δ X : ℝ) ^ 4 ≤ 16 * ℓ ^ 4 := by
    have := pow_le_pow_left₀ Δp.le Δb 4; nlinarith
  have ℓ12 : ℓ ^ 12 ≤ 4096 * l ^ 12 := by
    have := pow_le_pow_left₀ ℓ0 ℓ2 12; nlinarith
  calc (0.1 * Y X + 1) * ℓ ^ 2 * ((Q X / 3 + 1) * ℓ ^ 2) *
          ((0.1 * Y X + 1) * (ℓ ^ 2 + cz z ^ 2) ^ 2) * (Δ X : ℝ) ^ 4
      ≤ (0.2 * Y X) * ℓ ^ 2 * ((X / Y X) * ℓ ^ 2) * ((0.2 * Y X) * (4 * ℓ ^ 4)) *
          (16 * ℓ ^ 4) := by gcongr
    _ = 2.56 * X * Y X * ℓ ^ 12 := by field_simp; ring
    _ ≤ 2.56 * X * Y X * (4096 * l ^ 12) := by gcongr
    _ ≤ X * Y X * (η * Y X) := by
        have h0 : (0 : ℝ) ≤ X * Y X := by positivity
        have h1 := mul_le_mul_of_nonneg_left Ybig h0
        have h2 : 0 ≤ X * Y X * l ^ 12 := by positivity
        nlinarith

end Review.Almost
