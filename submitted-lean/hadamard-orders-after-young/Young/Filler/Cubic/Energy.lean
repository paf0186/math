/- Source: claude-six-products, Young/Three/Energy.lean. -/
import Young.Filler.Cubic.Split
import Young.Filler.Minor
import Mathlib.Algebra.Order.Chebyshev

/-!
# three.tex (5): energy of the head `B`

`∫|f|^2` is the number of coincidences `β y = β y'` over `|Head|^2`.  A value
`n ≤ N` has at most `(2t/r)^l` ordered prime tuples dividing it, so by
Cauchy-Schwarz the coincidences are at most `(2t/r)^l |P|^l` times the
filler coincidences `#{F1 F2 = F3 F4}`.
-/

open Real Finset

namespace Young.Filler

/-- Parseval for a finite exponential sum with natural frequencies. -/
theorem integral_normSq_sum {Y : Type*} [Fintype Y] (v : Y → ℕ) :
    ∫ x in (0 : ℝ)..1, ‖∑ y, e (x * v y)‖ ^ 2 =
      ((univ.filter fun p : Y × Y => v p.1 = v p.2).card : ℝ) := by
  have hpt : ∀ x : ℝ, ‖∑ y, e (x * v y)‖ ^ 2 =
      RCLike.re (∑ y, ∑ y', e (x * (((v y : ℤ) - v y' : ℤ) : ℝ))) := by
    intro x
    have h1 : ‖∑ y, e (x * v y)‖ ^ 2 =
        ((∑ y, e (x * v y)) * (starRingEnd ℂ) (∑ y, e (x * v y))).re := by
      rw [Complex.mul_conj']; norm_cast
    rw [h1, map_sum, Finset.sum_mul_sum]
    simp only [Minor.conj_e]
    congr 1
    refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
    rw [← Minor.e_add]; congr 1; push_cast; ring
  simp_rw [hpt]
  rw [intervalIntegral.intervalIntegral_re (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp (disch := intro _ _; apply Continuous.intervalIntegrable; fun_prop) only
    [intervalIntegral.integral_finsetSum]
  simp only [Minor.integral_e]
  simp only [RCLike.re_to_complex, Complex.re_sum]
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl fun y _ => sum_congr rfl fun y' _ => ?_
  by_cases h : v y = v y'
  · simp [h]
  · have : (v y : ℤ) - v y' ≠ 0 := by
      intro h'; exact h (by exact_mod_cast sub_eq_zero.mp h')
    simp [h, this]

/-- Coincidences of a product `a(y) w(h)` with independent factors: at most `K |H|` times
the coincidences of `a`, if every value has at most `K` choices of `h` with `w h` dividing it. -/
theorem coinc_le {Y H : Type*} [Fintype Y] [Fintype H] [DecidableEq Y] [DecidableEq H]
    (a : Y → ℕ) (w : H → ℕ) (hw : ∀ h, 0 < w h) (K : ℕ)
    (hK : ∀ y h, (univ.filter fun h' => w h' ∣ a y * w h).card ≤ K) :
    ((univ.filter fun p : (Y × H) × (Y × H) => a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2).card : ℝ)
      ≤ K * Fintype.card H * (univ.filter fun p : Y × Y => a p.1 = a p.2).card := by
  set β : Y × H → ℕ := fun x => a x.1 * w x.2
  set V : Finset ℕ := univ.image β
  set c : ℕ → ℕ := fun n => (univ.filter fun x : Y × H => β x = n).card
  set ah : H → ℕ → ℕ := fun h n => (univ.filter fun y : Y => a y * w h = n).card
  -- coincidences as a sum of squares of fibre sizes
  have h1 : (univ.filter fun p : (Y × H) × (Y × H) => a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2).card
      = ∑ n ∈ V, c n * c n := by
    have e1 : (univ.filter fun p : (Y × H) × (Y × H) => a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2).card
        = ∑ x : Y × H, c (β x) := by
      rw [card_filter, ← univ_product_univ, sum_product]
      refine sum_congr rfl fun x _ => ?_
      rw [show c (β x) = ∑ x', if β x' = β x then 1 else 0 by simp only [c, card_filter]]
      refine sum_congr rfl fun x' _ => ?_
      exact if_congr eq_comm rfl rfl
    rw [e1, sum_comp]
    refine sum_congr rfl fun n _ => ?_
    simp [c, smul_eq_mul]
  -- fibre sizes split over `h`
  have h2 : ∀ n, c n = ∑ h, ah h n := by
    intro n
    simp only [c, ah, β]
    rw [card_filter, ← univ_product_univ, sum_product, sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [card_filter]
  have h3 : ∀ n ∈ V, ((c n : ℝ)) ^ 2 ≤ K * ∑ h, ((ah h n : ℕ) : ℝ) ^ 2 := by
    intro n hn
    obtain ⟨⟨y0, h0⟩, -, rfl⟩ := mem_image.mp hn
    set S := univ.filter fun h' => w h' ∣ a y0 * w h0
    have hsupp : ∀ h ∉ S, ah h (β (y0, h0)) = 0 := by
      intro h hh
      simp only [ah, card_eq_zero, filter_eq_empty_iff]
      intro y _ hy
      apply hh
      rw [mem_filter]
      exact ⟨mem_univ _, ⟨a y, by simp only [β] at hy; rw [← hy]; ring⟩⟩
    have hc : (c (β (y0, h0)) : ℝ) = ∑ h ∈ S, (ah h (β (y0, h0)) : ℝ) := by
      rw [h2, Nat.cast_sum]
      symm
      exact sum_subset (subset_univ S) (fun h _ hh => by simp [hsupp h hh])
    rw [hc]
    calc (∑ h ∈ S, (ah h (β (y0, h0)) : ℝ)) ^ 2 ≤ S.card * ∑ h ∈ S, (ah h (β (y0, h0)) : ℝ) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ K * ∑ h, ((ah h (β (y0, h0)) : ℕ) : ℝ) ^ 2 :=
          mul_le_mul (by exact_mod_cast hK y0 h0)
            (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
            (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  -- the squares of `ah` sum to the coincidences of `a`
  have h4 : ∀ h, ∑ n ∈ V, ((ah h n : ℕ) : ℝ) ^ 2 =
      ((univ.filter fun p : Y × Y => a p.1 = a p.2).card : ℝ) := by
    intro h
    have hwh := hw h
    have : ∑ n ∈ V, ah h n * ah h n = (univ.filter fun p : Y × Y => a p.1 = a p.2).card := by
      have e2 : (univ.filter fun p : Y × Y => a p.1 = a p.2) =
          (univ.filter fun p : Y × Y => a p.1 * w h = a p.2 * w h) := by
        ext p; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun e => by rw [e], fun e => Nat.eq_of_mul_eq_mul_right hwh e⟩
      rw [e2, card_eq_sum_card_fiberwise (f := fun p : Y × Y => a p.1 * w h) (t := V)]
      · refine sum_congr rfl fun n _ => ?_
        simp only [ah]
        rw [← card_product]
        congr 1
        ext p
        simp only [mem_filter, mem_univ, true_and, mem_product]
        constructor
        · rintro ⟨e1, e2⟩; exact ⟨e1.trans e2.symm, e1⟩
        · rintro ⟨e1, e2⟩; exact ⟨e2, e1.symm.trans e2⟩
      · intro p _
        exact mem_image.mpr ⟨(p.1, h), mem_univ _, rfl⟩
    rw [← this]; push_cast; simp only [sq]
  calc ((univ.filter fun p : (Y × H) × (Y × H) => a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2).card : ℝ)
      = ∑ n ∈ V, (c n : ℝ) ^ 2 := by rw [h1]; push_cast; simp only [sq]
    _ ≤ ∑ n ∈ V, K * ∑ h, ((ah h n : ℕ) : ℝ) ^ 2 := sum_le_sum h3
    _ = K * ∑ h, ∑ n ∈ V, ((ah h n : ℕ) : ℝ) ^ 2 := by rw [← mul_sum, sum_comm]
    _ = K * Fintype.card H * (univ.filter fun p : Y × Y => a p.1 = a p.2).card := by
        simp only [h4, sum_const, card_univ, nsmul_eq_mul]; ring

namespace Setup
variable (σ : Setup)

/-- `f(x) = E e(xB)` for the head with `l` primes. -/
noncomputable def fh (l : ℕ) (x : ℝ) : ℂ :=
  (∑ y : σ.Head l, e (x * σ.β y)) / (Fintype.card (σ.Head l) : ℂ)

theorem primes_dvd_card2 (hb : σ.Basic) {z : ℕ} (hz : 0 < z)
    (hzX : (z : ℝ) ≤ X σ.h σ.m ^ 2) :
    ((σ.P.filter (· ∣ z)).card : ℝ) * σ.r' ≤ 2 * t σ.h σ.m := by
  set S := σ.P.filter (· ∣ z)
  have hdvd : ∏ p ∈ S, p ∣ z := Finset.prod_primes_dvd z
    (fun p hp => (σ.prime p (mem_filter.1 hp).1).prime) (fun p hp => (mem_filter.1 hp).2)
  have hle : ∏ p ∈ S, p ≤ z := Nat.le_of_dvd hz hdvd
  have hlow : (P0 σ.h σ.m) ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← prod_const]
    exact prod_le_prod' fun p hp => (σ.gt p (mem_filter.1 hp).1).le
  have key : ((2 : ℝ) ^ ((S.card : ℝ) * σ.r')) ≤ 2 ^ (2 * t σ.h σ.m) := by
    calc (2 : ℝ) ^ ((S.card : ℝ) * σ.r') = ((P0 σ.h σ.m : ℕ) : ℝ) ^ S.card := by
          rw [P0_cast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            mul_comm]
      _ ≤ z := by exact_mod_cast hlow.trans hle
      _ ≤ X σ.h σ.m ^ 2 := hzX
      _ = 2 ^ (2 * t σ.h σ.m) := by
          rw [hb.X_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num; ring_nf
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 key

theorem head_value_le (hb : σ.Basic) {l : ℕ} (hl : l ≤ σ.k + σ.k) (y : σ.FF × σ.FF)
    (h : Fin l → σ.PP) :
    0 < (y.1 : ℕ) * y.2 * ∏ i, (h i : ℕ) ∧
      (((y.1 : ℕ) * y.2 * ∏ i, (h i : ℕ) : ℕ) : ℝ) ≤ X σ.h σ.m ^ 2 := by
  have hb1 : (1 : ℝ) ≤ σ.b := by exact_mod_cast atoms_b_pos hb
  have hF : ∀ f : σ.FF, (0 : ℝ) < (f : ℕ) ∧ ((f : ℕ) : ℝ) ≤ σ.D0 := fun f =>
    ⟨by exact_mod_cast σ.F_pos hb f.2, (hb.F_mem f f.2).2⟩
  have hp : ∀ p : σ.PP, 0 < (p : ℕ) ∧ ((p : ℕ) : ℝ) ≤ σ.b := fun p =>
    ⟨σ.P_pos p.2, by exact_mod_cast σ.le p p.2⟩
  refine ⟨Nat.mul_pos (Nat.mul_pos (by exact_mod_cast (hF y.1).1) (by exact_mod_cast (hF y.2).1))
    (prod_pos fun i _ => (hp (h i)).1), ?_⟩
  have hprod : ((∏ i, (h i : ℕ) : ℕ) : ℝ) ≤ (σ.b : ℝ) ^ l := by
    push_cast
    calc ∏ i, ((h i : ℕ) : ℝ) ≤ ∏ _i : Fin l, (σ.b : ℝ) :=
          prod_le_prod (fun i _ => by positivity) (fun i _ => (hp (h i)).2)
      _ = (σ.b : ℝ) ^ l := by simp
  rw [σ.X_eq_D0 hb]
  push_cast
  have hD0 := atoms_D0_pos hb
  calc ((y.1 : ℕ) : ℝ) * ((y.2 : ℕ) : ℝ) * ∏ i, ((h i : ℕ) : ℝ)
      ≤ σ.D0 * σ.D0 * (σ.b : ℝ) ^ l := by
        have := hprod; push_cast at this
        gcongr
        · exact (hF y.1).2
        · exact (hF y.2).2
    _ ≤ σ.D0 * σ.D0 * (σ.b : ℝ) ^ (σ.k + σ.k) := by
        gcongr
    _ = (σ.D0 * (σ.b : ℝ) ^ σ.k) ^ 2 := by ring

theorem headK (hb : σ.Basic) {l : ℕ} (hl : l ≤ σ.k + σ.k) (y : σ.FF × σ.FF)
    (h : Fin l → σ.PP) :
    (univ.filter fun h' : Fin l → σ.PP =>
        (∏ i, (h' i : ℕ)) ∣ (y.1 : ℕ) * y.2 * ∏ i, (h i : ℕ)).card ≤
      (⌊2 * t σ.h σ.m / σ.r'⌋₊) ^ l := by
  obtain ⟨hn0, hnX⟩ := σ.head_value_le hb hl y h
  set n := (y.1 : ℕ) * y.2 * ∏ i, (h i : ℕ)
  have hc : (σ.P.filter (· ∣ n)).card ≤ ⌊2 * t σ.h σ.m / σ.r'⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (σ.r_pos hb)]
    exact σ.primes_dvd_card2 hb hn0 hnX
  calc _ ≤ (univ.filter fun h' : Fin l → σ.PP => ∀ i, (h' i : ℕ) ∣ n).card := by
        refine card_le_card fun h' hh' => ?_
        rw [mem_filter] at hh' ⊢
        exact ⟨mem_univ _, fun i => (Finset.dvd_prod_of_mem _ (mem_univ i)).trans hh'.2⟩
    _ = (Fintype.piFinset fun _ : Fin l => univ.filter fun p : σ.PP => (p : ℕ) ∣ n).card := by
        congr 1; ext h'; simp [Fintype.mem_piFinset]
    _ = (univ.filter fun p : σ.PP => (p : ℕ) ∣ n).card ^ l := by
        rw [Fintype.card_piFinset]; simp
    _ ≤ (σ.P.filter (· ∣ n)).card ^ l := by
        apply Nat.pow_le_pow_left
        refine card_le_card_of_injOn (fun p => (p : ℕ)) (fun p hp => ?_) (fun p _ q _ e => ?_)
        · rw [mem_coe, mem_filter] at hp ⊢; exact ⟨p.2, hp.2⟩
        · exact Subtype.ext e
    _ ≤ _ := Nat.pow_le_pow_left hc l


/-- three.tex (5): `B_* ∫|f|^2 ≤ 162(1+ln D0)(808t^2/r)^l` with `B_* = D0^2 b^l`. -/
theorem energy5 (hb : σ.Basic) {l : ℕ} (hl : l ≤ σ.k + σ.k) :
    σ.D0 ^ 2 * (σ.b : ℝ) ^ l * ∫ x in (0 : ℝ)..1, ‖σ.fh l x‖ ^ 2 ≤
      162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by
  classical
  have hD0 := atoms_D0_pos hb
  have hD1 : 1000 ≤ σ.D0 := le_trans (le_trans (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
    (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 690))) (σ.D0_ge hb)
  have hr := σ.r_pos hb
  have ht : 0 < t σ.h σ.m := by linarith [hb.t_gt]
  set Hc : ℕ := Fintype.card (σ.Head l)
  have hFF : (Fintype.card σ.FF : ℝ) = σ.F.card := by simp [Fintype.card_coe]
  have hPP : (Fintype.card σ.PP : ℝ) = σ.P.card := by simp [Fintype.card_coe]
  have hFc : σ.D0 / 3 ≤ (Fintype.card σ.FF : ℝ) := hFF ▸ hb.F_card
  have hPc : (P0 σ.h σ.m : ℝ) / (202 * t σ.h σ.m) ≤ (Fintype.card σ.PP : ℝ) := hPP ▸ σ.card
  have hP0 : (0 : ℝ) < P0 σ.h σ.m := by rw [P0_cast]; positivity
  have hPpos : (0 : ℝ) < Fintype.card σ.PP := lt_of_lt_of_le (by positivity) hPc
  have hFpos : (0 : ℝ) < Fintype.card σ.FF := lt_of_lt_of_le (by positivity) hFc
  have hHc : (Hc : ℝ) = (Fintype.card σ.FF : ℝ) ^ 2 * (Fintype.card σ.PP : ℝ) ^ l := by
    simp [Hc, Fintype.card_prod, Fintype.card_pi, sq]
  -- Parseval
  have hint : ∫ x in (0 : ℝ)..1, ‖σ.fh l x‖ ^ 2 =
      ((univ.filter fun p : σ.Head l × σ.Head l => σ.β p.1 = σ.β p.2).card : ℝ) / (Hc : ℝ) ^ 2 := by
    have : ∀ x, ‖σ.fh l x‖ ^ 2 = ‖∑ y : σ.Head l, e (x * σ.β y)‖ ^ 2 / (Hc : ℝ) ^ 2 := by
      intro x; unfold fh; rw [norm_div, div_pow, Complex.norm_natCast]
    simp_rw [this]
    rw [intervalIntegral.integral_div, integral_normSq_sum]
  -- coincidences
  set a : σ.FF × σ.FF → ℕ := fun y => (y.1 : ℕ) * y.2
  set w : (Fin l → σ.PP) → ℕ := fun h => ∏ i, (h i : ℕ)
  set K : ℕ := (⌊2 * t σ.h σ.m / σ.r'⌋₊) ^ l
  have hco := coinc_le a w (fun h => prod_pos fun i _ => σ.P_pos (h i).2) K
    (fun y h => σ.headK hb hl y h)
  have hβ : (univ.filter fun p : σ.Head l × σ.Head l => σ.β p.1 = σ.β p.2) =
      (univ.filter fun p : ((σ.FF × σ.FF) × (Fin l → σ.PP)) × ((σ.FF × σ.FF) × (Fin l → σ.PP)) =>
        a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2) := rfl
  -- filler coincidences
  set M := ⌊σ.D0⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by norm_num; linarith)
  have hMD : (M : ℝ) ≤ σ.D0 := Nat.floor_le hD0.le
  have hqF : ((univ.filter fun p : (σ.FF × σ.FF) × (σ.FF × σ.FF) => a p.1 = a p.2).card : ℝ) ≤
      (Minor.quads M).card := by
    norm_cast
    refine card_le_card_of_injOn
      (fun p => (((p.1.1 : ℕ), (p.1.2 : ℕ)), ((p.2.1 : ℕ), (p.2.2 : ℕ)))) (fun p hp => ?_) ?_
    · have hin : ∀ f : σ.FF, (f : ℕ) ∈ Icc 1 M := fun f => by
        rw [Finset.mem_Icc]
        exact ⟨σ.F_pos hb f.2, Nat.le_floor (hb.F_mem f f.2).2⟩
      rw [mem_coe, mem_filter] at hp
      simp only [Minor.quads, mem_coe, mem_filter, mem_product]
      exact ⟨⟨⟨hin _, hin _⟩, hin _, hin _⟩, hp.2⟩
    · intro p _ q _ e
      simp only [Prod.mk.injEq] at e
      ext <;> simp [e.1.1, e.1.2, e.2.1, e.2.2]
  have hquads := Minor.card_quads_real M hM1
  have hlogM : Real.log M ≤ Real.log σ.D0 := Real.log_le_log (by positivity) hMD
  -- combine
  have hK : (K : ℝ) ≤ (2 * t σ.h σ.m / σ.r') ^ l := by
    simp only [K]; push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) l
  have hbP : (σ.b : ℝ) / Fintype.card σ.PP ≤ 404 * t σ.h σ.m := by
    rw [div_le_iff₀ hPpos]
    have hb2 : (σ.b : ℝ) ≤ 2 * P0 σ.h σ.m := by exact_mod_cast σ.b_le
    have : 2 * (P0 σ.h σ.m : ℝ) ≤ 404 * t σ.h σ.m * (Fintype.card σ.PP : ℝ) := by
      have := mul_le_mul_of_nonneg_left hPc (by positivity : (0 : ℝ) ≤ 404 * t σ.h σ.m)
      rw [show 404 * t σ.h σ.m * ((P0 σ.h σ.m : ℝ) / (202 * t σ.h σ.m)) = 2 * P0 σ.h σ.m by
        field_simp; ring] at this
      exact this
    linarith
  rw [hint, hβ]
  have hHpos : (0 : ℝ) < Hc := by rw [hHc]; positivity
  have hHc2 : (Hc : ℝ) ^ 2 = ((Fintype.card σ.FF : ℝ) ^ 2 * (Fintype.card σ.PP : ℝ) ^ l) ^ 2 := by
    rw [hHc]
  have hTail : (Fintype.card (Fin l → σ.PP) : ℝ) = (Fintype.card σ.PP : ℝ) ^ l := by
    simp [Fintype.card_pi]
  have alg : ∀ (D bb KK P F Mv Lv : ℝ), P ≠ 0 → F ≠ 0 →
      D ^ 2 * bb ^ l * (KK * P ^ l * (2 * Mv ^ 2 * Lv) / (F ^ 2 * P ^ l) ^ 2) =
        2 * ((D ^ 2 * Mv ^ 2) / F ^ 4) * Lv * (KK * (bb / P) ^ l) := by
    intro D bb KK P F Mv Lv hP hF
    rw [div_pow]; field_simp
  have hfill : (σ.D0 ^ 2 * (M : ℝ) ^ 2) / (Fintype.card σ.FF : ℝ) ^ 4 ≤ 81 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : σ.D0 ^ 2 * (M : ℝ) ^ 2 ≤ σ.D0 ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hMD 2; nlinarith
    have h2 : σ.D0 ^ 4 ≤ 81 * (Fintype.card σ.FF : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hFc 4
      rw [div_pow] at this; linarith
    linarith
  have hlog0 : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast hM1)]
  have hKb : (K : ℝ) * ((σ.b : ℝ) / Fintype.card σ.PP) ^ l ≤ (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by
    calc (K : ℝ) * ((σ.b : ℝ) / Fintype.card σ.PP) ^ l
        ≤ (2 * t σ.h σ.m / σ.r') ^ l * (404 * t σ.h σ.m) ^ l :=
          mul_le_mul hK (pow_le_pow_left₀ (by positivity) hbP l) (by positivity) (by positivity)
      _ = (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by
          rw [← mul_pow]; congr 1; field_simp; ring
  have hA := hco.trans (mul_le_mul_of_nonneg_left (hqF.trans hquads)
    (by positivity : (0 : ℝ) ≤ K * Fintype.card (Fin l → σ.PP)))
  calc σ.D0 ^ 2 * (σ.b : ℝ) ^ l * (((univ.filter fun p : ((σ.FF × σ.FF) × (Fin l → σ.PP)) ×
        ((σ.FF × σ.FF) × (Fin l → σ.PP)) => a p.1.1 * w p.1.2 = a p.2.1 * w p.2.2).card : ℝ) /
          (Hc : ℝ) ^ 2)
      ≤ σ.D0 ^ 2 * (σ.b : ℝ) ^ l * ((K * (Fintype.card σ.PP : ℝ) ^ l *
          (2 * (M : ℝ) ^ 2 * (1 + Real.log M))) /
            ((Fintype.card σ.FF : ℝ) ^ 2 * (Fintype.card σ.PP : ℝ) ^ l) ^ 2) := by
        rw [hHc2, ← hTail]
        gcongr
    _ = 2 * ((σ.D0 ^ 2 * (M : ℝ) ^ 2) / (Fintype.card σ.FF : ℝ) ^ 4) * (1 + Real.log M) *
          (K * ((σ.b : ℝ) / Fintype.card σ.PP) ^ l) := alg _ _ _ _ _ _ _ hPpos.ne' hFpos.ne'
    _ ≤ 2 * 81 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by
        have hlD : 0 ≤ 1 + Real.log σ.D0 := by linarith
        gcongr
    _ = 162 * (1 + Real.log σ.D0) * (808 * t σ.h σ.m ^ 2 / σ.r') ^ l := by ring

end Setup

end Young.Filler
