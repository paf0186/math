/- Source: claude-review-primes, Young/PrimesSieve.lean. -/
import WithBV.PrimesInputs
import Young.WS.Adapt

/-!
# Young's Lemma 5.1 from the elementary sieve

`YoungLemma51` (PrimesInputs) follows from `Young.Sieve.class_pair`
(claude-review-base, ~/young-work/review-base/lean/Young/WS/Count.lean),
which rests on the elementary CRT sieve `Young.Sieve.elementary_sieve`.
-/

open Finset
namespace Young.PrimesReview

theorem G_eq_sieve (z : ℤ) : G z = Young.Sieve.G z.natAbs := rfl

theorem log_five_ge : 2 * Real.log 2 ≤ Real.log 5 := by
  calc 2 * Real.log 2 = Real.log ((2:ℝ)^2) := by rw [Real.log_pow]; norm_num
    _ ≤ Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)

theorem youngLemma51 : YoungLemma51 := by
  refine ⟨1500000, fun M s a₁ b₁ a₂ b₂ M2 h1 h2 hD => ?_⟩
  set T := (Ico s (s+M)).filter fun n =>
    (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
    (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂
  have Mr : (2:ℝ) ≤ M := by exact_mod_cast M2
  have lM : 0 < Real.log M := Real.log_pos (by linarith)
  have G1 : 1 ≤ G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)) := Young.Sieve.one_le_G _
  have cardM : (T.card : ℝ) ≤ M := by
    have : T.card ≤ M := (card_filter_le _ _).trans (by simp)
    exact_mod_cast this
  set n := ⌊(M:ℝ)^(1/100:ℝ)⌋₊
  have r0 : 0 ≤ (M:ℝ)^(1/100:ℝ) := by positivity
  have nle : (n:ℝ) ≤ (M:ℝ)^(1/100:ℝ) := Nat.floor_le r0
  have lrp : Real.log ((M:ℝ)^(1/100:ℝ)) = Real.log M / 100 := by
    rw [Real.log_rpow (by linarith)]; ring
  have l2 := Real.log_two_lt_d9
  have l2' := Real.log_two_gt_d9
  by_cases n5 : 5 ≤ n
  · -- the sieve
    have big : (5:ℝ) ≤ (M:ℝ)^(1/100:ℝ) := le_trans (by exact_mod_cast n5) nle
    have lbig : Real.log 5 ≤ Real.log M / 100 := by
      rw [← lrp]; exact Real.log_le_log (by norm_num) big
    have l5 := log_five_ge
    have half : (M:ℝ)^(1/100:ℝ) / 2 ≤ n := by
      have := Nat.lt_floor_add_one ((M:ℝ)^(1/100:ℝ)); linarith
    have ln : Real.log M / 200 ≤ Real.log n := by
      have h := Real.log_le_log (by positivity) half
      rw [Real.log_div (by positivity) (by norm_num), lrp] at h
      linarith
    have room : n^32 ≤ (M-1)/1 + 1 := by
      have : (n:ℝ)^32 ≤ M := by
        calc (n:ℝ)^32 ≤ ((M:ℝ)^(1/100:ℝ))^32 := pow_le_pow_left₀ (by positivity) nle 32
          _ = (M:ℝ)^((1/100:ℝ)*32) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
          _ ≤ (M:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = M := Real.rpow_one _
      have : n^32 ≤ M := by exact_mod_cast this
      omega
    have hD' : ((a₂:ℤ)*b₁ - a₁*b₂) ≠ 0 := by
      intro h; apply hD; linarith
    have b := Young.Sieve.class_pair (n := n) (l := 1) (X := s) (R := M-1) (a₁ := a₁) (a₂ := a₂)
      (f₁ := fun x => a₁*x+b₁) (f₂ := fun x => a₂*x+b₂) (D := (a₂:ℤ)*b₁ - a₁*b₂)
      n5 one_pos h1 h2 hD' (fun x t _ => by ring) (fun x t _ => by ring)
      (fun x _ => by push_cast; ring) room T
      (fun x hx => by
        have := mem_Ico.mp (mem_filter.mp hx).1; constructor <;> omega)
      (fun x _ y _ => Nat.modEq_one)
      (fun x hx => by
        obtain ⟨_, p1, g1, p2, g2⟩ := mem_filter.mp hx
        refine ⟨p1, ?_, p2, ?_⟩
        · have : (n:ℝ) < ((a₁*x+b₁ : ℕ):ℝ) := by push_cast; linarith
          exact_mod_cast this
        · have : (n:ℝ) < ((a₂*x+b₂ : ℕ):ℝ) := by push_cast; linarith
          exact_mod_cast this)
    have eG : Young.Sieve.G (a₁*1*(a₂*1)*(1*((a₂:ℤ)*b₁ - a₁*b₂).natAbs)) =
        G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)) := by
      rw [G_eq_sieve]; congr 1
      rw [Int.natAbs_mul, Int.natAbs_mul]
      simp only [mul_one, one_mul, Int.natAbs_natCast]
      congr 1
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [eG] at b
    have eM : (((M-1)/1 + 1 : ℕ):ℝ) = M := by
      have : (M-1)/1 + 1 = M := by omega
      rw [this]
    rw [eM] at b
    -- (log n / 3)^2 ≥ (log M)^2 / 360000
    have lnp : 0 ≤ Real.log M / 200 := by positivity
    have sq : (Real.log M)^2 / 360000 ≤ (Real.log n / 3)^2 := by
      have := pow_le_pow_left₀ lnp ln 2
      nlinarith
    have Gp : 0 ≤ G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)) := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have T0 : (0:ℝ) ≤ T.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_left sq T0]
  · -- small M: the trivial bound
    have lt : (M:ℝ)^(1/100:ℝ) < 5 := by
      have := Nat.lt_floor_add_one ((M:ℝ)^(1/100:ℝ))
      have : (n:ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
      linarith
    have lsmall : Real.log M < 200 := by
      have h := Real.log_lt_log (by positivity) lt
      rw [lrp] at h
      have : Real.log 5 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        have := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]; nlinarith
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : (T.card : ℝ) * Real.log M ^ 2 ≤ M * 200^2 := by
      have := pow_le_pow_left₀ lM.le lsmall.le 2
      have T0 : (0:ℝ) ≤ T.card := by positivity
      nlinarith [mul_le_mul cardM this (by positivity) (by positivity)]
    nlinarith

theorem natAbs_sub_eq_dist (x z : ℕ) : ((x:ℤ) - z).natAbs = Young.Sieve.dist' x z := by
  unfold Young.Sieve.dist'
  omega

theorem card_class_le {S : Finset ℕ} {m c R : ℕ} (hm : 0 < m)
    (h : ∀ x ∈ S, x ≤ R ∧ x ≡ c [MOD m]) : (S.card:ℝ) ≤ (R:ℝ)/m + 1 := by
  have inj : Set.InjOn (fun x => x / m) S := by
    intro x hx y hy e
    simp only at e
    have cx := (h x hx).2; have cy := (h y hy).2
    have := Nat.div_add_mod x m; have := Nat.div_add_mod y m
    have : x % m = y % m := cx.trans cy.symm
    rw [← Nat.div_add_mod x m, ← Nat.div_add_mod y m, e, this]
  have sub : S.image (fun x => x / m) ⊆ range (R/m + 1) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (h x hx).1))
  have c := (card_le_card sub)
  rw [card_image_of_injOn inj, card_range] at c
  calc (S.card:ℝ) ≤ ((R/m + 1 : ℕ):ℝ) := by exact_mod_cast c
    _ ≤ _ := by push_cast; gcongr; exact Nat.cast_div_le

/-- Growth facts for Lemma 5.2. -/
theorem l52_eventually {C c₀ C₁ : ℝ} (hC : 0 < C) (hc₀ : 0 < c₀) :
    ∀ᶠ Y : ℝ in Filter.atTop,
      1 ≤ Y ∧ (5:ℝ) ≤ Y^(1/100:ℝ) ∧ Y^(1/100:ℝ) < c₀*Y ∧ 2*Y^(82/100:ℝ) + 1 ≤ C*Y ∧
      200*Real.log 2 ≤ Real.log Y ∧
      2*(|C₁|+1)*(C+1)^2 * Y^(95/100:ℝ) * Real.log Y ≤ Y ∧
      Y^(1/5:ℝ) * Real.log Y ≤ Y ∧ 2*Y^(1/2:ℝ) ≤ Y := by
  have t := fun (a : ℝ) (ha : 0 < a) => tendsto_rpow_atTop ha
  have lo := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/40 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (1:ℝ),
    (t (1/100) (by norm_num)).eventually_ge_atTop 5,
    (t (99/100) (by norm_num)).eventually_gt_atTop (1/c₀),
    (t (18/100) (by norm_num)).eventually_ge_atTop (3/C),
    Real.tendsto_log_atTop.eventually_ge_atTop (200*Real.log 2),
    (t (1/40) (by norm_num)).eventually_ge_atTop (2*(|C₁|+1)*(C+1)^2),
    (t (1/2) (by norm_num)).eventually_ge_atTop 2, lo]
    with Y Y1 h1 h2 h3 h4 h5 h6 h7
  have Y0 : 0 < Y := by linarith
  have rp : ∀ a b : ℝ, Y^a * Y^b = Y^(a+b) := fun a b => (Real.rpow_add Y0 a b).symm
  have one : ∀ a : ℝ, 0 ≤ a → 1 ≤ Y^a := fun a ha => Real.one_le_rpow Y1 ha
  have l0 : 0 ≤ Real.log Y := Real.log_nonneg Y1
  rw [Real.norm_of_nonneg l0, Real.norm_of_nonneg (by positivity), one_mul] at h7
  refine ⟨Y1, h1, ?_, ?_, h4, ?_, ?_, ?_⟩
  · have : c₀ * Y^(99/100:ℝ) > 1 := by rwa [gt_iff_lt, ← div_lt_iff₀' hc₀]
    have e := rp (1/100) (99/100); norm_num at e
    have p := Real.rpow_pos_of_pos Y0 (1/100:ℝ)
    calc Y^(1/100:ℝ) = Y^(1/100:ℝ) * 1 := by ring
      _ < Y^(1/100:ℝ) * (c₀ * Y^(99/100:ℝ)) := by gcongr
      _ = c₀ * (Y^(1/100:ℝ) * Y^(99/100:ℝ)) := by ring
      _ = c₀ * Y := by rw [rp]; norm_num
  · have : 3 ≤ C * Y^(18/100:ℝ) := by rwa [← div_le_iff₀' hC]
    have e := rp (82/100) (18/100); norm_num at e
    have o := one (82/100) (by norm_num)
    have p := Real.rpow_pos_of_pos Y0 (82/100:ℝ)
    calc 2*Y^(82/100:ℝ) + 1 ≤ 3*Y^(82/100:ℝ) := by linarith
      _ ≤ (C * Y^(18/100:ℝ)) * Y^(82/100:ℝ) := by gcongr
      _ = C * (Y^(82/100:ℝ) * Y^(18/100:ℝ)) := by ring
      _ = C * Y := by rw [rp]; norm_num
  · have e := rp (95/100) (1/40); have e2 := rp (95/100 + 1/40) (1/40)
    norm_num at e e2
    have p := Real.rpow_pos_of_pos Y0 (95/100:ℝ)
    calc 2*(|C₁|+1)*(C+1)^2 * Y^(95/100:ℝ) * Real.log Y
        ≤ Y^(1/40:ℝ) * Y^(95/100:ℝ) * Y^(1/40:ℝ) := by gcongr
      _ = Y := by rw [rp, rp]; norm_num
  · have e := rp (1/5) (1/40); norm_num at e
    have : Y^(9/40:ℝ) ≤ Y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le Y1 (by norm_num)
    rw [Real.rpow_one] at this
    calc Y^(1/5:ℝ) * Real.log Y ≤ Y^(1/5:ℝ) * Y^(1/40:ℝ) := by gcongr
      _ = Y^(9/40:ℝ) := by rw [rp]; norm_num
      _ ≤ Y := this
  · have e := rp (1/2) (1/2); norm_num at e
    calc 2*Y^(1/2:ℝ) ≤ Y^(1/2:ℝ) * Y^(1/2:ℝ) := by gcongr
      _ = Y := by rw [rp]; norm_num

set_option maxHeartbeats 2000000 in
theorem youngLemma52 : YoungLemma52 := by
  intro C c₀ hC hc₀
  obtain ⟨C₁, k, hC₁, ws⟩ := Young.Sieve.weighted_sum 1
  set K : ℝ := 2 + 4800*C₁*(C+1) + 4800*(C+1)
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (l52_eventually (C₁ := C₁) hC hc₀)
  refine ⟨K, k+3, Y₀, fun Y m c a b z hY hm hmY ha hz => ?_⟩
  obtain ⟨Y1, f1, f2, f3, f4, f5, f6, f7⟩ := hY₀ Y hY
  have Y0 : 0 < Y := by linarith
  have lY : 0 < Real.log Y := by have := Real.log_two_gt_d9; linarith
  have mr : (1:ℝ) ≤ m := by exact_mod_cast hm
  set S := (Icc 0 ⌊C*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧ c₀*Y ≤ a*x+b
  set R := ⌊C*Y⌋₊
  set n := ⌊Y^(1/100:ℝ)⌋₊
  set E := ⌈Y^(3/10:ℝ)⌉₊
  have r0 : 0 ≤ Y^(1/100:ℝ) := by positivity
  have nle : (n:ℝ) ≤ Y^(1/100:ℝ) := Nat.floor_le r0
  have n5 : 5 ≤ n := Nat.le_floor (by exact_mod_cast f1)
  have lrp : Real.log (Y^(1/100:ℝ)) = Real.log Y / 100 := by
    rw [Real.log_rpow Y0]; ring
  have half : Y^(1/100:ℝ) / 2 ≤ n := by
    have := Nat.lt_floor_add_one (Y^(1/100:ℝ))
    have : (5:ℝ) ≤ n := by exact_mod_cast n5
    linarith
  have ln : Real.log Y / 200 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity) half
    rw [Real.log_div (by positivity) (by norm_num), lrp] at h
    linarith
  have lnp : 0 < Real.log n := lt_of_lt_of_le (by positivity) ln
  -- sizes
  have Rle : (R:ℝ) ≤ C*Y := Nat.floor_le (by positivity)
  have Rge : C*Y - 1 ≤ R := by have := Nat.lt_floor_add_one (C*Y); linarith
  have E1 : (1:ℝ) ≤ Y^(3/10:ℝ) := Real.one_le_rpow Y1 (by norm_num)
  have Ege : Y^(3/10:ℝ) ≤ E := Nat.le_ceil _
  have Ele : (E:ℝ) ≤ 2*Y^(3/10:ℝ) := by have := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ Y^(3/10:ℝ)); linarith
  have Epos : 0 < E := by have : (0:ℝ) < E := by linarith
                          exact_mod_cast this
  have rp : ∀ a b : ℝ, Y^a * Y^b = Y^(a+b) := fun a b => (Real.rpow_add Y0 a b).symm
  have mE : (m:ℝ) * E ≤ Y := by
    have : (m:ℝ) * E ≤ Y^(1/5:ℝ) * (2*Y^(3/10:ℝ)) := by gcongr
    have e : Y^(1/5:ℝ) * (2*Y^(3/10:ℝ)) = 2*Y^(1/2:ℝ) := by
      rw [mul_left_comm, rp]; norm_num
    linarith
  have room : n^32*(m*E) ≤ R := by
    have n32 : (n:ℝ)^32 ≤ Y^(32/100:ℝ) := by
      calc (n:ℝ)^32 ≤ (Y^(1/100:ℝ))^32 := pow_le_pow_left₀ (by positivity) nle 32
        _ = Y^(32/100:ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul Y0.le]; norm_num
    have : (n:ℝ)^32*(m*E) ≤ 2*Y^(82/100:ℝ) := by
      calc (n:ℝ)^32*(m*E) ≤ Y^(32/100:ℝ) * (Y^(1/5:ℝ) * (2*Y^(3/10:ℝ))) := by gcongr
        _ = 2*(Y^(32/100:ℝ) * (Y^(1/5:ℝ) * Y^(3/10:ℝ))) := by ring
        _ = 2*Y^(82/100:ℝ) := by rw [rp, rp]; norm_num
    have : ((n^32*(m*E) : ℕ):ℝ) ≤ R := by push_cast; linarith
    exact_mod_cast this
  have Rpos : 0 < R := by
    have : (0:ℝ) < R := by have := Real.one_le_rpow Y1 (show (0:ℝ) ≤ 82/100 by norm_num); linarith
    exact_mod_cast this
  -- per-class counts (single_counts) for weighted_sum
  have counts := Young.Sieve.single_counts (n := n) (M := m) (E := E) (X := 0) (R := R) (a := a)
    (z := z) (f := fun x => a*x+b) n5 hm ha (fun x t _ => by ring) room S
    (fun x hx => ⟨Nat.zero_le _, by simpa using (mem_Icc.mp (mem_filter.mp hx).1).2⟩)
    (fun x hx y hy => ((mem_filter.mp hx).2.1).trans ((mem_filter.mp hy).2.1).symm)
    (fun x hx => by
      obtain ⟨_, _, pr, ge⟩ := mem_filter.mp hx
      refine ⟨pr, ?_⟩
      have : (n:ℝ) < ((a*x+b : ℕ):ℝ) := by push_cast at ge ⊢; linarith
      exact_mod_cast this)
  set Q : ℝ := 12 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log n
  have Ga := Young.Sieve.one_le_G a
  have Gm := Young.Sieve.one_le_G m
  have Q0 : 0 ≤ Q := by positivity
  have cardS : (S.card:ℝ) ≤ (R:ℝ)/m + 1 := card_class_le (c := c) hm (fun x hx =>
    ⟨(mem_Icc.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2.1⟩)
  have dist : ∀ x ∈ S, Young.Sieve.dist' x z ≤ R := by
    intro x hx
    have xR := (mem_Icc.mp (mem_filter.mp hx).1).2
    have zR : z ≤ R := Nat.le_floor hz
    unfold Young.Sieve.dist'; omega
  have W := ws S z m E R R Q hm Epos Q0 dist Rpos cardS counts
  simp only [pow_one] at W
  -- the common scale B g
  set B : ℝ := Y / (m * Real.log Y)
  set g : ℝ := Young.Sieve.G a * Young.Sieve.G m ^ (k+3)
  have B0 : 0 < B := by positivity
  have g1 : 1 ≤ g := by
    have : 1 ≤ Young.Sieve.G m ^ (k+3) := one_le_pow₀ Gm
    nlinarith
  have B1 : 1 ≤ B := by
    rw [le_div_iff₀ (by positivity), one_mul]
    calc (m:ℝ) * Real.log Y ≤ Y^(1/5:ℝ) * Real.log Y := by gcongr
      _ ≤ Y := f6
  have Qle : Q ≤ 2400 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log Y := by
    simp only [Q]
    rw [div_le_div_iff₀ lnp lY]
    have : 0 ≤ 12 * Young.Sieve.G a * Young.Sieve.G m ^ 3 := by positivity
    nlinarith
  have Gk3 : Young.Sieve.G m ^ 3 ≤ Young.Sieve.G m ^ (k+3) := pow_le_pow_right₀ Gm (by omega)
  have gg : Young.Sieve.G a * Young.Sieve.G m ^ 3 ≤ g :=
    mul_le_mul_of_nonneg_left Gk3 (by linarith)
  have Gk : Young.Sieve.G m ^ k * Young.Sieve.G m ^ 3 = Young.Sieve.G m ^ (k+3) := by
    rw [← pow_add, add_comm]
  have RmY : (R:ℝ)/m ≤ C * (Y/m) := by
    rw [div_le_iff₀ (by linarith)]; rw [mul_div_assoc', div_mul_cancel₀ _ (by linarith)]; exact Rle
  have Ym : (E:ℝ) ≤ Y/m := by rw [le_div_iff₀ (by linarith)]; linarith
  have t1 : Q * ((R:ℝ)/m * Young.Sieve.G m ^ k) ≤ 2400 * C * B * g := by
    have : Q * ((R:ℝ)/m * Young.Sieve.G m ^ k) ≤
        2400 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log Y * (C * (Y/m) * Young.Sieve.G m ^ k) := by
      gcongr
    refine this.trans (le_of_eq ?_)
    simp only [B, g]; rw [← Gk]; field_simp
  have t2 : Q * (E:ℝ) ≤ 2400 * B * g := by
    have : Q * (E:ℝ) ≤ 2400 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log Y * (Y/m) := by
      gcongr
    refine this.trans ?_
    have e : 2400 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log Y * (Y/m) =
        2400 * B * (Young.Sieve.G a * Young.Sieve.G m ^ 3) := by simp only [B]; field_simp
    rw [e]; gcongr
  have t3 : C₁ * ((R:ℝ)/m + 1) * (R:ℝ)^(1/4:ℝ) / E ≤ B := by
    have Rm1 : (R:ℝ)/m + 1 ≤ (C+1)*(Y/m) := by
      have : (1:ℝ) ≤ Y/m := by rw [le_div_iff₀ (by linarith), one_mul]
                               have := Real.rpow_le_rpow_of_exponent_le Y1 (show (1/5:ℝ) ≤ 1 by norm_num)
                               rw [Real.rpow_one] at this; linarith
      linarith
    have R4 : (R:ℝ)^(1/4:ℝ) ≤ (C+1) * Y^(1/4:ℝ) := by
      calc (R:ℝ)^(1/4:ℝ) ≤ ((C+1)*Y)^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
        _ = (C+1)^(1/4:ℝ) * Y^(1/4:ℝ) := Real.mul_rpow (by positivity) Y0.le
        _ ≤ (C+1) * Y^(1/4:ℝ) := by
            gcongr
            calc (C+1)^(1/4:ℝ) ≤ (C+1)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = C+1 := Real.rpow_one _
    have Epos' : (0:ℝ) < E := by linarith
    rw [div_le_iff₀ Epos']
    calc C₁ * ((R:ℝ)/m + 1) * (R:ℝ)^(1/4:ℝ)
        ≤ C₁ * ((C+1)*(Y/m)) * ((C+1) * Y^(1/4:ℝ)) := by gcongr
      _ = C₁*(C+1)^2 * (Y * Y^(1/4:ℝ)) / m := by ring
      _ ≤ B * Y^(3/10:ℝ) := by
          simp only [B]
          rw [div_le_iff₀ (by linarith)]
          have e1 : Y * Y^(1/4:ℝ) = Y^(95/100:ℝ) * Y^(3/10:ℝ) := by
            rw [rp, show Y * Y^(1/4:ℝ) = Y^(1:ℝ) * Y^(1/4:ℝ) by rw [Real.rpow_one], rp]; norm_num
          rw [e1]
          have key : C₁*(C+1)^2 * Y^(95/100:ℝ) ≤ Y / Real.log Y := by
            rw [le_div_iff₀ lY]
            have : C₁ ≤ 2*(|C₁|+1) := by linarith [le_abs_self C₁, abs_nonneg C₁]
            have p : 0 ≤ (C+1)^2 * Y^(95/100:ℝ) * Real.log Y := by positivity
            nlinarith
          have p3 : 0 ≤ Y^(3/10:ℝ) := by positivity
          calc C₁*(C+1)^2 * (Y^(95/100:ℝ) * Y^(3/10:ℝ)) = (C₁*(C+1)^2 * Y^(95/100:ℝ)) * Y^(3/10:ℝ) := by ring
            _ ≤ (Y / Real.log Y) * Y^(3/10:ℝ) := by gcongr
            _ = Y / (m * Real.log Y) * Y^(3/10:ℝ) * m := by field_simp
      _ ≤ B * E := by gcongr
  have total : 1 + C₁ * Q * ((R:ℝ)/m * Young.Sieve.G m ^ k + E) +
      C₁ * ((R:ℝ)/m + 1) * (R:ℝ)^(1/4:ℝ) / E ≤ K * B * g := by
    have a1 : C₁ * Q * ((R:ℝ)/m * Young.Sieve.G m ^ k + E) ≤ C₁ * (2400 * C * B * g + 2400 * B * g) := by
      rw [mul_assoc, mul_add]; gcongr
    have bg : B ≤ B * g := by nlinarith
    have : 1 ≤ B * g := le_trans B1 bg
    have Kc : (2 + 2400*C₁*(C+1)) * (B*g) ≤ K * (B*g) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simp only [K]; nlinarith
    nlinarith
  have Gconv : ∀ x : ℕ, G ((x:ℤ) - z) = Young.Sieve.G (Young.Sieve.dist' x z) := by
    intro x; rw [G_eq_sieve, natAbs_sub_eq_dist]
  have GaE : G (a:ℤ) = Young.Sieve.G a := by rw [G_eq_sieve]; simp
  have GmE : G (m:ℤ) = Young.Sieve.G m := by rw [G_eq_sieve]; simp
  have target : K * Y / (m * Real.log Y) * G a * G m ^ (k+3) = K * B * g := by
    rw [GaE, GmE]; simp only [B, g]; ring
  rw [target]
  constructor
  · calc (∑ x ∈ ((Icc 0 ⌊C*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            c₀*Y ≤ a*x+b ∧ x ≠ z), G ((x:ℤ) - z))
        ≤ ∑ x ∈ S, Young.Sieve.G (Young.Sieve.dist' x z) := by
          simp_rw [Gconv]
          apply sum_le_sum_of_subset_of_nonneg
          · intro x hx
            obtain ⟨h1, h2, h3, h4, _⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨h1, h2, h3, h4⟩
          · intro x _ _; exact Young.Sieve.G_nonneg _
      _ ≤ _ := W
      _ ≤ _ := total
  · have c1 := counts 1 (mem_Icc.mpr ⟨le_refl 1, Epos⟩) squarefree_one
    have e1 : (#{x ∈ S | x ≡ z [MOD 1]} : ℝ) = S.card := by
      congr 2; exact filter_true_of_mem fun x _ => Nat.modEq_one
    rw [e1] at c1
    refine c1.trans ?_
    have G1 : Young.Sieve.G 1 = 1 := by simp [Young.Sieve.G]
    rw [G1, one_pow, mul_one, Nat.gcd_one_right, Nat.cast_one, mul_one, mul_one]
    have Rm1 : (R:ℝ)/m + 1 ≤ (C+1)*(Y/m) := by
      have : (1:ℝ) ≤ Y/m := by rw [le_div_iff₀ (by linarith), one_mul]
                               have := Real.rpow_le_rpow_of_exponent_le Y1 (show (1/5:ℝ) ≤ 1 by norm_num)
                               rw [Real.rpow_one] at this; linarith
      linarith
    calc Q * ((R:ℝ)/m + 1) ≤ 2400 * Young.Sieve.G a * Young.Sieve.G m ^ 3 / Real.log Y * ((C+1)*(Y/m)) := by
          gcongr
      _ = 2400*(C+1) * B * (Young.Sieve.G a * Young.Sieve.G m ^ 3) := by simp only [B]; field_simp
      _ ≤ 2400*(C+1) * B * g := by gcongr
      _ ≤ K * B * g := by
          gcongr
          simp only [K]; nlinarith

end Young.PrimesReview
