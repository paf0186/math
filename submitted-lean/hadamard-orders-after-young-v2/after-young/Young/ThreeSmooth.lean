/- Source: claude-review-base, ThreeSmooth.lean. -/
import Young.Three.Bridge
import Young.ThreeLog

/-! The bound on each factor before rounding to the next packet scale
also gives the smoothness required by the tuple counts. -/

open Real Finset ButsonTowers.ShortIntervalLengths

namespace Young.Six

/-- `2^(2r+2) ≤ 16 t^128`. -/
theorem two_pow_r_le {h m : ℕ} (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1) :
    (2:ℝ) ^ (2 * r h m + 2) ≤ 16 * t h m ^ 128 := by
  have tg := t_gt' hh large
  have tp : 0 < t h m := by linarith
  have hr := r_hi' hh large
  have h2r : (2:ℝ) ^ (r h m) ≤ 2 * t h m ^ 64 := by
    rw [← Real.rpow_natCast]
    calc (2:ℝ) ^ ((r h m : ℕ) : ℝ) ≤ (2:ℝ) ^ (64 * logb 2 (t h m) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
      _ = 2 * t h m ^ 64 := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (64:ℝ),
            Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) tp]
          rw [Real.rpow_ofNat, mul_comm]
  have : (2:ℝ) ^ (2 * r h m + 2) = 4 * ((2:ℝ) ^ (r h m)) ^ 2 := by ring
  rw [this]
  have p0 : (0:ℝ) ≤ (2:ℝ) ^ (r h m) := by positivity
  calc 4 * ((2:ℝ) ^ (r h m)) ^ 2 ≤ 4 * (2 * t h m ^ 64) ^ 2 :=
         mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p0 h2r 2) (by norm_num)
    _ = 16 * t h m ^ 128 := by ring

theorem threeSmallProducts_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.CirclePos) :
    AppendixA.ThreeSmallProducts := by
  intro n hn
  have np : 0 < n := (Nat.two_pow_pos _).trans_le hn
  have big := (Nat.le_log2 np.ne').mpr hn
  have large : 3900 < n.log2 + 1 := Nat.lt_succ_of_le big
  clear hn np big
  obtain ⟨σ, h3, rfl⟩ := exists_setup 3 n (Or.inl rfl) large
  have hh := σ.h_cases
  have pos := H σ h3
  unfold Setup.CirclePos at pos
  rw [h3] at pos
  obtain ⟨L, len, eq, mem⟩ := Explicit.fourier_support σ.S σ.w 3 (-(σ.m : ℤ)) (by
    intro hz
    rw [σ.integral_eq_pow 3 σ.m] at hz
    rw [hz, Complex.zero_re] at pos
    exact lt_irrefl _ pos)
  have tb := two_pow_r_le hh large
  have th := t_hi hh large
  have tg := t_gt' hh large
  refine ⟨L, len, by omega, fun l hl a ha => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_image.1 (mem l hl)
  obtain ⟨h1, h2⟩ := mem_product.1 hp
  simp only [Setup.pairList, List.mem_append] at ha
  have key : 0 < a ∧ a < 2 ^ (2 * σ.r' + 2) := by
    rcases ha with ha | ha
    · exact σ.factor_lt _ h1 a ha
    · exact σ.factor_lt _ h2 a ha
  refine ⟨key.1, ?_⟩
  have a2 : (a:ℝ) ≤ (2:ℝ) ^ (2 * σ.r' + 2) := by exact_mod_cast key.2.le
  have tl : t σ.h σ.m ≤ (σ.m.log2 : ℝ) := by
    push_cast at th
    linarith
  have t0 : 0 ≤ t σ.h σ.m := by linarith
  have bound : (a:ℝ) ≤ 16 * (σ.m.log2 : ℝ) ^ 128 :=
    (a2.trans tb).trans (by gcongr)
  exact_mod_cast bound

set_option exponentiation.threshold 3900 in
theorem three_small_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.CirclePos)
    (n : ℕ) (large : 3900 < n.log2 + 1) :
    ∃ L : List (List ℕ), L.length = 3 ∧ (L.map List.prod).sum = n ∧
      ∀ l ∈ L, ∀ a ∈ l, 0 < a ∧ (a:ℝ) ≤ 16 * ((n.log2 + 1 : ℕ) : ℝ) ^ 128 := by
  obtain ⟨L,len,sum,ok⟩ := threeSmallProducts_of_circlePos H n
    ((Nat.le_log2 (m_pos large).ne').mp (by omega))
  refine ⟨L,len,sum,fun l hl a ha => ⟨(ok l hl a ha).1,?_⟩⟩
  have h : a ≤ 16 * (n.log2 + 1)^128 := (ok l hl a ha).2.trans (by gcongr; omega)
  exact_mod_cast h

theorem threeLogSmooth150_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.CirclePos) :
    ThreeLogSmooth 150 (2^3900) :=
  AppendixA.threeLogSmooth_of_products (threeSmallProducts_of_circlePos H)

set_option exponentiation.threshold 3900 in
theorem threeLogSmooth_of_circlePos (H : ∀ σ : Setup, σ.h = 3 → σ.CirclePos) :
    ThreeLogSmooth 200 (2^3900) := by
  intro n hn
  obtain ⟨a,b,c,total,ok⟩ := threeLogSmooth150_of_circlePos H n hn
  have n3 : (3 : ℝ) ≤ n := by
    have h : 3 ≤ n := (show 3 ≤ 2^2 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 2 ≤ 3900)).trans hn)
    exact_mod_cast h
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by linarith)).mpr
    ((Real.exp_one_lt_d9.trans (by norm_num)).le.trans n3)
  exact ⟨a,b,c,total,fun u hu => ⟨(ok u hu).1,fun p hp hd =>
    ((ok u hu).2 p hp hd).trans (pow_le_pow_right₀ hlog (by decide))⟩⟩

end Young.Six
