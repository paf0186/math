/- Source: claude-lean-analytic, Young/Explicit3/Final.lean. -/
/-
smaller-full.tex, Appendix A: at least `2.20 Y²/(log Y)³` pairs once `log log Y ≥ 10¹²` and
`0 < Y`, from `BMOR12` (BMOR Theorem 1.2) and `HelfgottWeak` (the two weak forms of
Helfgott's Main Theorem). `RM.PairCountHyp` itself is false for negative `Y`.
-/
import WithBV.Explicit3.Numerics

open Real Finset
open Young.Explicit3.RM

namespace Young.Explicit3

noncomputable section

theorem final_combine {Y c l : ℝ} (hl : 1e20 ≤ l) (c0 : 0 ≤ c)
    (main2 : 2.21 * Y ^ 2 ≤ (l + 3) ^ 3 * c) : 2.20 * Y ^ 2 / l ^ 3 ≤ c := by
  have l0 : 0 < l := by linarith
  have l2 : 1e20 * l ≤ l ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hl l0.le
  have l3 : 1e20 * l ^ 2 ≤ l ^ 3 := by
    rw [show l ^ 3 = l * l ^ 2 by ring]; exact mul_le_mul_of_nonneg_right hl (by positivity)
  have e : (l + 3) ^ 3 = l ^ 3 + 9 * l ^ 2 + 27 * l + 27 := by ring
  have poly : 2.20 * (l + 3) ^ 3 ≤ 2.21 * l ^ 3 := by rw [e]; linarith
  have := mul_le_mul_of_nonneg_right poly c0
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- `PairCountHyp` with the hypothesis `0 < Y`. -/
def PairCountPos : Prop :=
  ∀ Y : ℝ, 0 < Y → (10 : ℝ) ^ 12 ≤ Real.log (Real.log Y) →
    2.20 * Y ^ 2 / Real.log Y ^ 3 ≤ (pairSet Y).card

set_option maxHeartbeats 4000000 in
theorem pairCountPos (hB : BMOR12) (H : HelfgottWeak) : PairCountPos := by
  intro Y hY0 hLL
  by_cases hl0 : Real.log Y ≤ 0
  · have : Real.log Y ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hl0
    exact (div_nonpos_of_nonneg_of_nonpos (by positivity) this).trans (Nat.cast_nonneg _)
  push Not at hl0
  -- l = log Y = e^L, Y = e^l
  obtain ⟨l, hlY⟩ : ∃ l, l = Real.log Y := ⟨_, rfl⟩
  obtain ⟨L, hLl⟩ : ∃ L, L = Real.log l := ⟨_, rfl⟩
  rw [← hlY] at hLL hl0 ⊢
  rw [← hLl] at hLL
  have hL : (1e12 : ℝ) ≤ L := by norm_num at hLL ⊢; linarith
  have hl : l = Real.exp L := by rw [hLl, Real.exp_log hl0]
  have hYl : Y = Real.exp l := by rw [hlY, Real.exp_log hY0]
  obtain ⟨s1, s2, s3⟩ := sizes hL
  have L0 : 0 < L := by linarith
  have L2 : L ^ 2 ≥ 1e12 * L := by nlinarith only [hL]
  have lL : L ^ 2 / 2 ≤ l := by rw [hl]; exact s1
  have l2R : 2 * Real.exp (0.02 * L) ≤ l := by rw [hl]; exact s2
  have lbig : 1e20 ≤ l := by linarith only [hL, L2, lL]
  -- Y is large
  have Ybig : 1e32 ≤ Y := by
    have g := exp_gap (a := 100) (b := l) (by linarith)
    have := exp_100
    rw [← hYl] at g; linarith only [this, g]
  -- the parameters
  set R := Real.exp (0.02 * L) with hR
  set P := Real.exp (30 * L) with hP
  have Rbig : 1e20 ≤ R := by linarith only [s3, L2, hL]
  have Pbig : 2 ≤ P := by
    have := Real.add_one_le_exp (30 * L); linarith
  obtain ⟨TRa, TRb, TR0⟩ := floor_facts (show 2 ≤ R by linarith)
  obtain ⟨TPa, TPb, TP0⟩ := floor_facts Pbig
  set TR := ⌊R⌋₊
  set TP := ⌊P⌋₊
  have logR : Real.log R = 0.02 * L := Real.log_exp _
  have logP : Real.log P = 30 * L := Real.log_exp _
  have logTR1 : 0.02 * L - 1 ≤ Real.log TR := by
    have := Real.log_le_log (by positivity) TRa
    rw [Real.log_div (by positivity) (by norm_num), logR] at this
    linarith [log_two_le_one]
  have logTR2 : Real.log TR ≤ 0.02 * L := by
    rw [← logR]; exact Real.log_le_log TR0 TRb
  have logTP1 : 30 * L - 1 ≤ Real.log TP := by
    have := Real.log_le_log (by positivity) TPa
    rw [Real.log_div (by positivity) (by norm_num), logP] at this
    linarith [log_two_le_one]
  have logTP2 : Real.log TP ≤ 30 * L := by
    rw [← logP]; exact Real.log_le_log TP0 TPb
  set N := ⌊Y⌋₊
  have N1 := Nat.floor_le hY0.le
  have N2 := Nat.lt_floor_add_one Y
  have hN2 : Y / 2 ≤ (N : ℝ) := by linarith
  set X := ⌊Real.exp (l / 4)⌋₊
  have X1 : (X : ℝ) ≤ Real.exp (l / 4) := Nat.floor_le (Real.exp_pos _).le
  have X2 := Nat.lt_floor_add_one (Real.exp (l / 4))
  have Xge : 1 ≤ X := Nat.le_floor (by
    have := Real.add_one_le_exp (l / 4); push_cast; linarith)
  set X0 := 8e9 + Real.exp R
  have eR : 8e9 ≤ Real.exp R := by
    have := exp_ge_sq (by linarith : (0 : ℝ) ≤ R); nlinarith only [Rbig, this]
  set E := 0.4 * Y / l + (6 * Real.sqrt Y + X0) * (l + 5)
  have E0 : 0 ≤ E := by positivity
  -- the conditions of `assembly`
  have hRN : 2 * (TR : ℝ) ^ 3 < N := by
    have g := exp_gap (a := 0.06 * L) (b := l) (by linarith only [hL, L2, lL])
    have e3 : R ^ 3 = Real.exp (0.06 * L) := by rw [hR, ← Real.exp_natCast_mul]; ring_nf
    have t3 : (TR : ℝ) ^ 3 ≤ R ^ 3 := pow_le_pow_left₀ TR0.le TRb 3
    rw [← hYl] at g
    have := Real.exp_pos (0.06 * L)
    linarith only [g, this, hN2, e3, t3]
  have hR6 : 6 ≤ TR := by
    have : (6 : ℝ) ≤ TR := by linarith
    exact_mod_cast this
  have hXY : 2 * ((2 * TP : ℕ) : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y := by
    have g := exp_gap (a := 90 * L + l / 2) (b := l) (by linarith only [hL, L2, lL])
    rw [← hYl] at g
    have c1 : ((2 * TP : ℕ) : ℝ) ^ 3 ≤ 8 * Real.exp (90 * L) := by
      have : ((2 * TP : ℕ) : ℝ) ≤ 2 * P := by push_cast; linarith
      have := pow_le_pow_left₀ (by positivity) this 3
      have e : (2 * P) ^ 3 = 8 * Real.exp (90 * L) := by
        rw [mul_pow, hP, ← Real.exp_natCast_mul]; ring_nf
      linarith
    have c2 : (X : ℝ) ^ 2 ≤ Real.exp (l / 2) := by
      have := pow_le_pow_left₀ (by positivity) X1 2
      have e : Real.exp (l / 4) ^ 2 = Real.exp (l / 2) := by rw [← Real.exp_natCast_mul]; ring_nf
      linarith
    have e : Real.exp (90 * L) * Real.exp (l / 2) = Real.exp (90 * L + l / 2) := by
      rw [← Real.exp_add]
    have c3 := mul_le_mul c1 c2 (by positivity) (by positivity)
    have := Real.exp_pos (90 * L + l / 2)
    linarith only [e, c3, g, this]
  have hXlo : (X : ℝ) ≤ Y := by
    rw [hYl]; exact X1.trans (Real.exp_le_exp.mpr (by linarith))
  have hX0 : ∀ q' : ℕ, 1 ≤ q' → (q' : ℝ) ≤ 4 * TR → x0 q' ≤ X0 := by
    intro q' q1 hq
    unfold x0
    split_ifs
    · have := Real.exp_pos R; unfold X0; linarith
    · have qp : (1 : ℝ) ≤ q' := by exact_mod_cast q1
      have q4 : (q' : ℝ) ≤ 4 * R := by linarith
      have sq : Real.sqrt q' ≤ 2 * Real.exp (0.01 * L) := by
        have : Real.sqrt q' ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt q4
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hR, sqrt_exp,
          show 0.02 * L / 2 = 0.01 * L by ring] at this
        exact this
      have lq : Real.log q' ≤ 0.03 * L := by
        have : Real.log q' ≤ Real.log (4 * R) := Real.log_le_log (by linarith) q4
        rw [Real.log_mul (by norm_num) (by positivity), logR] at this
        have := log4_lt; linarith
      have lq0 : 0 ≤ Real.log q' := Real.log_nonneg qp
      have l3 : Real.log q' ^ 3 ≤ (0.03 * L) ^ 3 := pow_le_pow_left₀ lq0 lq 3
      have ex := exp_ge_pow (0.01 * L) (by positivity) 4
      norm_num [Nat.factorial] at ex
      have eRR : R = Real.exp (0.01 * L) * Real.exp (0.01 * L) := by
        rw [hR, ← Real.exp_add]; ring_nf
      have key : 0.03 * Real.sqrt q' * Real.log q' ^ 3 ≤ R := by
        have a1 := mul_le_mul sq l3 (by positivity) (by positivity)
        have b : 0.03 * (2 * Real.exp (0.01 * L)) * (0.03 * L) ^ 3 ≤
            Real.exp (0.01 * L) * Real.exp (0.01 * L) := by
          have e0 := Real.exp_pos (0.01 * L)
          have : 0.03 * 2 * (0.03 * L) ^ 3 ≤ Real.exp (0.01 * L) := by
            have : (0.01 * L) ^ 4 / 24 ≥ 0.03 * 2 * (0.03 * L) ^ 3 := by
              have : (0.01 * L) ^ 4 / 24 = (0.01 ^ 4 / 24 * L) * L ^ 3 := by ring
              have : 0.03 * 2 * (0.03 * L) ^ 3 = (0.03 * 2 * 0.03 ^ 3) * L ^ 3 := by ring
              have L3 : 0 ≤ L ^ 3 := by positivity
              nlinarith only [hL, L3]
            linarith
          nlinarith only [this, e0]
        rw [eRR]; linarith only [a1, b]
      unfold X0
      have := Real.exp_le_exp.mpr key
      linarith
  have hX4 : x0 4 ≤ X0 := by
    rw [x0_four]; have := Real.exp_pos R; unfold X0; linarith
  have hE : ∀ L' : ℕ, Y ≤ L' → (L' : ℝ) ≤ 32 * Y → EB L' X0 ≤ E := by
    intro L' h1 h2
    unfold EB
    have lL' : l ≤ Real.log L' := by rw [hlY]; exact Real.log_le_log hY0 h1
    have lL'2 : Real.log L' ≤ l + 4 := by
      have : Real.log L' ≤ Real.log (32 * Y) := Real.log_le_log (by linarith) h2
      rw [Real.log_mul (by norm_num) hY0.ne', ← hlY] at this
      have : Real.log 32 ≤ 4 := by
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
        have := Real.log_two_lt_d9; push_cast; linarith
      linarith
    have a : (L' : ℝ) / (80 * Real.log L') ≤ 0.4 * Y / l := by
      have lp : 0 < Real.log L' := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (L' : ℝ) * l ≤ 32 * Y * Real.log L' := by
        have := mul_le_mul h2 lL' hl0.le (by positivity); linarith
      linarith only [this]
    have b : Real.sqrt L' ≤ 6 * Real.sqrt Y := by
      have hs : Real.sqrt L' ≤ Real.sqrt (32 * Y) := Real.sqrt_le_sqrt h2
      rw [Real.sqrt_mul (by norm_num)] at hs
      have hr : Real.sqrt 32 ≤ 6 := by
        rw [show (6 : ℝ) = Real.sqrt 36 by
          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      have := Real.sqrt_nonneg Y
      nlinarith only [hs, hr, this]
    have c : (Real.sqrt L' + X0) * (Real.log L' + 1) ≤ (6 * Real.sqrt Y + X0) * (l + 5) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    unfold E; linarith
  have asm := assembly hB H (Y := Y) (X0 := X0) (E := E) (N := N) (TR := TR) (TP := TP) (X := X)
    (by linarith) N1 (by linarith) (by linarith) (by linarith) hRN hR6 (by linarith)
    (by linarith only [hL, logTP2, L2, lL, hlY]) Xge hXY hXlo hX0 hX4 hE
  -- the three errors
  obtain ⟨l1a, l1b, h1a, h1b, l2a, l2b, h2a, h2b, le1, le2, two1, two2⟩ := box_facts (by linarith : (7 : ℝ) ≤ Y)
  have len2 : (((hi2 Y - lo2 Y : ℕ) : ℝ)) ≤ 2 * Y + 1 := by
    rw [Nat.cast_sub le2]; linarith
  have eT := errT_le (TR := (TR : ℝ)) (N := (N : ℝ)) hL hY0 TRa logTR2 N1
    (by linarith) len2 (Nat.cast_nonneg _) (by linarith)
  have eM := errM_le (TR := (TR : ℝ)) (N := (N : ℝ)) (E := E) (X0 := X0) hL hl hYl TR0 TRb hN2
    le_rfl E0 (by unfold X0; rw [← hR]; linarith) (by positivity)
  have m1 := mass_le (lo1 Y) (hi1 Y) (by omega)
  have m2 := mass_le (lo2 Y) (hi2 Y) (by omega)
  have mass0 : ∀ a b, 0 ≤ mass a b := fun a b => sum_nonneg fun _ _ => by positivity
  have lhi1 : Real.log (hi1 Y) ≤ l + 1.39 := by
    have : Real.log (hi1 Y) ≤ Real.log (4 * Y) := Real.log_le_log (by
      have : (2 : ℝ) ≤ hi1 Y := by exact_mod_cast (le_trans two1 le1)
      linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hY0.ne', ← hlY] at this
    have := log4_lt; linarith
  have lhi2 : Real.log (hi2 Y) ≤ l + 2.1 := by
    have : Real.log (hi2 Y) ≤ Real.log (8 * Y) := Real.log_le_log (by
      have : (2 : ℝ) ≤ hi2 Y := by exact_mod_cast (le_trans two2 le2)
      linarith) (by linarith)
    rw [Real.log_mul (by norm_num) hY0.ne', ← hlY] at this
    have : Real.log 8 ≤ 2.1 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    linarith
  have hm1 : mass (lo1 Y) (hi1 Y) ≤ 5.7 * Y * l := by
    have a : (hi1 Y : ℝ) ≤ 4 * Y := by linarith
    have p : 0 ≤ Real.log (hi1 Y) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ hi1 Y))
    have := mul_le_mul lhi1 (show 1.3863 * (hi1 Y : ℝ) ≤ 1.3863 * (4 * Y) by linarith)
      (by positivity) (by linarith)
    nlinarith only [this, m1, hY0, lbig]
  have hm2 : mass (lo2 Y) (hi2 Y) ≤ 8.5 * Y * l := by
    have a : (hi2 Y : ℝ) ≤ 6 * Y := by linarith
    have p : 0 ≤ Real.log (hi2 Y) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ hi2 Y))
    have := mul_le_mul lhi2 (show 1.3863 * (hi2 Y : ℝ) ≤ 1.3863 * (6 * Y) by linarith)
      (by positivity) (by linarith)
    nlinarith only [this, m2, hY0, lbig]
  have hX1 : l / 4 ≤ Real.log ((X : ℝ) + 1) := by
    have : Real.exp (l / 4) ≤ (X : ℝ) + 1 := by linarith only [X2]
    have := Real.log_le_log (Real.exp_pos _) this
    rwa [Real.log_exp] at this
  have TP2a : Real.log ((2 * TP : ℕ) : ℝ) ≤ 30 * L + 1 := by
    push_cast
    rw [Real.log_mul (by norm_num) TP0.ne']
    linarith [log_two_le_one]
  have TP2b : 0 ≤ 1 + Real.log ((2 * TP : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((2 * TP : ℕ) : ℝ) := by push_cast; linarith
    have := Real.log_nonneg this; linarith
  have eMin := errMin_le (TR := (TR : ℝ)) (TP := (TP : ℝ)) (TP2 := ((2 * TP : ℕ) : ℝ))
    (X1 := (X : ℝ) + 1) hL hl hYl TR0 logTR1 TP0 logTP1 logTP2 TP2a TP2b hX1
    (mass0 _ _) hm1 (mass0 _ _) hm2
  -- the box and the logarithm of M
  have box1 : 2 * Y - 3 ≤ ((hi1 Y - lo1 Y : ℕ) : ℝ) := by rw [Nat.cast_sub le1]; linarith
  have box2 : 2 * Y - 3 ≤ ((hi2 Y - lo2 Y : ℕ) : ℝ) := by rw [Nat.cast_sub le2]; linarith
  have boxv : (2 * Y - 3) ^ 2 ≤ (((hi1 Y - lo1 Y) * (hi2 Y - lo2 Y) : ℕ) : ℝ) := by
    push_cast
    rw [sq]
    exact mul_le_mul box1 box2 (by linarith) (by linarith)
  set M := hi1 Y + 2 * hi2 Y + 2
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have M16 : (M : ℝ) ≤ 16 * Y := by unfold M; push_cast; linarith
  have lM0 : 0 ≤ Real.log M := Real.log_nonneg M1
  have lM : Real.log M ≤ l + 3 := by
    have : Real.log M ≤ Real.log (16 * Y) := Real.log_le_log (by linarith) M16
    rw [Real.log_mul (by norm_num) hY0.ne', ← hlY] at this
    have : Real.log 16 ≤ 3 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_lt_d9; push_cast; linarith
    linarith
  -- combine
  set c := ((pairSet Y).card : ℝ)
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have main : 2.21 * Y ^ 2 ≤ Real.log M ^ 3 * c := by
    have h1 : 9 / 16 * (2 * Y - 3) ^ 2 ≥ 2.25 * Y ^ 2 - 6.75 * Y := by linarith only
    have h2 : 6.75 * Y ≤ 0.01 * Y ^ 2 := by nlinarith only [Ybig]
    linarith only [asm, eT, eM, eMin, boxv, h1, h2]
  have M3 : Real.log M ^ 3 ≤ (l + 3) ^ 3 := pow_le_pow_left₀ lM0 lM 3
  have main2 : 2.21 * Y ^ 2 ≤ (l + 3) ^ 3 * c := le_trans main (mul_le_mul_of_nonneg_right M3 c0)
  exact final_combine lbig c0 main2

end

end Young.Explicit3
