/- Source: claude-review-base, Young/WS/Four52.lean.
   Use the definitions in Four.Young52 directly. -/
import WithBV.Four.Young52
import Young.WS.Lemma52
import Young.WS.Lemma52Num

open Finset Filter Real
namespace Young.Review
open scoped Classical

lemma Gf_eq (k : ℕ) : Gf k = Young.Sieve.G k := rfl

lemma G_small {a : ℤ} (h : a = 1 ∨ a = 2) : Young.Sieve.G a.toNat ≤ 3 := by
  rcases h with rfl | rfl
  · simp [Young.Sieve.G]
  · show Young.Sieve.G 2 ≤ 3
    rw [Young.Sieve.G_prime Nat.prime_two]; norm_num

theorem youngLemma52 : YoungLemma52 := by
  intro C c0 hC hc0 J
  obtain ⟨Cw, kw, hCw, ws⟩ := Young.Sieve.weighted_sum J
  refine ⟨1 + Cw * 324 * 40000 * (2 * C + 2) + 4 * Cw * (2 * C + 1) ^ 2, 3 + kw,
    by positivity, ?_⟩
  filter_upwards [Young.Sieve.ev52 C c0 hC hc0] with Y hY
  obtain ⟨h1, hL, hsq, n5, nc0, hlogn, E0, Elo, Ehi, room, hDq, hR⟩ := hY
  intro j a b hj ha hdet m r z hm hmY hz
  set n := ⌊Y ^ (1/100:ℝ)⌋₊
  set E := ⌊Y ^ (0.4:ℝ)⌋₊
  set R0 := ⌊C * Y⌋₊
  have Y0 : 0 < Y := by linarith
  have hmY' : (m:ℝ) ≤ Y ^ (0.2:ℝ) := by rw [show (0.2:ℝ) = 1/5 by norm_num]; exact hmY
  have roomm := room m hmY'
  have fl : ⌊C * Y⌋ = ((R0 : ℕ) : ℤ) := (Int.natCast_floor_eq_floor (by positivity)).symm
  rw [fl]
  set S := (Icc (-(R0:ℤ)) R0).filter (fun x : ℤ => x ≡ r [ZMOD m] ∧ x ≠ z ∧
      ∀ i : Fin 2, (i : ℕ) < j → (a i * x + b i).natAbs.Prime ∧ c0 * Y ≤ a i * x + b i)
  have inside : ∀ x ∈ S, -(R0:ℤ) ≤ x ∧ x ≤ R0 := fun x hx => mem_Icc.mp (mem_filter.mp hx).1
  have hz' : -(R0:ℤ) ≤ z ∧ z ≤ R0 := by
    rw [abs_le] at hz
    constructor
    · have : -z ≤ (R0:ℤ) := by rw [← fl]; exact Int.le_floor.mpr (by push_cast; linarith)
      omega
    · rw [← fl]; exact Int.le_floor.mpr hz.2
  have cong : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [ZMOD m] := fun x hx y hy =>
    ((mem_filter.mp hx).2.1).trans ((mem_filter.mp hy).2.1).symm
  have lt_of : ∀ v : ℤ, c0 * Y ≤ (v:ℝ) → (n:ℤ) < v := by
    intro v hv
    have : (n:ℝ) < v := lt_of_lt_of_le nc0 hv
    exact_mod_cast this
  have hm0 : 0 < m := hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have Gm1 : 1 ≤ Young.Sieve.G m := Young.Sieve.one_le_G m
  have Ln0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have sumEq : ∑ x ∈ S, Gz (x - z) ^ J = ∑ x ∈ S, Young.Sieve.G (x - z).natAbs ^ J := rfl
  have Gzm : Gz (m:ℤ) = Young.Sieve.G m := rfl
  rw [sumEq, Gzm]
  rcases hj with rfl | rfl
  · -- one form
    have good : ∀ x ∈ S, (a 0 * x + b 0).natAbs.Prime ∧ (n:ℤ) < a 0 * x + b 0 := by
      intro x hx
      obtain ⟨p, l⟩ := (mem_filter.mp hx).2.2.2 0 (by simp)
      exact ⟨p, lt_of _ (by exact_mod_cast l)⟩
    have a0 : 0 < a 0 := by rcases ha 0 with h | h <;> rw [h] <;> norm_num
    have B := Young.Sieve.core_one ws hCw.le n5 hm0 E0 a0 roomm S inside hz' cong good
    have W : Gz (Kof 1 a b) = Young.Sieve.G (a 0).toNat := by
      simp only [Kof, if_true, Gz, Gf_eq]; congr 1; omega
    rw [W]
    set Wv := Young.Sieve.G (a 0).toNat
    have W1 : 1 ≤ Wv := Young.Sieve.one_le_G _
    have hQ : 12 * Wv * Young.Sieve.G m ^ 3 / Real.log n ≤
        324 * Wv * Young.Sieve.G m ^ 3 / Real.log n ^ 1 := by
      rw [pow_one]; gcongr; norm_num
    have F := Young.Sieve.finish52 (j := 1) (kw := kw) h1 hL hsq hm1 hmY' hC (by positivity) hR
      Elo Ehi (by exact_mod_cast E0) (by positivity) hDq hlogn le_rfl (by norm_num) hCw.le
      (by norm_num) W1 Gm1 (by positivity) hQ
    calc _ ≤ _ := B
      _ ≤ _ := F
      _ = _ := by rw [pow_one]; ring
  · -- two forms
    have good : ∀ x ∈ S, (a 0 * x + b 0).natAbs.Prime ∧ (n:ℤ) < a 0 * x + b 0 ∧
        (a 1 * x + b 1).natAbs.Prime ∧ (n:ℤ) < a 1 * x + b 1 := by
      intro x hx
      obtain ⟨p0, l0⟩ := (mem_filter.mp hx).2.2.2 0 (by simp)
      obtain ⟨p1, l1⟩ := (mem_filter.mp hx).2.2.2 1 (by simp)
      exact ⟨p0, lt_of _ (by exact_mod_cast l0), p1, lt_of _ (by exact_mod_cast l1)⟩
    have a0 : 0 < a 0 := by rcases ha 0 with h | h <;> rw [h] <;> norm_num
    have a1 : 0 < a 1 := by rcases ha 1 with h | h <;> rw [h] <;> norm_num
    have hD := hdet rfl
    have hD' : a 1 * b 0 - a 0 * b 1 ≠ 0 := by intro h; apply hD; linarith
    have B := Young.Sieve.core_two ws hCw.le n5 hm0 E0 a0 a1 hD' roomm S inside hz' cong good
    set K := a 0 * a 1 * (a 0 * b 1 - a 1 * b 0)
    have K0 : K ≠ 0 := mul_ne_zero (mul_ne_zero a0.ne' a1.ne') hD
    have W : Gz (Kof 2 a b) = Young.Sieve.G K.natAbs := by
      simp only [Kof, show (2:ℕ) ≠ 1 by norm_num, if_false, Gz, Gf_eq]; rfl
    rw [W]
    set Wv := Young.Sieve.G K.natAbs
    have W1 : 1 ≤ Wv := Young.Sieve.one_le_G _
    have dvd : (a 1 * b 0 - a 0 * b 1).natAbs ∣ K.natAbs := by
      apply Int.natAbs_dvd_natAbs.mpr
      exact ⟨-(a 0 * a 1), by simp only [K]; ring⟩
    have GD : Young.Sieve.G (a 1 * b 0 - a 0 * b 1).natAbs ≤ Wv :=
      Young.Sieve.G_le_of_dvd dvd (Int.natAbs_ne_zero.mpr K0)
    have g0 := G_small (ha 0)
    have g1 := G_small (ha 1)
    have n1 := Young.Sieve.G_nonneg (a 0).toNat
    have n2 := Young.Sieve.G_nonneg (a 1).toNat
    have n3 := Young.Sieve.G_nonneg (a 1 * b 0 - a 0 * b 1).natAbs
    have Gm3 : 0 ≤ Young.Sieve.G m ^ 3 := by positivity
    have prod9 : Young.Sieve.G (a 0).toNat * Young.Sieve.G (a 1).toNat *
        Young.Sieve.G (a 1 * b 0 - a 0 * b 1).natAbs ≤ 3 * 3 * Wv :=
      mul_le_mul (mul_le_mul g0 g1 n2 (by norm_num)) GD n3 (by norm_num)
    have h36 : 36 * (Young.Sieve.G (a 0).toNat * Young.Sieve.G (a 1).toNat *
        Young.Sieve.G (a 1 * b 0 - a 0 * b 1).natAbs) ≤ 324 * Wv := by linarith
    have hQ : 36 * (Young.Sieve.G (a 0).toNat * Young.Sieve.G (a 1).toNat *
        Young.Sieve.G (a 1 * b 0 - a 0 * b 1).natAbs) * Young.Sieve.G m ^ 3 / Real.log n ^ 2 ≤
        324 * Wv * Young.Sieve.G m ^ 3 / Real.log n ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h36 Gm3) (by positivity)
    have Q0 : 0 ≤ 36 * (Young.Sieve.G (a 0).toNat * Young.Sieve.G (a 1).toNat *
        Young.Sieve.G (a 1 * b 0 - a 0 * b 1).natAbs) * Young.Sieve.G m ^ 3 / Real.log n ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg n1 n2) n3)) Gm3)
        (by positivity)
    have F := Young.Sieve.finish52 (j := 2) (kw := kw) h1 hL hsq hm1 hmY' hC (by positivity) hR
      Elo Ehi (by exact_mod_cast E0) (by positivity) hDq hlogn (by norm_num) le_rfl hCw.le
      (by norm_num) W1 Gm1 Q0 hQ
    calc _ ≤ _ := B
      _ ≤ _ := F
      _ = _ := by ring

end Young.Review
