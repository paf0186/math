/- Source: claude-review-base, Final.lean. -/
import Young.WS.Adapt
import Young.WS.Numeric
import Young.Classes

/-! `WeightedSieves` (Young 2612.08633, Lemma 5.2 in the three uses of
Section 6), from Lemma 5.1 (`elementary_sieve`) and the expansion. -/

open Finset Filter
namespace Young.Sieve

/-- Collecting the four terms of `weighted_sum` into `2^s K / (h s^2)`. -/
lemma finish {s h : ℕ} (hs : 0 < s) (hh : 0 < h) {Cw Q RM GMk E Dq K q : ℝ}
    (hPhs : (h:ℝ) * s^2 ≤ 2^s) (hE : E * ((h:ℝ) * s^2) ≤ 2^s) (Epos : 0 < E)
    (htail : 2 * Dq * (s:ℝ)^2 ≤ E) (Dq0 : 0 ≤ Dq)
    (RM0 : 0 ≤ RM) (hRM : RM ≤ 2^s / h)
    (Cw0 : 0 ≤ Cw) (q0 : 0 ≤ q) (K1 : 1 ≤ K) (Q0 : 0 ≤ Q)
    (hQ : Q ≤ q * K) (hQRM : Q * (RM * GMk) ≤ q * K * (2^s / ((h:ℝ) * s^2))) :
    1 + Cw * Q * (RM * GMk + E) + Cw * (RM + 1) * Dq / E
      ≤ (1 + 2*Cw*q + Cw) * (2^s * K / ((h:ℝ) * s^2)) := by
  have hpos : (0:ℝ) < (h:ℝ) * s^2 := by positivity
  set B := (2:ℝ)^s / ((h:ℝ) * s^2) with hB
  have B1 : 1 ≤ B := by rw [hB, le_div_iff₀ hpos]; linarith
  have EB : E ≤ B := by rw [hB, le_div_iff₀ hpos]; exact hE
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have one_h : 1 ≤ (2:ℝ)^s / h := by
    rw [le_div_iff₀ hh']
    have : (h:ℝ) ≤ (h:ℝ) * s^2 := le_mul_of_one_le_right hh'.le (by
      have : (1:ℝ) ≤ s := by exact_mod_cast hs
      nlinarith)
    linarith
  have t1 : Cw * Q * E ≤ Cw * q * K * B := by
    have := mul_le_mul hQ EB Epos.le (by positivity)
    nlinarith
  have t2 : Cw * Q * (RM * GMk) ≤ Cw * q * K * B := by
    have := mul_le_mul_of_nonneg_left hQRM Cw0
    nlinarith
  have t3 : Cw * (RM + 1) * Dq / E ≤ Cw * B := by
    have RM1 : RM + 1 ≤ 2 * (2^s / h) := by linarith
    have DqE : Dq / E ≤ 1 / (2 * (s:ℝ)^2) := by
      rw [div_le_div_iff₀ Epos (by positivity)]; linarith
    calc Cw * (RM + 1) * Dq / E = Cw * (RM + 1) * (Dq / E) := by ring
      _ ≤ Cw * (2 * (2^s / h)) * (1 / (2 * (s:ℝ)^2)) := by gcongr
      _ = Cw * B := by rw [hB]; field_simp
  have KB : B ≤ K * B := le_mul_of_one_le_left (by linarith) K1
  have e : (1 + 2*Cw*q + Cw) * (2^s * K / ((h:ℝ) * s^2)) = (1 + 2*Cw*q + Cw) * (K * B) := by
    rw [hB]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left KB Cw0, mul_nonneg (mul_nonneg Cw0 q0) (by linarith : (0:ℝ) ≤ K * B)]


/-- The numeric facts at one large `s`. -/
structure Good (s : ℕ) : Prop where
  big : 800 ≤ s
  log : (s:ℝ)/400 ≤ Real.log ((2^(s/200) : ℕ) : ℝ)
  room : ∀ h : ℕ, h^10 < 2^s → (2^(s/200))^32 * ((4*h*s) * 2^(s/2)) ≤ 2^s
  roomh : ∀ h : ℕ, h^10 < 2^s → 2^(s/2) * (h * s^2) ≤ 2^s ∧ h * s^2 ≤ 2^s
  tail : 2 * ((8 * 2^s : ℕ) : ℝ)^(1/4:ℝ) * (s:ℝ)^2 ≤ ((2^(s/2) : ℕ) : ℝ)

theorem eventually_good : ∀ᶠ s : ℕ in atTop, Good s := by
  filter_upwards [eventually_ge_atTop 800, log_lower, room_sieve, room_h, room_tail]
    with s a b c d e
  exact ⟨a, b, c, d, e⟩

lemma Good.n5 {s : ℕ} (g : Good s) : 5 ≤ 2^(s/200) :=
  le_trans (by norm_num : 5 ≤ 2^4) (Nat.pow_le_pow_right (by norm_num) (by have := g.big; omega))

lemma Good.logpos {s : ℕ} (g : Good s) : 0 < Real.log ((2^(s/200) : ℕ) : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < 2^(s/200) from lt_of_lt_of_le (by norm_num) g.n5))

lemma Good.n_lt {s : ℕ} (g : Good s) : 2^(s/200) < 2^s :=
  Nat.pow_lt_pow_right (by norm_num) (by have := g.big; omega)

lemma inv_log_sq {s : ℕ} (g : Good s) :
    1 / Real.log ((2^(s/200) : ℕ) : ℝ) ^ 2 ≤ 160000 / (s:ℝ)^2 := by
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s by have := g.big; omega)
  have hl := g.log
  rw [div_le_div_iff₀ (pow_pos g.logpos 2) (by positivity)]
  have : ((s:ℝ)/400)^2 ≤ Real.log ((2^(s/200) : ℕ) : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  nlinarith

lemma inv_log {s : ℕ} (g : Good s) :
    1 / Real.log ((2^(s/200) : ℕ) : ℝ) ≤ 400 / (s:ℝ) := by
  have hs : (0:ℝ) < s := by exact_mod_cast (show 0 < s by have := g.big; omega)
  rw [div_le_div_iff₀ g.logpos hs]
  have := g.log
  rw [div_le_iff₀ (by norm_num)] at this
  linarith

lemma modEq_of_two_and_odd {h v v' : ℤ} (odd : Odd h) (h2 : (2:ℤ) ∣ v' - v)
    (hh : h ∣ v' - v) : 2*h ∣ v' - v := by
  have cop : IsCoprime (2:ℤ) h := by
    obtain ⟨m, rfl⟩ := odd
    exact ⟨-m, 1, by ring⟩
  exact cop.mul_dvd h2 hh

/-- The conclusion of `weighted_sum` for fixed constants. -/
def WSProp (J : ℕ) (C : ℝ) (k : ℕ) : Prop :=
  ∀ (S : Finset ℕ) (z M E R Dmax : ℕ) (Q : ℝ), 0 < M → 0 < E → 0 ≤ Q →
    (∀ x ∈ S, dist' x z ≤ Dmax) → 0 < Dmax → (S.card : ℝ) ≤ (R:ℝ)/M + 1 →
    (∀ e ∈ Icc 1 E, Squarefree e →
      (#{x ∈ S | x ≡ z [MOD e]} : ℝ) ≤ Q * ((R:ℝ) * (M.gcd e : ℝ) / ((M:ℝ) * e) + 1) * G e ^ 3) →
    ∑ x ∈ S, G (dist' x z) ^ J
      ≤ 1 + C * Q * ((R:ℝ)/M * G M ^ k + E) + C * ((R:ℝ)/M + 1) * (Dmax:ℝ)^(1/4:ℝ) / E

lemma card_real {l X R : ℕ} (hl : 0 < l) (T : Finset ℕ)
    (inside : ∀ x ∈ T, X ≤ x ∧ x ≤ X + R) (cong : ∀ x ∈ T, ∀ y ∈ T, x ≡ y [MOD l]) :
    (T.card : ℝ) ≤ (R:ℝ)/l + 1 := by
  have c := card_class_le hl T inside cong
  calc (T.card : ℝ) ≤ ((R/l + 1 : ℕ) : ℝ) := by exact_mod_cast c
    _ ≤ (R:ℝ)/l + 1 := by push_cast; gcongr; exact Nat.cast_div_le

lemma G_two : G 2 = 3 := by rw [G_prime Nat.prime_two]; norm_num
lemma G_four : G 4 = 3 := by
  rw [show (4:ℕ) = 2^2 by norm_num, G_pow 2 (by norm_num), G_two]
lemma G_two_mul (n : ℕ) : G (2*n) ≤ 3 * G n := by simpa using G_two_pow_mul_le 1 n

/-- Inner sum with `b = some w` (the term `G(v - v')^3` of Section 6). -/
theorem inner_some {C₃ : ℝ} {k₃ : ℕ} (ws : WSProp 3 C₃ k₃) (C0 : 0 ≤ C₃)
    {s h r u w : ℕ} (g : Good s) (hh : 0 < h) (h10 : h^10 < 2^s) (odd : Odd h)
    (hu : u ∈ outer s h r) (hw : w ≤ 3*2^s) :
    ∑ v ∈ inner s h u, G (arg (some w) u v)^3
      ≤ (1 + 2*C₃*(36*27*27*160000*3^k₃) + C₃) *
        (2^s * (G (2*u+1) * G h^(3+k₃)) / ((h:ℝ) * s^2)) := by
  set n := 2^(s/200)
  set E := 2^(s/2)
  set S := inner s h u
  have s1 : 1 ≤ s := by have := g.big; omega
  have P1 := Nat.one_le_two_pow (n := s)
  obtain ⟨hu1, -⟩ := mem_filter.mp hu
  have uI := mem_Icc.mp hu1
  have inside : ∀ v ∈ S, 2*2^s ≤ v ∧ v ≤ 2*2^s + 2^s := by
    intro v hv; have := mem_Icc.mp (mem_filter.mp hv).1; omega
  have cong : ∀ v ∈ S, ∀ v' ∈ S, v ≡ v' [MOD 2*h] := by
    intro v hv v' hv'
    obtain ⟨-, ov, -, -, dv⟩ := mem_filter.mp hv
    obtain ⟨-, ov', -, -, dv'⟩ := mem_filter.mp hv'
    apply (Nat.modEq_iff_dvd).mpr
    push_cast
    apply modEq_of_two_and_odd ((Int.odd_coe_nat h).mpr odd)
    · obtain ⟨a, rfl⟩ := ov; obtain ⟨b, rfl⟩ := ov'
      exact ⟨b - a, by push_cast; ring⟩
    · have d1 : (h:ℤ) ∣ (u:ℤ) + 2*v := by exact_mod_cast dv
      have d2 : (h:ℤ) ∣ (u:ℤ) + 2*v' := by exact_mod_cast dv'
      have d3 : (h:ℤ) ∣ ((v':ℤ) - v) * 2 := by
        have := dvd_sub d2 d1; rw [show (u:ℤ) + 2*v' - (u + 2*v) = ((v':ℤ) - v)*2 by ring] at this
        exact this
      have cop : IsCoprime (h:ℤ) 2 := by
        obtain ⟨m, hm⟩ := (Int.odd_coe_nat h).mpr odd
        exact ⟨1, -m, by rw [hm]; ring⟩
      exact cop.dvd_of_dvd_mul_right d3
  have aff₁ : Affine (fun v => 2*v - 1) 2 (2*2^s) := by
    intro x t hx; simp only; omega
  have aff₂ : Affine (fun v => 2*(u+2*v) - 1) 4 (2*2^s) := by
    intro x t hx; simp only; omega
  have det : ∀ x, 2*2^s ≤ x →
      ((4:ℕ):ℤ)*((fun v => 2*v - 1) x : ℕ) - ((2:ℕ):ℤ)*((fun v => 2*(u+2*v) - 1) x : ℕ)
        = -(4*(u:ℤ)+2) := by
    intro x hx
    simp only
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have room : n^32 * ((2*h)*E) ≤ 2^s := by
    refine le_trans ?_ (g.room h h10)
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    nlinarith
  have good : ∀ v ∈ S, (2*v-1).Prime ∧ n < 2*v-1 ∧ (2*(u+2*v)-1).Prime ∧ n < 2*(u+2*v)-1 := by
    intro v hv
    obtain ⟨hv1, -, p1, p2, -⟩ := mem_filter.mp hv
    have := mem_Icc.mp hv1
    have nl := g.n_lt
    exact ⟨p1, by omega, p2, by omega⟩
  have counts := pair_counts (z := w) g.n5 (by omega : 0 < 2*h) (by norm_num) (by norm_num)
    (by omega : -(4*(u:ℤ)+2) ≠ 0) aff₁ aff₂ det room S inside cong good
  set Q := 36 * (G 2 * G 4 * G (-(4*(u:ℤ)+2)).natAbs) * G (2*h) ^ 3 /
    Real.log (n:ℝ) ^ 2 with hQdef
  have Q0 : 0 ≤ Q := by
    have := G_nonneg (2*h); have := G_nonneg (-(4*(u:ℤ)+2)).natAbs
    have := G_nonneg 2; have := G_nonneg 4; positivity
  have Epos : 0 < E := by positivity
  have bound := ws S w (2*h) E (2^s) (8*2^s) Q (by omega) Epos Q0
    (by intro v hv; have := inside v hv; unfold dist'; omega) (by positivity)
    (card_real (by omega) S inside cong) counts
  -- numeric finish
  have nat_abs : (-(4*(u:ℤ)+2)).natAbs = 2*(2*u+1) := by omega
  set A := G (2*u+1)
  set Hh := G h
  have A1 : 1 ≤ A := one_le_G _
  have H1 : 1 ≤ Hh := one_le_G _
  have GD : G (-(4*(u:ℤ)+2)).natAbs ≤ 3*A := by rw [nat_abs]; exact G_two_mul _
  have GM : G (2*h) ≤ 3*Hh := G_two_mul h
  have GM0 := G_nonneg (2*h)
  have hs' : (0:ℝ) < s := by exact_mod_cast s1
  have il := inv_log_sq g
  have Qle : Q ≤ (36*27*27*160000) * A * Hh^3 / (s:ℝ)^2 := by
    rw [hQdef, G_two, G_four]
    have e1 : (36:ℝ) * (3 * 3 * G (-(4*(u:ℤ)+2)).natAbs) * G (2*h) ^ 3 / Real.log (n:ℝ) ^ 2
        = 36 * 9 * G (-(4*(u:ℤ)+2)).natAbs * G (2*h) ^ 3 * (1 / Real.log (n:ℝ) ^ 2) := by ring
    rw [e1]
    calc _ ≤ 36 * 9 * (3*A) * (3*Hh)^3 * (160000 / (s:ℝ)^2) := by
          gcongr
      _ = _ := by ring
  have hk : (3:ℝ)^k₃ ≥ 1 := one_le_pow₀ (by norm_num)
  have Hk : Hh^3 ≤ Hh^(3+k₃) := pow_le_pow_right₀ H1 (by omega)
  have s2 : (1:ℝ) ≤ (s:ℝ)^2 := by have : (1:ℝ) ≤ s := by exact_mod_cast s1
                                  nlinarith
  have hQ : Q ≤ (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) := by
    refine Qle.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : A * Hh^3 ≤ 3^k₃ * (A * Hh^(3+k₃)) * (s:ℝ)^2 := by
      have a := mul_le_mul_of_nonneg_left Hk (by linarith : (0:ℝ) ≤ A)
      have b : A * Hh^(3+k₃) ≤ 3^k₃ * (A * Hh^(3+k₃)) * (s:ℝ)^2 := by
        have p : 0 ≤ A * Hh^(3+k₃) := by positivity
        nlinarith [mul_le_mul hk s2 (by norm_num) (by positivity)]
      linarith
    nlinarith
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have GMk : G (2*h) ^ k₃ ≤ 3^k₃ * Hh^k₃ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ GM0 GM k₃
  have hQRM : Q * (((2^s : ℕ):ℝ)/((2*h : ℕ):ℝ) * G (2*h) ^ k₃)
      ≤ (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) * (2^s / ((h:ℝ) * s^2)) := by
    have RM : ((2^s : ℕ):ℝ)/((2*h : ℕ):ℝ) ≤ 2^s / h := by
      push_cast; rw [div_le_div_iff₀ (by positivity) hh']; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) s]
    calc Q * (((2^s : ℕ):ℝ)/((2*h : ℕ):ℝ) * G (2*h) ^ k₃)
        ≤ ((36*27*27*160000) * A * Hh^3 / (s:ℝ)^2) * ((2^s / h) * (3^k₃ * Hh^k₃)) := by
          gcongr
      _ = (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) * (2^s / ((h:ℝ) * s^2)) := by
          rw [pow_add]; field_simp
  have fin := finish s1 hh (Cw := C₃) (Q := Q)
    (RM := ((2^s : ℕ):ℝ)/((2*h : ℕ):ℝ)) (GMk := G (2*h) ^ k₃) (E := (E:ℝ))
    (Dq := ((8*2^s : ℕ):ℝ)^(1/4:ℝ)) (K := A * Hh^(3+k₃)) (q := 36*27*27*160000*3^k₃)
    (by exact_mod_cast (g.roomh h h10).2) (by exact_mod_cast (by
        have := (g.roomh h h10).1; simpa [E] using this)) (by exact_mod_cast Epos)
    (by simpa [E] using g.tail) (by positivity) (by positivity)
    (by push_cast; rw [div_le_div_iff₀ (by positivity) hh']; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) s])
    C0 (by positivity) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ H1)) Q0 hQ hQRM
  have e : ∑ v ∈ inner s h u, G (arg (some w) u v)^3 = ∑ v ∈ S, G (dist' v w)^3 := rfl
  rw [e]
  refine bound.trans ?_
  convert fin using 2


lemma G_four_mul (n : ℕ) : G (4*n) ≤ 3 * G n := by
  simpa [show (2:ℕ)^2 = 4 by norm_num] using G_two_pow_mul_le 2 n

/-- Inner sum with `b = none` (the terms `G(L)^3`, `G(L')^3` of Section 6). -/
theorem inner_none {C₃ : ℝ} {k₃ : ℕ} (ws : WSProp 3 C₃ k₃) (C0 : 0 ≤ C₃)
    {s h r u : ℕ} (g : Good s) (hh : 0 < h) (h10 : h^10 < 2^s) (odd : Odd h)
    (hu : u ∈ outer s h r) :
    ∑ v ∈ inner s h u, G (arg none u v)^3
      ≤ (1 + 2*C₃*(36*27*27*160000*3^k₃) + C₃) *
        (2^s * (G (2*u+1) * G h^(3+k₃)) / ((h:ℝ) * s^2)) := by
  set n := 2^(s/200)
  set E := 2^(s/2)
  set S := (inner s h u).image (fun v => u + 2*v)
  have s1 : 1 ≤ s := by have := g.big; omega
  have P1 := Nat.one_le_two_pow (n := s)
  obtain ⟨hu1, -⟩ := mem_filter.mp hu
  have uI := mem_Icc.mp hu1
  have memS : ∀ L ∈ S, ∃ v ∈ inner s h u, L = u + 2*v := by
    intro L hL; obtain ⟨v, hv, rfl⟩ := mem_image.mp hL; exact ⟨v, hv, rfl⟩
  have inside : ∀ L ∈ S, u + 4*2^s ≤ L ∧ L ≤ u + 4*2^s + 2*2^s := by
    intro L hL; obtain ⟨v, hv, rfl⟩ := memS L hL
    have := mem_Icc.mp (mem_filter.mp hv).1; omega
  have cong : ∀ L ∈ S, ∀ L' ∈ S, L ≡ L' [MOD 4*h] := by
    intro L hL L' hL'
    obtain ⟨v, hv, rfl⟩ := memS L hL
    obtain ⟨v', hv', rfl⟩ := memS L' hL'
    obtain ⟨-, ov, -, -, dv⟩ := mem_filter.mp hv
    obtain ⟨-, ov', -, -, dv'⟩ := mem_filter.mp hv'
    apply (Nat.modEq_iff_dvd).mpr
    push_cast
    have h4 : (4:ℤ) ∣ ((u:ℤ) + 2*v') - (u + 2*v) := by
      obtain ⟨a, rfl⟩ := ov; obtain ⟨b, rfl⟩ := ov'
      exact ⟨b - a, by push_cast; ring⟩
    have hd : (h:ℤ) ∣ ((u:ℤ) + 2*v') - (u + 2*v) := by
      have d1 : (h:ℤ) ∣ (u:ℤ) + 2*v := by exact_mod_cast dv
      have d2 : (h:ℤ) ∣ (u:ℤ) + 2*v' := by exact_mod_cast dv'
      exact dvd_sub d2 d1
    have cop : IsCoprime (4:ℤ) h := by
      obtain ⟨m, hm⟩ := (Int.odd_coe_nat h).mpr odd
      exact ⟨m^2, 1 - 2*m, by rw [hm]; ring⟩
    exact cop.mul_dvd h4 hd
  have aff₁ : Affine (fun L => 2*L - 1) 2 (u + 4*2^s) := by
    intro x t hx; simp only; omega
  have aff₂ : Affine (fun L => L - u - 1) 1 (u + 4*2^s) := by
    intro x t hx; simp only; omega
  have det : ∀ x, u + 4*2^s ≤ x →
      ((1:ℕ):ℤ)*((fun L => 2*L - 1) x : ℕ) - ((2:ℕ):ℤ)*((fun L => L - u - 1) x : ℕ)
        = 2*(u:ℤ)+1 := by
    intro x hx
    simp only
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have room : n^32 * ((4*h)*E) ≤ 2*2^s := by
    refine le_trans ?_ (le_trans (g.room h h10) (by omega))
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    nlinarith
  have good : ∀ L ∈ S, (2*L-1).Prime ∧ n < 2*L-1 ∧ (L-u-1).Prime ∧ n < L-u-1 := by
    intro L hL
    obtain ⟨v, hv, rfl⟩ := memS L hL
    obtain ⟨hv1, -, p1, p2, -⟩ := mem_filter.mp hv
    have := mem_Icc.mp hv1
    have nl := g.n_lt
    refine ⟨p2, by omega, ?_, by omega⟩
    rw [show u + 2*v - u - 1 = 2*v - 1 by omega]; exact p1
  have counts := pair_counts (z := 0) g.n5 (by omega : 0 < 4*h) (by norm_num) (by norm_num)
    (by omega : 2*(u:ℤ)+1 ≠ 0) aff₁ aff₂ det room S inside cong good
  set Q := 36 * (G 2 * G 1 * G (2*(u:ℤ)+1).natAbs) * G (4*h) ^ 3 /
    Real.log (n:ℝ) ^ 2 with hQdef
  have Q0 : 0 ≤ Q := by
    have := G_nonneg (4*h); have := G_nonneg (2*(u:ℤ)+1).natAbs
    have := G_nonneg 2; have := G_nonneg 1; positivity
  have Epos : 0 < E := by positivity
  have bound := ws S 0 (4*h) E (2*2^s) (8*2^s) Q (by omega) Epos Q0
    (by intro L hL; have := inside L hL; unfold dist'; omega) (by positivity)
    (card_real (by omega) S inside cong) counts
  have nat_abs : (2*(u:ℤ)+1).natAbs = 2*u+1 := by omega
  set A := G (2*u+1)
  set Hh := G h
  have A1 : 1 ≤ A := one_le_G _
  have H1 : 1 ≤ Hh := one_le_G _
  have GM : G (4*h) ≤ 3*Hh := G_four_mul h
  have GM0 := G_nonneg (4*h)
  have hs' : (0:ℝ) < s := by exact_mod_cast s1
  have il := inv_log_sq g
  have Qle : Q ≤ (36*27*27*160000) * A * Hh^3 / (s:ℝ)^2 := by
    rw [hQdef, G_two, G_one, nat_abs]
    have e1 : (36:ℝ) * (3 * 1 * A) * G (4*h) ^ 3 / Real.log (n:ℝ) ^ 2
        = 36 * 3 * A * G (4*h) ^ 3 * (1 / Real.log (n:ℝ) ^ 2) := by ring
    rw [e1]
    calc _ ≤ 36 * 3 * A * (3*Hh)^3 * (160000 / (s:ℝ)^2) := by gcongr
      _ ≤ _ := by
        rw [mul_pow, div_eq_mul_one_div ((36*27*27*160000) * A * Hh^3)]
        have : (0:ℝ) ≤ A * Hh^3 * (1 / (s:ℝ)^2) := by positivity
        rw [div_eq_mul_one_div (160000:ℝ)]
        nlinarith
  have hk : (3:ℝ)^k₃ ≥ 1 := one_le_pow₀ (by norm_num)
  have Hk : Hh^3 ≤ Hh^(3+k₃) := pow_le_pow_right₀ H1 (by omega)
  have s2 : (1:ℝ) ≤ (s:ℝ)^2 := by
    have : (1:ℝ) ≤ s := by exact_mod_cast s1
    nlinarith
  have hQ : Q ≤ (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) := by
    refine Qle.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : A * Hh^3 ≤ 3^k₃ * (A * Hh^(3+k₃)) * (s:ℝ)^2 := by
      have a := mul_le_mul_of_nonneg_left Hk (by linarith : (0:ℝ) ≤ A)
      have b : A * Hh^(3+k₃) ≤ 3^k₃ * (A * Hh^(3+k₃)) * (s:ℝ)^2 := by
        have p : 0 ≤ A * Hh^(3+k₃) := by positivity
        nlinarith [mul_le_mul hk s2 (by norm_num) (by positivity)]
      linarith
    nlinarith
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have GMk : G (4*h) ^ k₃ ≤ 3^k₃ * Hh^k₃ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ GM0 GM k₃
  have RM : ((2*2^s : ℕ):ℝ)/((4*h : ℕ):ℝ) ≤ 2^s / h := by
    push_cast; rw [div_le_div_iff₀ (by positivity) hh']; nlinarith [pow_pos (two_pos : (0:ℝ) < 2) s]
  have hQRM : Q * (((2*2^s : ℕ):ℝ)/((4*h : ℕ):ℝ) * G (4*h) ^ k₃)
      ≤ (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) * (2^s / ((h:ℝ) * s^2)) := by
    calc Q * (((2*2^s : ℕ):ℝ)/((4*h : ℕ):ℝ) * G (4*h) ^ k₃)
        ≤ ((36*27*27*160000) * A * Hh^3 / (s:ℝ)^2) * ((2^s / h) * (3^k₃ * Hh^k₃)) := by
          gcongr
      _ = (36*27*27*160000*3^k₃) * (A * Hh^(3+k₃)) * (2^s / ((h:ℝ) * s^2)) := by
          rw [pow_add]; field_simp
  have fin := finish s1 hh (Cw := C₃) (Q := Q)
    (RM := ((2*2^s : ℕ):ℝ)/((4*h : ℕ):ℝ)) (GMk := G (4*h) ^ k₃) (E := (E:ℝ))
    (Dq := ((8*2^s : ℕ):ℝ)^(1/4:ℝ)) (K := A * Hh^(3+k₃)) (q := 36*27*27*160000*3^k₃)
    (by exact_mod_cast (g.roomh h h10).2) (by exact_mod_cast (by
        have := (g.roomh h h10).1; simpa [E] using this)) (by exact_mod_cast Epos)
    (by simpa [E] using g.tail) (by positivity) (by positivity) RM
    C0 (by positivity) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ H1)) Q0 hQ hQRM
  have inj : Set.InjOn (fun v => u + 2*v) (inner s h u : Set ℕ) := by
    intro a _ b _ e; simp only at e; omega
  have e : ∑ v ∈ inner s h u, G (arg none u v)^3 = ∑ L ∈ S, G (dist' L 0)^3 := by
    rw [sum_image inj]
    refine sum_congr rfl fun v _ => ?_
    simp [dist', arg]
  rw [e]
  refine bound.trans ?_
  convert fin using 2

/-- The outer sum `∑ G(2u+1)` over a class of u with `2u-1` prime. -/
theorem outer_sum {C₁ : ℝ} {k₁ : ℕ} (ws : WSProp 1 C₁ k₁) (C0 : 0 ≤ C₁)
    {s h r : ℕ} (g : Good s) (hh : 0 < h) (h10 : h^10 < 2^s) :
    ∑ u ∈ outer s h r, G (2*u+1)
      ≤ (1 + 2*C₁*(12*27*400*3^k₁) + C₁) * (2^s * G h^(3+k₁) / ((h:ℝ) * s^2)) := by
  set n := 2^(s/200)
  set E := 2^(s/2)
  set M := 2 * modulus s h
  set S := (outer s h r).image (fun u => 2*u + 1)
  have s1 : 1 ≤ s := by have := g.big; omega
  have P1 := Nat.one_le_two_pow (n := s)
  have lg1 : s < 2 * 2^(Nat.log 2 s) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) s
    rw [pow_succ] at this; omega
  have lg2 : 2^(Nat.log 2 s) ≤ s := Nat.pow_log_le_self 2 (by omega)
  have Mdef : M = 4*h*2^(Nat.log 2 s) := by simp only [M, modulus]; ring
  have Mpos : 0 < M := by rw [Mdef]; positivity
  have memS : ∀ w ∈ S, ∃ u ∈ outer s h r, w = 2*u + 1 := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := mem_image.mp hw; exact ⟨u, hu, rfl⟩
  have inside : ∀ w ∈ S, 2*2^s + 1 ≤ w ∧ w ≤ 2*2^s + 1 + 2*2^s := by
    intro w hw; obtain ⟨u, hu, rfl⟩ := memS w hw
    have := mem_Icc.mp (mem_filter.mp hu).1; omega
  have cong : ∀ w ∈ S, ∀ w' ∈ S, w ≡ w' [MOD M] := by
    intro w hw w' hw'
    obtain ⟨u, hu, rfl⟩ := memS w hw
    obtain ⟨u', hu', rfl⟩ := memS w' hw'
    have c : u ≡ u' [MOD modulus s h] :=
      ((mem_filter.mp hu).2.2.2).trans ((mem_filter.mp hu').2.2.2).symm
    exact (c.mul_left' 2).add_right 1
  have aff : Affine (fun w => w - 2) 1 (2*2^s + 1) := by
    intro x t hx; simp only; omega
  have room : n^32 * (M*E) ≤ 2*2^s := by
    refine le_trans ?_ (le_trans (g.room h h10) (by omega))
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    rw [Mdef]
    exact Nat.mul_le_mul_left _ lg2
  have good : ∀ w ∈ S, (w - 2).Prime ∧ n < w - 2 := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := memS w hw
    obtain ⟨hu1, -, p, -⟩ := mem_filter.mp hu
    have := mem_Icc.mp hu1
    have nl := g.n_lt
    rw [show 2*u + 1 - 2 = 2*u - 1 by omega]
    exact ⟨p, by omega⟩
  have counts := single_counts (z := 0) g.n5 Mpos (by norm_num) aff room S inside cong good
  set Q := 12 * G 1 * G M ^ 3 / Real.log (n:ℝ) with hQdef
  have Q0 : 0 ≤ Q := by
    have := G_nonneg M; have := G_nonneg 1; have := g.logpos; positivity
  have Epos : 0 < E := by positivity
  have bound := ws S 0 M E (2*2^s) (8*2^s) Q Mpos Epos Q0
    (by intro w hw; have := inside w hw; unfold dist'; omega) (by positivity)
    (card_real Mpos S inside cong) counts
  set Hh := G h
  have H1 : 1 ≤ Hh := one_le_G _
  have GM : G M ≤ 3*Hh := by
    rw [Mdef, show 4*h*2^(Nat.log 2 s) = 2^(2 + Nat.log 2 s) * h by rw [pow_add]; ring]
    exact G_two_pow_mul_le _ h
  have GM0 := G_nonneg M
  have hs' : (0:ℝ) < s := by exact_mod_cast s1
  have il := inv_log g
  have Qle : Q ≤ (12*27*400) * Hh^3 / (s:ℝ) := by
    rw [hQdef, G_one]
    have e1 : (12:ℝ) * 1 * G M ^ 3 / Real.log (n:ℝ) = 12 * G M ^ 3 * (1 / Real.log (n:ℝ)) := by ring
    rw [e1]
    calc _ ≤ 12 * (3*Hh)^3 * (400 / (s:ℝ)) := by gcongr
      _ = _ := by ring
  have hk : (3:ℝ)^k₁ ≥ 1 := one_le_pow₀ (by norm_num)
  have Hk : Hh^3 ≤ Hh^(3+k₁) := pow_le_pow_right₀ H1 (by omega)
  have s1' : (1:ℝ) ≤ s := by exact_mod_cast s1
  have hQ : Q ≤ (12*27*400*3^k₁) * Hh^(3+k₁) := by
    refine Qle.trans ?_
    rw [div_le_iff₀ hs']
    have p : 0 ≤ Hh^(3+k₁) := by positivity
    nlinarith [mul_le_mul hk s1' (by norm_num) (by positivity)]
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have GMk : G M ^ k₁ ≤ 3^k₁ * Hh^k₁ := by
    rw [← mul_pow]; exact pow_le_pow_left₀ GM0 GM k₁
  have Mge : (2:ℝ) * h * s ≤ (M:ℝ) := by
    rw [Mdef]; push_cast
    have : (s:ℝ) ≤ 2 * 2^(Nat.log 2 s) := by exact_mod_cast lg1.le
    nlinarith
  have RMs : ((2*2^s : ℕ):ℝ)/(M:ℝ) ≤ 2^s / (h * s) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) s]
  have RM : ((2*2^s : ℕ):ℝ)/(M:ℝ) ≤ 2^s / h := by
    refine RMs.trans ?_
    rw [div_le_div_iff₀ (by positivity) hh']
    have := mul_le_mul_of_nonneg_left s1' (by positivity : (0:ℝ) ≤ 2^s * h)
    nlinarith
  have hQRM : Q * (((2*2^s : ℕ):ℝ)/(M:ℝ) * G M ^ k₁)
      ≤ (12*27*400*3^k₁) * Hh^(3+k₁) * (2^s / ((h:ℝ) * s^2)) := by
    calc Q * (((2*2^s : ℕ):ℝ)/(M:ℝ) * G M ^ k₁)
        ≤ ((12*27*400) * Hh^3 / (s:ℝ)) * ((2^s / (h * s)) * (3^k₁ * Hh^k₁)) := by
          gcongr
      _ = (12*27*400*3^k₁) * Hh^(3+k₁) * (2^s / ((h:ℝ) * s^2)) := by
          rw [pow_add]; field_simp
  have fin := finish s1 hh (Cw := C₁) (Q := Q)
    (RM := ((2*2^s : ℕ):ℝ)/(M:ℝ)) (GMk := G M ^ k₁) (E := (E:ℝ))
    (Dq := ((8*2^s : ℕ):ℝ)^(1/4:ℝ)) (K := Hh^(3+k₁)) (q := 12*27*400*3^k₁)
    (by exact_mod_cast (g.roomh h h10).2) (by exact_mod_cast (by
        have := (g.roomh h h10).1; simpa [E] using this)) (by exact_mod_cast Epos)
    (by simpa [E] using g.tail) (by positivity) (by positivity) RM
    C0 (by positivity) (one_le_pow₀ H1) Q0 hQ hQRM
  have inj : Set.InjOn (fun u => 2*u + 1) (outer s h r : Set ℕ) := by
    intro a _ b _ e; simp only at e; omega
  have e : ∑ u ∈ outer s h r, G (2*u+1) = ∑ w ∈ S, G (dist' w 0)^1 := by
    rw [sum_image inj]
    refine sum_congr rfl fun v _ => ?_
    simp [dist']
  rw [e]
  refine bound.trans ?_
  convert fin using 2

/-- Young 2612.08633, Lemma 5.2 as used in Section 6: the weighted sieve
bounds of `Young.Sieve.WeightedSieves`. -/
theorem weightedSieves : WeightedSieves := by
  obtain ⟨C₁, k₁, hC₁, ws₁⟩ := weighted_sum 1
  obtain ⟨C₃, k₃, hC₃, ws₃⟩ := weighted_sum 3
  set c₁ := 1 + 2*C₁*(12*27*400*3^k₁) + C₁
  set c₃ := 1 + 2*C₃*(36*27*27*160000*3^k₃) + C₃
  have c1 : 0 < c₁ := by positivity
  have c3 : 0 < c₃ := by positivity
  refine ⟨c₁ + c₃, 3 + k₁ + k₃, by positivity, ?_⟩
  filter_upwards [eventually_good] with s g
  intro h hh h10 r _ _ odd
  have s1 : 1 ≤ s := by have := g.big; omega
  have H1 : 1 ≤ G h := one_le_G _
  have hpos : (0:ℝ) < (h:ℝ) * s^2 := by
    have : (0:ℝ) < h := by exact_mod_cast hh
    have : (0:ℝ) < s := by exact_mod_cast s1
    positivity
  have P0 : (0:ℝ) < 2^s := by positivity
  have mono (j : ℕ) (hj : j ≤ 3 + k₁ + k₃) (c : ℝ) (hc : 0 ≤ c) (hcle : c ≤ c₁ + c₃) :
      c * (2^s * G h^j / ((h:ℝ) * s^2)) ≤ factor s h (c₁ + c₃) (3 + k₁ + k₃) := by
    have Hj : G h^j ≤ G h^(3 + k₁ + k₃) := pow_le_pow_right₀ H1 hj
    calc c * (2^s * G h^j / ((h:ℝ) * s^2))
        ≤ (c₁ + c₃) * (2^s * G h^(3 + k₁ + k₃) / ((h:ℝ) * s^2)) :=
          mul_le_mul hcle (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hj P0.le)
            hpos.le) (by positivity) (by positivity)
      _ = _ := by unfold factor; ring
  refine ⟨(outer_sum ws₁ hC₁.le g hh h10).trans
    (mono _ (by omega) _ c1.le (by linarith)), ?_⟩
  intro u hu b hb
  have A0 := G_nonneg (2*u+1)
  have reshape : ∀ j : ℕ, c₃ * (2^s * (G (2*u+1) * G h^j) / ((h:ℝ) * s^2))
      = c₃ * (2^s * G h^j / ((h:ℝ) * s^2)) * G (2*u+1) := fun j => by ring
  cases b with
  | none =>
    refine (inner_none ws₃ hC₃.le g hh h10 odd hu).trans ?_
    rw [reshape]
    exact mul_le_mul_of_nonneg_right (mono _ (by omega) _ c3.le (by linarith)) A0
  | some w =>
    refine (inner_some ws₃ hC₃.le g hh h10 odd hu (hb w rfl)).trans ?_
    rw [reshape]
    exact mul_le_mul_of_nonneg_right (mono _ (by omega) _ c3.le (by linarith)) A0

end Young.Sieve
