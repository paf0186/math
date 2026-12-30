/- Source: claude-review-four, Young/Review/RepCount.lean. -/
import WithBV.Review.Lemma51
import WithBV.Four.RepPairs
import WithBV.Four.Young52
import Young.SieveWeight

/-!
# Counting `(q, q')` with `qL - q'L' = k` (four-density.tex Section 3)

For `k != 0` the weighted count `N(L, L', k)` of prime pairs is
`<< (X g / Y^2) G(L L' k)`, `g = (L, L')`, from Young's Lemma 5.1 (`j = 2`)
on the progression of solutions.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

abbrev YoungLemma51Two := _root_.Review.Published.YoungLemma51Two

theorem youngLemma51Two : YoungLemma51Two := Young.Sieve.youngLemma51Two

/-- Prime pairs with `qL - q'L' = k`. -/
noncomputable def Pk (Q : ℝ) (L L' : ℕ) (k : ℤ) : Finset (ℕ × ℕ) :=
  ((Q8 Q) ×ˢ (Q8 Q)).filter fun qq => (qq.1:ℤ) * L - qq.2 * L' = k ∧ qq.1.Prime ∧ qq.2.Prime

theorem Q8_range {Q : ℝ} {q : ℕ} (hq : q ∈ Q8 Q) : Q/10 ≤ q ∧ (q:ℝ) ≤ Q/3 := by
  obtain ⟨h1, -⟩ := mem_filter.mp hq
  obtain ⟨-, a, b, -⟩ := mem_filter.mp h1
  exact ⟨a, b⟩

theorem N2_le_card {Q : ℝ} (hQ : 1 ≤ Q) (L L' : ℕ) (k : ℤ) :
    N2 Q L L' k ≤ log Q ^ 2 * (Pk Q L L' k).card := by
  have lq : ∀ q ∈ Q8 Q, lam q ≤ log Q := fun q hq =>
    lam_le hQ (by linarith [(Q8_range hq).2])
  have step : ∀ q ∈ Q8 Q, ∀ q' ∈ Q8 Q,
      (if (q:ℤ) * L - q' * L' = k then lam q * lam q' else 0) ≤
        if ((q:ℤ) * L - q' * L' = k ∧ q.Prime ∧ q'.Prime) then log Q ^ 2 else 0 := by
    intro q hq q' hq'
    by_cases hc : (q:ℤ) * L - q' * L' = k
    · rw [if_pos hc]
      by_cases hp : q.Prime ∧ q'.Prime
      · rw [if_pos ⟨hc, hp⟩, sq]
        exact mul_le_mul (lq q hq) (lq q' hq') (lam_nonneg _) (log_nonneg hQ)
      · rw [if_neg (fun h => hp h.2)]
        unfold lam
        by_cases h1 : q.Prime
        · rw [if_neg (fun h => hp ⟨h1, h⟩)]; simp
        · rw [if_neg h1]; simp
    · rw [if_neg hc, if_neg (fun h => hc h.1)]
  calc N2 Q L L' k ≤ ∑ q ∈ Q8 Q, ∑ q' ∈ Q8 Q,
        (if ((q:ℤ) * L - q' * L' = k ∧ q.Prime ∧ q'.Prime) then log Q ^ 2 else 0) :=
        sum_le_sum fun q hq => sum_le_sum fun q' hq' => step q hq q' hq'
    _ = _ := by
        rw [← sum_product (s := Q8 Q) (t := Q8 Q)
          (f := fun qq : ℕ × ℕ => if ((qq.1:ℤ) * L - qq.2 * L' = k ∧ qq.1.Prime ∧ qq.2.Prime)
            then log Q ^ 2 else 0)]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        rfl

/-- The pairs inject into the progression `q = q0 + a1 x`, `q' = q0' + a2 x`. -/
theorem card_le_prog {Q : ℝ} {L L' : ℕ} {k : ℤ} (hL : 0 < L) (hL' : 0 < L')
    {q0 q0' : ℕ} (h0 : (q0, q0') ∈ Pk Q L L' k) :
    let g := Nat.gcd L L'
    let a1 : ℤ := ((L'/g : ℕ) : ℤ)
    let a2 : ℤ := ((L/g : ℕ) : ℤ)
    let s : ℤ := (-(q0:ℤ)) / a1
    let M : ℕ := ⌊Q / a1⌋₊ + 2
    (M : ℝ) ^ (1/100:ℝ) < Q/10 →
    (Pk Q L L' k).card ≤ ((Ico s (s + M)).filter fun x =>
        (a1 * x + q0).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + q0 ∧
        (a2 * x + q0').natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a2 * x + q0').card := by
  intro g a1 a2 s M hM
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ hL
  have eL : (L:ℤ) = g * a2 := by
    simp only [a2]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left L L')).symm
  have eL' : (L':ℤ) = g * a1 := by
    simp only [a1]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right L L')).symm
  have a1p : 0 < a1 := by
    have : (0:ℤ) < L' := by exact_mod_cast hL'
    rw [eL'] at this
    exact pos_of_mul_pos_right this (by positivity)
  have cop : IsCoprime a1 a2 := by
    simp only [a1, a2]
    exact Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd g0).symm
  obtain ⟨-, hk0, -, -⟩ := mem_filter.mp h0
  -- every pair lies on the progression
  have prog : ∀ qq ∈ Pk Q L L' k, a1 ∣ (qq.1:ℤ) - q0 ∧
      a2 * (((qq.1:ℤ) - q0) / a1) = (qq.2:ℤ) - q0' := by
    intro qq hqq
    obtain ⟨-, hk, -, -⟩ := mem_filter.mp hqq
    have e : (g:ℤ) * (((qq.1:ℤ) - q0) * a2) = g * (((qq.2:ℤ) - q0') * a1) := by
      have : ((qq.1:ℤ) - q0) * L = ((qq.2:ℤ) - q0') * L' := by linear_combination hk - hk0
      rw [eL, eL'] at this; linear_combination this
    have e2 := mul_left_cancel₀ (by exact_mod_cast g0.ne' : (g:ℤ) ≠ 0) e
    have d : a1 ∣ ((qq.1:ℤ) - q0) := cop.dvd_of_dvd_mul_right ⟨(qq.2:ℤ) - q0', by linarith⟩
    refine ⟨d, ?_⟩
    obtain ⟨x, hx⟩ := d
    rw [hx, Int.mul_ediv_cancel_left _ a1p.ne']
    have : a1 * (a2 * x) = a1 * ((qq.2:ℤ) - q0') := by rw [hx] at e2; linear_combination e2
    exact mul_left_cancel₀ a1p.ne' this
  refine card_le_card_of_injOn (fun qq => ((qq.1:ℤ) - q0) / a1) ?_ ?_
  · intro qq hqq
    have hqq' := hqq
    obtain ⟨d, e2⟩ := prog qq hqq
    obtain ⟨hm, -, hp1, hp2⟩ := mem_filter.mp hqq'
    obtain ⟨m1, m2⟩ := mem_product.mp hm
    obtain ⟨r1, r1'⟩ := Q8_range m1
    obtain ⟨r2, -⟩ := Q8_range m2
    show ((qq.1:ℤ) - q0) / a1 ∈ _
    set x := ((qq.1:ℤ) - q0) / a1
    have ax : a1 * x = (qq.1:ℤ) - q0 := Int.mul_ediv_cancel' d
    have v1 : a1 * x + q0 = qq.1 := by rw [ax]; ring
    have v2 : a2 * x + q0' = qq.2 := by rw [e2]; ring
    have v1r : (a1:ℝ) * x + q0 = qq.1 := by exact_mod_cast v1
    have v2r : (a2:ℝ) * x + q0' = qq.2 := by exact_mod_cast v2
    refine mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_Ico]
      constructor
      · have h1 : s * a1 ≤ -(q0:ℤ) := Int.ediv_mul_le _ a1p.ne'
        have : a1 * s ≤ a1 * x := by
          rw [ax]; have : (0:ℤ) ≤ qq.1 := by positivity
          linarith
        exact le_of_mul_le_mul_left this a1p
      · have h1 : -(q0:ℤ) < (s + 1) * a1 := Int.lt_ediv_add_one_mul_self _ a1p
        have h2 : a1 * (x - s - 1) < qq.1 := by linear_combination ax + h1
        have h3 : ((a1 * (x - s - 1) : ℤ) : ℝ) < qq.1 := by exact_mod_cast h2
        push_cast at h3
        have a1r : (0:ℝ) < a1 := by exact_mod_cast a1p
        have h4 : ((x:ℝ) - s - 1) < Q / a1 := by
          rw [lt_div_iff₀ a1r]; nlinarith
        have h5 : Q / a1 < ⌊Q / a1⌋₊ + 1 := Nat.lt_floor_add_one _
        have : (x:ℝ) < s + M := by simp only [M]; push_cast; linarith
        exact_mod_cast this
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [v1]; simpa using hp1
      · rw [v1r]; linarith
      · rw [v2]; simpa using hp2
      · rw [v2r]; linarith
  · intro p1 h1 p2 h2 heq
    obtain ⟨d1, -⟩ := prog p1 h1
    obtain ⟨d2, -⟩ := prog p2 h2
    obtain ⟨-, k1, -, -⟩ := mem_filter.mp h1
    obtain ⟨-, k2, -, -⟩ := mem_filter.mp h2
    simp only at heq
    have e1 : (p1.1:ℤ) = p2.1 := by
      have := congrArg (a1 * ·) heq
      simp only [Int.mul_ediv_cancel' d1, Int.mul_ediv_cancel' d2] at this
      linarith
    have e2 : (p1.2:ℤ) * L' = p2.2 * L' := by rw [e1] at k1; linarith
    have e2' : (p1.2:ℤ) = p2.2 := mul_right_cancel₀ (by exact_mod_cast hL'.ne') e2
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2')

theorem Pk_dvd {Q : ℝ} {L L' : ℕ} {k : ℤ} {qq : ℕ × ℕ} (h : qq ∈ Pk Q L L' k) :
    ((Nat.gcd L L' : ℕ) : ℤ) ∣ k := by
  obtain ⟨-, hk, -, -⟩ := mem_filter.mp h
  rw [← hk]
  exact dvd_sub (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_left L L') _)
    (dvd_mul_of_dvd_right (by exact_mod_cast Nat.gcd_dvd_right L L') _)

set_option maxHeartbeats 1000000 in
/-- `N(L, L', k) <= 2 C (Q g / Y) G(L L' k)` for `k != 0`. -/
theorem N2_le_lemma51 {C : ℝ} (C0 : 0 < C)
    (hC : ∀ (a1 b1 a2 b2 s : ℤ) (M : ℕ), 0 < a1 → 0 < a2 →
      a1 * b2 - a2 * b1 ≠ 0 → 2 ≤ M →
      (((Ico s (s + M)).filter fun x =>
        (a1 * x + b1).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a1 * x + b1 ∧
        (a2 * x + b2).natAbs.Prime ∧ (M : ℝ) ^ (1 / 100 : ℝ) < a2 * x + b2).card : ℝ) ≤
      C * ((M : ℝ) / Real.log M ^ 2) * Gf (a1 * a2 * (a1 * b2 - a2 * b1)).natAbs)
    {Y Q : ℝ} (hY : 1 ≤ Y) (hQ : 64 * Y^2 ≤ Q) (hQ2 : (Q + 2) ^ (1/100:ℝ) < Q/10)
    {L L' : ℕ} (hL : L ∈ Ls8 Y) (hL' : L' ∈ Ls8 Y) {k : ℤ} (hk : k ≠ 0) :
    N2 Q L L' k ≤ 2 * C * (Q * Nat.gcd L L' / Y) * Gf ((L:ℤ) * L' * k).natAbs := by
  have Q1 : 1 ≤ Q := by nlinarith
  have rL := (mem_filter.mp (mem_filter.mp hL).1).2
  have rL' := (mem_filter.mp (mem_filter.mp hL').1).2
  have L0 : 0 < L := by have : (0:ℝ) < L := by linarith [rL.1]
                        exact_mod_cast this
  have L0' : 0 < L' := by have : (0:ℝ) < L' := by linarith [rL'.1]
                          exact_mod_cast this
  have Gn : 0 ≤ Gf ((L:ℤ) * L' * k).natAbs := Gf_nonneg _
  have rhs0 : 0 ≤ 2 * C * (Q * Nat.gcd L L' / Y) * Gf ((L:ℤ) * L' * k).natAbs := by positivity
  rcases (Pk Q L L' k).eq_empty_or_nonempty with he | ⟨⟨q0, q0'⟩, h0⟩
  · have := N2_le_card Q1 L L' k
    rw [he, card_empty] at this; simp at this; linarith
  have hcard := card_le_prog (Q := Q) L0 L0' h0
  set g := Nat.gcd L L' with hg
  set a1 : ℤ := ((L'/g : ℕ) : ℤ) with ha1
  set a2 : ℤ := ((L/g : ℕ) : ℤ) with ha2
  set M : ℕ := ⌊Q / a1⌋₊ + 2 with hM
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ L0
  have eL : (L:ℤ) = g * a2 := by
    rw [ha2]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left L L')).symm
  have eL' : (L':ℤ) = g * a1 := by
    rw [ha1]; exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right L L')).symm
  have a1p : 0 < a1 := by
    have : (0:ℤ) < L' := by exact_mod_cast L0'
    rw [eL'] at this; exact pos_of_mul_pos_right this (by positivity)
  have a2p : 0 < a2 := by
    have : (0:ℤ) < L := by exact_mod_cast L0
    rw [eL] at this; exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨-, hk0, -, -⟩ := mem_filter.mp h0
  have det : (g:ℤ) * (a1 * q0' - a2 * q0) = -k := by rw [← hk0, eL, eL']; ring
  have det0 : a1 * (q0':ℤ) - a2 * q0 ≠ 0 := by
    intro h; rw [h, mul_zero] at det; exact hk (by linarith)
  -- sizes
  have a1r : (1:ℝ) ≤ a1 := by exact_mod_cast a1p
  have gr : (1:ℝ) ≤ g := by exact_mod_cast g0
  have a1g : (L':ℝ) = g * a1 := by exact_mod_cast eL'
  have Y0 : 0 < Y := by linarith
  have qa : Q / a1 = Q * g / L' := by
    rw [a1g]; field_simp
  have qa_lo : Q / (8*Y) ≤ Q / a1 := by
    have : (a1:ℝ) ≤ 8 * Y := by nlinarith [rL'.2.1]
    exact div_le_div_of_nonneg_left (by linarith) (by linarith) this
  have sq8 : 8 * Y ≤ √Q := by
    rw [le_sqrt (by positivity) (by linarith)]; nlinarith
  have sQ : √Q ≤ Q / (8*Y) := by
    rw [le_div_iff₀ (by positivity)]
    calc √Q * (8*Y) ≤ √Q * √Q := mul_le_mul_of_nonneg_left sq8 (sqrt_nonneg _)
      _ = Q := mul_self_sqrt (by linarith)
  have Mr : (M:ℝ) = ⌊Q / a1⌋₊ + 2 := by rw [hM, Nat.cast_add, Nat.cast_ofNat]
  have Ma : (M:ℝ) ≤ Q / a1 + 2 := by
    rw [Mr]; linarith [Nat.floor_le (div_nonneg (by linarith : 0 ≤ Q) (by linarith : (0:ℝ) ≤ a1))]
  have Mb : Q / a1 ≤ M := by
    rw [Mr]; linarith [Nat.lt_floor_add_one (Q / a1)]
  have two : (2:ℝ) ≤ Q / a1 := by
    have : (8:ℝ) ≤ √Q := by nlinarith
    linarith
  have M2 : 2 ≤ M := by rw [hM]; omega
  have Mup : (M:ℝ) ≤ 2 * (Q / a1) := by linarith
  have Mlow : √Q ≤ M := by linarith
  have lQ : 0 < log Q := log_pos (by nlinarith)
  have lM : log Q / 2 ≤ log M := by
    have : log √Q ≤ log M := log_le_log (sqrt_pos.mpr (by linarith)) Mlow
    rwa [log_sqrt (by linarith)] at this
  have Mroot : (M:ℝ) ^ (1/100:ℝ) < Q/10 := by
    refine lt_of_le_of_lt (rpow_le_rpow (by positivity) ?_ (by norm_num)) hQ2
    have : Q / a1 ≤ Q := div_le_self (by linarith) a1r
    linarith
  have hc := hcard Mroot
  have hY51 := hC a1 q0 a2 q0' ((-(q0:ℤ)) / a1) M a1p a2p det0 M2
  -- `G(K) <= G(L L' k)`
  have GK : Gf (a1 * a2 * (a1 * q0' - a2 * q0)).natAbs ≤ Gf ((L:ℤ) * L' * k).natAbs := by
    have dv : a1 * a2 * (a1 * q0' - a2 * q0) ∣ (L:ℤ) * L' * k :=
      ⟨-(g:ℤ)^3, by rw [eL, eL']; linear_combination ((g:ℤ)^2 * a1 * a2) * det⟩
    have nz : ((L:ℤ) * L' * k).natAbs ≠ 0 := by
      rw [Int.natAbs_ne_zero]; exact mul_ne_zero (by positivity) hk
    exact Young.Sieve.G_le_of_dvd (Int.natAbs_dvd_natAbs.mpr dv) nz
  have Mlog : (M:ℝ) / log M ^ 2 ≤ 2 * (Q / a1) / (log Q ^ 2 / 4) := by
    have : log Q ^ 2 / 4 ≤ log M ^ 2 := by nlinarith
    exact div_le_div₀ (by positivity) Mup (by positivity) this
  have Pc : ((Pk Q L L' k).card : ℝ) ≤ C * (2 * (Q / a1) / (log Q ^ 2 / 4)) * Gf ((L:ℤ) * L' * k).natAbs := by
    calc ((Pk Q L L' k).card : ℝ) ≤ _ := by exact_mod_cast hc
      _ ≤ _ := hY51
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left Mlog C0.le) GK (Gf_nonneg _) (by positivity)
  have qa2 : Q / a1 ≤ Q * g / (7 * Y) := by
    rw [qa]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) rL'.1
  calc N2 Q L L' k ≤ log Q ^ 2 * (Pk Q L L' k).card := N2_le_card Q1 L L' k
    _ ≤ log Q ^ 2 * (C * (2 * (Q / a1) / (log Q ^ 2 / 4)) * Gf ((L:ℤ) * L' * k).natAbs) :=
        mul_le_mul_of_nonneg_left Pc (by positivity)
    _ = 8 * C * (Q / a1) * Gf ((L:ℤ) * L' * k).natAbs := by field_simp; ring
    _ ≤ 8 * C * (Q * g / (7 * Y)) * Gf ((L:ℤ) * L' * k).natAbs := by gcongr
    _ ≤ _ := by
        rw [show Q * g / (7 * Y) = (Q * g / Y) / 7 by field_simp]
        have : 0 ≤ Q * g / Y := by positivity
        nlinarith [mul_nonneg (mul_nonneg C0.le this) Gn]

end Young.Review
