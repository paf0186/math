/- Source: claude-young-review, Review/Almost/QPair.lean. -/
import WithBV.Review.Almost.QPairAux
import WithBV.Review.Almost.ReplaceOf
import WithBV.Review.Published

/-!
# The q-pair count from Young's Lemma 5.1 (almost.tex Section 3)

For `L, L'` in range and `h != 0`, the weighted number of prime pairs
`q, q'` with `qL - q'L' = 2h` in the `q` range and class is
`<< (X g/(Delta Y^2)) 1[g | h] G(L L' h)`: the solutions lie on one line of
slopes `2 Delta L'/g`, `2 Delta L/g` (QParam), of index length
`asymp X g/(Delta Y^2)`, and Lemma 5.1 bounds the prime pairs on it.
-/

open Finset Real Filter

namespace Review.Almost

theorem Δ_eq_pow (X : ℕ) : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩

theorem odd_of_Lset {X L : ℕ} (hL : L ∈ Lset X) : Odd L := by
  classical exact (mem_filter.mp hL).2.2.2

/-- Step 1: `N <= (log(2X+1))^2 #P`. -/
theorem Nq_le_card (X L L' : ℕ) (h : ℤ) :
    Nq X L L' h ≤ log ((2 * X + 1 : ℕ) : ℝ) ^ 2 *
      (((qset X ×ˢ qset X).filter fun p : ℕ × ℕ =>
        p.1.Prime ∧ p.2.Prime ∧ (p.1 * L : ℤ) - p.2 * L' = 2 * h).card : ℝ) := by
  classical
  set lg := log ((2 * X + 1 : ℕ) : ℝ)
  have lamb : ∀ q ∈ qset X, lam q ≤ lg := fun q hq =>
    lam_le_of (le_of_lt (mem_range.mp (mem_filter.mp hq).1))
  unfold Nq Expand.N
  rw [← sum_product' (f := fun (q q' : ℕ) =>
    if ((q : ℤ) * L : ℤ) - (q' : ℤ) * L' = 2 * h then lam q * lam q' else 0)]
  rw [card_filter, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hp1, hp2⟩ := mem_product.mp hp
  by_cases e : (p.1 * L : ℤ) - p.2 * L' = 2 * h
  · by_cases pr : p.1.Prime ∧ p.2.Prime
    · simp only [e, pr, and_self, if_true, Nat.cast_one, mul_one]
      rw [sq]
      exact mul_le_mul (lamb _ hp1) (lamb _ hp2) (lam_nonneg _)
        ((lam_nonneg _).trans (lamb _ hp1))
    · have : lam p.1 * lam p.2 = 0 := by
        by_contra hne
        exact pr ⟨prime_of_lam_ne (left_ne_zero_of_mul hne),
          prime_of_lam_ne (right_ne_zero_of_mul hne)⟩
      simp only [e, if_true, this]
      positivity
  · simp only [e, if_false, and_false, Nat.cast_zero, mul_zero, le_refl]

set_option maxHeartbeats 1000000 in
/-- almost.tex Section 3: the q-pair count from Young's Lemma 5.1. -/
theorem qpair (y51 : Review.Published.YoungLemma51Two) : QPair := by
  obtain ⟨C, hC, hy⟩ := y51
  refine ⟨12 * C, by positivity, ?_⟩
  filter_upwards [ev_qpair_size, ev_Y_sq, eventually_ge_atTop 1] with X hsz hY hX1
  intro L hL L' hL' h hh
  classical
  set lg := log ((2 * X + 1 : ℕ) : ℝ)
  set P := (qset X ×ˢ qset X).filter fun p : ℕ × ℕ =>
    p.1.Prime ∧ p.2.Prime ∧ (p.1 * L : ℤ) - p.2 * L' = 2 * h
  have step1 : Nq X L L' h ≤ lg ^ 2 * (P.card : ℝ) := Nq_le_card X L L' h
  have Yp := Y_pos X
  have Δp : (0 : ℝ) < Δ X := by exact_mod_cast Δ_pos X
  have Xr1 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have sq1 : (1 : ℝ) ≤ sqrt (2 * X + 1) := one_le_sqrt.mpr (by linarith)
  have Y1 : (1 : ℝ) ≤ Y X := by unfold Y; exact one_le_exp (rpow_nonneg (log_natCast_nonneg X) _)
  have Δ1 : (1 : ℝ) ≤ Δ X := by exact_mod_cast Δ_pos X
  have bigX : 1000 * (Δ X : ℝ) * Y X ^ 2 ≤ X := by
    have : 1000 * (Δ X : ℝ) * Y X ^ 2 * 1 ≤ 1000 * (Δ X : ℝ) * Y X ^ 2 * sqrt (2 * X + 1) :=
      mul_le_mul_of_nonneg_left sq1 (by positivity)
    linarith
  have hLpos := Lset_pos hL
  have hL'pos := Lset_pos hL'
  set g := Nat.gcd L L'
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ hLpos
  have Gn : 0 ≤ Review.Elementary.G (L * L' * h.natAbs) := by
    linarith [Review.Elementary.one_le_G (L * L' * h.natAbs)]
  rcases P.eq_empty_or_nonempty with hP | ⟨⟨q1, q1'⟩, hp1⟩
  · rw [hP, card_empty, Nat.cast_zero, mul_zero] at step1
    refine step1.trans ?_
    have := Acap_nonneg L L' h
    positivity
  obtain ⟨hq1m, pq1, pq1', e1⟩ := mem_filter.mp hp1
  obtain ⟨hq1, hq1'⟩ := mem_product.mp hq1m
  -- the modulus D = 2 Delta = 2^(c+1) and the line
  obtain ⟨c, hc⟩ := Δ_eq_pow X
  set D := 2 * Δ X
  have hD : D = 2 ^ (c + 1) := by simp only [D, hc, pow_succ]; ring
  set l := L / g
  set l' := L' / g
  have dl : l ∣ L := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left L L')
  have dl' : l' ∣ L' := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right L L')
  have hLg : L = g * l := (Nat.mul_div_cancel' (Nat.gcd_dvd_left L L')).symm
  have hLg' : L' = g * l' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right L L')).symm
  have oL' := odd_of_Lset hL'
  have ol' : Odd l' := oL'.of_dvd_nat dl'
  have og : Odd g := (odd_of_Lset hL).of_dvd_nat (Nat.gcd_dvd_left L L')
  have copD : Nat.Coprime D l' := by
    rw [hD]; exact (Nat.coprime_two_left.mpr ol').pow_left _
  have lpos : 0 < l := Nat.div_pos (Nat.gcd_le_left _ hLpos) gpos
  have l'pos : 0 < l' := Nat.div_pos (Nat.gcd_le_right _ hL'pos) gpos
  set s : ℕ := D * l'
  set a2 : ℕ := D * l
  have D0 : 0 < D := Nat.mul_pos (by norm_num) (Δ_pos X)
  have spos : 0 < s := Nat.mul_pos D0 l'pos
  have a2pos : 0 < a2 := Nat.mul_pos D0 lpos
  -- each solution lies on the line
  have online : ∀ p ∈ P, (p.1 : ℤ) = q1 + s * (((p.1 : ℤ) - q1) / s) ∧
      (p.2 : ℤ) = q1' + a2 * (((p.1 : ℤ) - q1) / s) := by
    intro p hp
    obtain ⟨hpm, -, -, ep⟩ := mem_filter.mp hp
    obtain ⟨hp1q, -⟩ := mem_product.mp hpm
    have m1 := (mem_filter.mp hp1q).2.2.2
    have m2 := (mem_filter.mp hq1).2.2.2
    have dq : (D : ℤ) ∣ (p.1 : ℤ) - q1 := by
      have a : (D : ℤ) ∣ (p.1 : ℤ) + 3 := by exact_mod_cast Nat.dvd_of_mod_eq_zero m1
      have b : (D : ℤ) ∣ (q1 : ℤ) + 3 := by exact_mod_cast Nat.dvd_of_mod_eq_zero m2
      have := dvd_sub a b; ring_nf at this ⊢; simpa [sub_eq_add_neg, add_comm] using this
    obtain ⟨t, ht1, ht2⟩ := QParam.line L L' D hLpos hL'pos copD p.1 q1 p.2 q1'
      (by rw [ep, e1]) dq
    have hst : ((p.1 : ℤ) - q1) / s = t := by
      rw [ht1]; simp only [add_sub_cancel_left]
      exact Int.mul_ediv_cancel_left t (by exact_mod_cast spos.ne')
    rw [hst]
    exact ⟨ht1, ht2⟩
  -- the index interval
  set Qv := Q X
  have Qpos : 0 < Qv := by unfold Qv Q; positivity
  set W : ℝ := (Qv / 3 - Qv / 10) / s
  have W0 : 0 ≤ W := by
    unfold W
    have : (0 : ℝ) < s := by exact_mod_cast spos
    exact div_nonneg (by linarith) this.le
  set t0 : ℤ := ⌈(Qv / 10 - q1) / (s : ℝ)⌉
  set Mlen : ℕ := ⌊W⌋₊ + 2
  set T := (Ico t0 (t0 + Mlen)).filter fun t : ℤ =>
    ((s : ℤ) * t + q1).natAbs.Prime ∧ (Mlen : ℝ) ^ (1 / 100 : ℝ) < (s : ℤ) * t + q1 ∧
    ((a2 : ℤ) * t + q1').natAbs.Prime ∧ (Mlen : ℝ) ^ (1 / 100 : ℝ) < (a2 : ℤ) * t + q1'
  -- Mlen is much smaller than Q
  have sR : (1 : ℝ) ≤ s := by exact_mod_cast spos
  have Mle : (Mlen : ℝ) ≤ W + 2 := by
    have := Nat.floor_le W0; push_cast [Mlen]; linarith
  have Q1000 : 1000 ≤ Qv := by
    unfold Qv Q; rw [le_div_iff₀ Yp]; nlinarith
  have Mroot : (Mlen : ℝ) ^ (1 / 100 : ℝ) < Qv / 10 := by
    have WQ : W ≤ Qv := by
      unfold W; rw [div_le_iff₀ (by linarith)]; nlinarith
    have M1 : (1 : ℝ) ≤ Mlen := by push_cast [Mlen]; linarith [Nat.cast_nonneg (α := ℝ) ⌊W⌋₊]
    calc (Mlen : ℝ) ^ (1 / 100 : ℝ) ≤ (Mlen : ℝ) ^ (1 / 2 : ℝ) :=
          rpow_le_rpow_of_exponent_le M1 (by norm_num)
      _ ≤ (2 * Qv) ^ (1 / 2 : ℝ) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ < Qv / 10 := by
          rw [← sqrt_eq_rpow, sqrt_lt' (by positivity)]
          nlinarith
  have qlo : ∀ q ∈ qset X, Qv / 10 ≤ q := fun q hq => (mem_filter.mp hq).2.1
  have qhi : ∀ q ∈ qset X, (q : ℝ) ≤ Qv / 3 := fun q hq => (mem_filter.mp hq).2.2.1
  -- P injects into T
  have card : P.card ≤ T.card := by
    apply card_le_card_of_injOn (fun p => ((p.1 : ℤ) - q1) / s)
    · intro p hp
      obtain ⟨o1, o2⟩ := online p hp
      obtain ⟨hpm, pp1, pp2, -⟩ := mem_filter.mp hp
      obtain ⟨hpa, hpb⟩ := mem_product.mp hpm
      set t := ((p.1 : ℤ) - q1) / s
      have sR0 : (0 : ℝ) < s := by linarith
      have tR : (p.1 : ℝ) = q1 + s * t := by exact_mod_cast o1
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · apply Int.ceil_le.mpr
        rw [div_le_iff₀ sR0]; have := qlo _ hpa; linarith
      · have up : (t : ℝ) ≤ (Qv / 3 - q1) / s := by
          rw [le_div_iff₀ sR0]; have := qhi _ hpa; linarith
        have lo : (Qv / 10 - q1) / (s : ℝ) ≤ t0 := Int.le_ceil _
        have diff : ((t - t0 : ℤ) : ℝ) ≤ W := by
          push_cast; unfold W
          have : (Qv / 3 - q1) / (s : ℝ) - (Qv / 10 - q1) / s = (Qv / 3 - Qv / 10) / s := by ring
          linarith
        have := Nat.lt_floor_add_one W
        have : ((t - t0 : ℤ) : ℝ) < ((Mlen : ℤ) : ℝ) := by
          push_cast [Mlen] at diff ⊢; linarith
        have : t - t0 < (Mlen : ℤ) := by exact_mod_cast this
        linarith
      · have e : (s : ℤ) * t + q1 = p.1 := by linarith
        rw [e]; simpa using pp1
      · have e : ((s : ℤ) : ℝ) * t + ((q1 : ℤ) : ℝ) = p.1 := by
          have : (s : ℤ) * t + q1 = p.1 := by linarith
          exact_mod_cast this
        push_cast at e ⊢; have := qlo _ hpa; linarith
      · have e : (a2 : ℤ) * t + q1' = p.2 := by linarith
        rw [e]; simpa using pp2
      · have e : ((a2 : ℤ) : ℝ) * t + ((q1' : ℤ) : ℝ) = p.2 := by
          have : (a2 : ℤ) * t + q1' = p.2 := by linarith
          exact_mod_cast this
        push_cast at e ⊢; have := qlo _ hpb; linarith
    · intro p hp p' hp' eq
      obtain ⟨o1, o2⟩ := online p hp
      obtain ⟨o1', o2'⟩ := online p' hp'
      simp only at eq
      have a : (p.1 : ℤ) = p'.1 := by rw [o1, o1', eq]
      have b : (p.2 : ℤ) = p'.2 := by rw [o2, o2', eq]
      exact Prod.ext (by exact_mod_cast a) (by exact_mod_cast b)
  -- Lemma 5.1 on the line
  set w : ℤ := (l : ℤ) * q1 - (l' : ℤ) * q1'
  have gw : (g : ℤ) * w = 2 * h := by
    have : (q1 * L : ℤ) - q1' * L' = 2 * h := e1
    rw [hLg, hLg'] at this; push_cast at this; simp only [w]; linear_combination this
  have det : (s : ℤ) * q1' - (a2 : ℤ) * q1 = -((D : ℤ) * w) := by
    simp only [s, a2, w]; push_cast; ring
  have detne : (s : ℤ) * q1' - (a2 : ℤ) * q1 ≠ 0 := by
    rw [det]; intro h0
    have : (D : ℤ) * w = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · have : (D : ℤ) ≠ 0 := by rw [hD]; positivity
      exact this h1
    · rw [h1, mul_zero] at gw; exact hh (by linarith)
  have M2 : 2 ≤ Mlen := by omega
  have l51 := hy s q1 a2 q1' t0 Mlen (by exact_mod_cast spos) (by exact_mod_cast a2pos) detne M2
  have Gk : Review.Elementary.G ((s : ℤ) * a2 * ((s : ℤ) * q1' - (a2 : ℤ) * q1)).natAbs ≤
      3 * Review.Elementary.G (L * L' * h.natAbs) := by
    rw [det, mul_neg, Int.natAbs_neg]
    have := G_modulus_le (j := c + 1) hLpos hL'pos hh dl dl' gw
    simpa [s, a2, hD] using this
  -- sizes of Mlen
  have sval : (s : ℝ) = 2 * Δ X * L' / g := by
    simp only [s, D]; push_cast
    rw [show (L' : ℝ) = g * l' by exact_mod_cast hLg']; field_simp
  have gR : (1 : ℝ) ≤ g := by exact_mod_cast gpos
  have L'lo : 7 * Y X ≤ L' := (mem_filter.mp hL').2.1
  have L'hi : (L' : ℝ) ≤ 7.1 * Y X := (mem_filter.mp hL').2.2.1
  have Wval : W = 7 * X * g / (60 * Δ X * Y X * L') := by
    unfold W Qv Q; rw [sval]; field_simp; ring
  have Mup : (Mlen : ℝ) ≤ X * g / (Δ X * Y X ^ 2) := by
    have : W ≤ X * g / (60 * Δ X * Y X ^ 2) := by
      rw [Wval, div_le_div_iff₀ (by positivity) (by positivity)]
      have h0 : 0 ≤ (X : ℝ) * g * (60 * Δ X * Y X) := by positivity
      have := mul_le_mul_of_nonneg_left L'lo h0
      nlinarith
    have : 3 ≤ X * g / (Δ X * Y X ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have : X * g / (60 * Δ X * Y X ^ 2) = (X * g / (Δ X * Y X ^ 2)) / 60 := by
      field_simp
    linarith
  have Mlo : sqrt (2 * X + 1) ≤ Mlen := by
    have : sqrt (2 * X + 1) ≤ W := by
      rw [Wval, le_div_iff₀ (by positivity)]
      have : 7 * (X : ℝ) * 1 ≤ 7 * X * g := by nlinarith
      have h2 : 60 * (Δ X : ℝ) * Y X * L' ≤ 60 * Δ X * Y X * (7.1 * Y X) := by gcongr
      nlinarith
    have := Nat.floor_le W0
    have : W < Mlen := by push_cast [Mlen]; linarith [Nat.lt_floor_add_one W]
    linarith
  have lg0 : 0 < lg := log_pos (by push_cast; linarith)
  have logM : lg / 2 ≤ log Mlen := by
    have : log (sqrt (2 * X + 1)) = lg / 2 := by
      rw [log_sqrt (by positivity)]; simp [lg]
    rw [← this]
    exact log_le_log (by positivity) Mlo
  have ratio : lg ^ 2 * ((Mlen : ℝ) / log Mlen ^ 2) ≤ 4 * Mlen := by
    have lM : 0 < log (Mlen : ℝ) := by linarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : lg ^ 2 ≤ 4 * log Mlen ^ 2 := by nlinarith
    have M0 : (0 : ℝ) ≤ Mlen := by positivity
    nlinarith
  -- g divides h
  have gh : ((g : ℕ) : ℤ) ∣ h := by
    have d : (g : ℤ) ∣ 2 * h := ⟨w, gw.symm⟩
    have cop : IsCoprime (g : ℤ) 2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      show Int.gcd (g : ℤ) ((2 : ℕ) : ℤ) = 1
      rw [Int.gcd_natCast_natCast]
      exact Nat.coprime_two_right.mpr og
    exact cop.dvd_of_dvd_mul_left d
  have Aval : Acap L L' h = g * Review.Elementary.G (L * L' * h.natAbs) := by
    unfold Acap; rw [if_pos gh]; ring
  calc Nq X L L' h ≤ lg ^ 2 * P.card := step1
    _ ≤ lg ^ 2 * T.card := by gcongr
    _ ≤ lg ^ 2 * (C * ((Mlen : ℝ) / log Mlen ^ 2) *
          Review.Elementary.G ((s : ℤ) * a2 * ((s : ℤ) * q1' - (a2 : ℤ) * q1)).natAbs) :=
        mul_le_mul_of_nonneg_left l51 (sq_nonneg _)
    _ ≤ lg ^ 2 * (C * ((Mlen : ℝ) / log Mlen ^ 2) * (3 * Review.Elementary.G (L * L' * h.natAbs))) := by
        gcongr
    _ = 3 * C * (lg ^ 2 * ((Mlen : ℝ) / log Mlen ^ 2)) * Review.Elementary.G (L * L' * h.natAbs) := by
        ring
    _ ≤ 3 * C * (4 * Mlen) * Review.Elementary.G (L * L' * h.natAbs) := by gcongr
    _ ≤ 3 * C * (4 * (X * g / (Δ X * Y X ^ 2))) * Review.Elementary.G (L * L' * h.natAbs) := by
        gcongr
    _ = 12 * C * (X / (Δ X * Y X ^ 2)) * Acap L L' h := by rw [Aval]; ring

end Review.Almost
