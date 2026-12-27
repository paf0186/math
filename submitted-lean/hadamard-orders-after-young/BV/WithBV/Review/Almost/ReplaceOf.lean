/- Source: claude-young-review, Review/Almost/ReplaceOf.lean. -/
import WithBV.Review.Almost.DiagBound
import WithBV.Review.Almost.Holder
import WithBV.Review.Elementary

/-!
# (replace) from the q-pair count, the first Holder integral and the fourth moment

almost.tex Section 3. With the measure
`dmu = (Delta^2/Y^3) b(L) b(L') J(L, L', h)` on `L, L'`, `h != 0`, where `J`
restricts to `L = L' mod 2 Delta` and `Delta | h`:

* `QPair`: `N(L, L', h) <= K0 (X/(Delta Y^2)) J(L,L',h) g 1[g | h] G(L L' h)`,
  `g = gcd(L, L')` (from Young's Lemma 5.1);
* `Holder1`: `int (g 1[g|h] G(LL'h))^(4/3) dmu <= K1`;
* `Fourth`: `int ((Delta/Y) |S|)^4 dmu -> 0` as `z -> infinity` after `X`.

Holder gives the off-diagonal bound `K0 K1^(3/4) eta^(1/4) X M^2`, and the
diagonal is `o(X M^2)` (`diag_small`).
-/

open Finset Real Filter

namespace Review.Almost

open Classical in
/-- `J(L, L', h) = 1[L = L' mod 2 Delta] 1[Delta | h]`. -/
noncomputable def Jw (X L L' : ℕ) (h : ℤ) : ℝ :=
  if (L : ℤ) ≡ L' [ZMOD (2 * Δ X : ℕ)] ∧ ((Δ X : ℕ) : ℤ) ∣ h then 1 else 0

open Classical in
/-- `g 1[g | h] G(L L' h)` with `g = gcd(L, L')`. -/
noncomputable def Acap (L L' : ℕ) (h : ℤ) : ℝ :=
  (Nat.gcd L L' : ℝ) * (if ((Nat.gcd L L' : ℕ) : ℤ) ∣ h then 1 else 0) *
    Review.Elementary.G (L * L' * h.natAbs)

open Classical in
/-- The `h` that can carry a nonzero `v`-correlation: `0 < |h| <= Y/10`. -/
noncomputable def Hsm (X : ℕ) : Finset ℤ :=
  (Hset X).filter fun h => h ≠ 0 ∧ |(h : ℝ)| ≤ 0.1 * Y X

theorem Sv_eq_zero {z X L L' : ℕ} {h : ℤ} (hh : 0.1 * Y X < |(h : ℝ)|) : Sv z X L L' h = 0 := by
  classical
  unfold Sv Expand.S
  refine sum_eq_zero fun v hv => sum_eq_zero fun v' hv' => ?_
  rw [if_neg]
  intro e
  obtain ⟨-, v1, v2, -⟩ := mem_filter.mp hv
  obtain ⟨-, w1, w2, -⟩ := mem_filter.mp hv'
  have : (h : ℝ) = (v' : ℝ) - v := by rw [← e]; push_cast; ring
  rw [this] at hh
  have : |(v' : ℝ) - v| ≤ 0.1 * Y X := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

def QPair : Prop :=
  ∃ K0 > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ L ∈ Lset X, ∀ L' ∈ Lset X, ∀ h : ℤ, h ≠ 0 →
    Nq X L L' h ≤ K0 * (X / (Δ X * Y X ^ 2)) * Acap L L' h

def Holder1 : Prop :=
  ∃ K1 > (0 : ℝ), ∀ᶠ X : ℕ in atTop,
    (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ) ≤ K1

def Fourth : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ z : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
    (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * ((Δ X : ℝ) / Y X * |Sv z X L L' h|) ^ 4 ≤ η

/-- A nonzero q-pair count together with a nonzero v-correlation forces
`L = L' mod 2 Delta` and `Delta | h`. -/
theorem Jw_of_ne {z X L L' : ℕ} {h : ℤ} (hN : Nq X L L' h ≠ 0) (hS : Sv z X L L' h ≠ 0) :
    Jw X L L' h = 1 := by
  classical
  obtain ⟨q, hq, q', hq', e⟩ : ∃ q ∈ qset X, ∃ q' ∈ qset X, (q * L : ℤ) - q' * L' = 2 * h := by
    by_contra hc
    push Not at hc
    apply hN
    unfold Nq Expand.N
    exact sum_eq_zero fun q hq => sum_eq_zero fun q' hq' => by rw [if_neg (hc q hq q' hq')]
  obtain ⟨v, hv, v', hv', e'⟩ : ∃ v ∈ vset X L, ∃ v' ∈ vset X L', (v' : ℤ) - v = h := by
    by_contra hc
    push Not at hc
    apply hS
    unfold Sv Expand.S
    exact sum_eq_zero fun v hv => sum_eq_zero fun v' hv' => by rw [if_neg (hc v hv v' hv')]
  obtain ⟨-, -, -, hq3⟩ := mem_filter.mp hq
  obtain ⟨-, -, -, hq3'⟩ := mem_filter.mp hq'
  obtain ⟨-, -, -, hvm⟩ := mem_filter.mp hv
  obtain ⟨-, -, -, hvm'⟩ := mem_filter.mp hv'
  have d1 : ((2 * Δ X : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hq3
  have d2 : ((2 * Δ X : ℕ) : ℤ) ∣ (q' : ℤ) + 3 := by exact_mod_cast Nat.dvd_of_mod_eq_zero hq3'
  have d3 : ((Δ X : ℕ) : ℤ) ∣ (L : ℤ) - v := Nat.modEq_iff_dvd.mp hvm
  have d4 : ((Δ X : ℕ) : ℤ) ∣ (L' : ℤ) - v' := Nat.modEq_iff_dvd.mp hvm'
  obtain ⟨a, ha⟩ := d1
  obtain ⟨a', ha'⟩ := d2
  obtain ⟨b, hb⟩ := d3
  obtain ⟨b', hb'⟩ := d4
  push_cast at ha ha'
  have key : (L' : ℤ) - L = 2 * (Δ X : ℤ) * (b - b' - a * L + a' * L') := by
    linear_combination e - (L : ℤ) * ha + (L' : ℤ) * ha' - 2 * e' + 2 * hb - 2 * hb'
  unfold Jw
  rw [if_pos]
  refine ⟨?_, ?_⟩
  · apply (Int.modEq_iff_dvd).mpr
    push_cast
    exact ⟨_, key⟩
  · refine ⟨2 * (b - b' - a * L + a' * L') - (b' - b), ?_⟩
    linear_combination -e' + hb - hb' + key

theorem Jw_nonneg (X L L' : ℕ) (h : ℤ) : 0 ≤ Jw X L L' h := by
  unfold Jw; split_ifs <;> norm_num

theorem Acap_nonneg (L L' : ℕ) (h : ℤ) : 0 ≤ Acap L L' h := by
  unfold Acap
  have := Review.Elementary.one_le_G (L * L' * h.natAbs)
  have : (0 : ℝ) ≤ if ((Nat.gcd L L' : ℕ) : ℤ) ∣ h then 1 else 0 := by split_ifs <;> norm_num
  positivity

/-- The off-diagonal bound by Holder, for one `X` and `z`. -/
theorem offdiag_le {z X : ℕ} {K0 K1 η4 : ℝ} (hK0 : 0 < K0) (hK1 : 0 < K1) (hη4 : 0 ≤ η4)
    (qp : ∀ L ∈ Lset X, ∀ L' ∈ Lset X, ∀ h : ℤ, h ≠ 0 →
      Nq X L L' h ≤ K0 * (X / (Δ X * Y X ^ 2)) * Acap L L' h)
    (h1 : (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * Acap L L' h ^ (4 / 3 : ℝ) ≤ K1)
    (h4 : (Δ X : ℝ) ^ 2 / Y X ^ 3 * ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Jw X L L' h * ((Δ X : ℝ) / Y X * |Sv z X L L' h|) ^ 4 ≤ η4) :
    ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ (Hset X).erase 0,
        bL L * bL L' * Nq X L L' h * |Sv z X L L' h| ≤
      K0 * K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) * (X * M X ^ 2) := by
  classical
  have red : ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ (Hset X).erase 0,
      bL L * bL L' * Nq X L L' h * |Sv z X L L' h| =
      ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      bL L * bL L' * Nq X L L' h * |Sv z X L L' h| := by
    refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
    symm
    apply sum_subset
    · intro h hh
      obtain ⟨hH, hne, -⟩ := mem_filter.mp hh
      exact mem_erase.mpr ⟨hne, hH⟩
    · intro h hh hnot
      have hne := (mem_erase.mp hh).1
      have big : 0.1 * Y X < |(h : ℝ)| := by
        by_contra hc
        exact hnot (mem_filter.mpr ⟨(mem_erase.mp hh).2, hne, not_lt.mp hc⟩)
      rw [Sv_eq_zero big, abs_zero, mul_zero]
  rw [red]
  set Δr : ℝ := ((Δ X : ℕ) : ℝ)
  set Yr : ℝ := Y X
  have Δp : 0 < Δr := by simp only [Δr]; exact_mod_cast Δ_pos X
  have Yp : 0 < Yr := Y_pos X
  set I := (Lset X ×ˢ Lset X) ×ˢ Hsm X
  set w : (ℕ × ℕ) × ℤ → ℝ := fun i => bL i.1.1 * bL i.1.2 * Jw X i.1.1 i.1.2 i.2
  set f : (ℕ × ℕ) × ℤ → ℝ := fun i => Acap i.1.1 i.1.2 i.2
  set g : (ℕ × ℕ) × ℤ → ℝ := fun i => Δr / Yr * |Sv z X i.1.1 i.1.2 i.2|
  have flat : ∀ φ : ℕ → ℕ → ℤ → ℝ, ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hsm X,
      φ L L' h = ∑ i ∈ I, φ i.1.1 i.1.2 i.2 := by
    intro φ; rw [sum_product, sum_product]
  have w0 : ∀ i ∈ I, 0 ≤ w i := fun i _ =>
    mul_nonneg (mul_nonneg (lam_nonneg _) (lam_nonneg _)) (Jw_nonneg _ _ _ _)
  have f0 : ∀ i ∈ I, 0 ≤ f i := fun i _ => Acap_nonneg _ _ _
  have g0 : ∀ i ∈ I, 0 ≤ g i := fun i _ => by positivity
  set c : ℝ := Δr ^ 2 / Yr ^ 3
  have c0 : 0 < c := by positivity
  have sumf : ∑ i ∈ I, w i * f i ^ (4 / 3 : ℝ) ≤ K1 / c := by
    rw [le_div_iff₀ c0, mul_comm]; rw [flat] at h1; exact h1
  have sumg : ∑ i ∈ I, w i * g i ^ 4 ≤ η4 / c := by
    rw [le_div_iff₀ c0, mul_comm]; rw [flat] at h4; exact h4
  -- termwise: b b N |S| <= K0 X/(Delta Y^2) (Y/Delta) w f g
  have term : ∀ i ∈ I, bL i.1.1 * bL i.1.2 * Nq X i.1.1 i.1.2 i.2 * |Sv z X i.1.1 i.1.2 i.2| ≤
      K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) * (w i * f i * g i) := by
    intro i hi
    obtain ⟨⟨hL, hL'⟩, hh⟩ := by simpa [I, mem_product] using hi
    have hne : i.2 ≠ 0 := (mem_filter.mp hh).2.1
    have q := qp i.1.1 hL i.1.2 hL' i.2 hne
    have bb : 0 ≤ bL i.1.1 * bL i.1.2 := mul_nonneg (lam_nonneg _) (lam_nonneg _)
    have S0 : 0 ≤ |Sv z X i.1.1 i.1.2 i.2| := abs_nonneg _
    have NJ : Nq X i.1.1 i.1.2 i.2 * |Sv z X i.1.1 i.1.2 i.2| =
        Jw X i.1.1 i.1.2 i.2 * Nq X i.1.1 i.1.2 i.2 * |Sv z X i.1.1 i.1.2 i.2| := by
      by_cases hN : Nq X i.1.1 i.1.2 i.2 = 0
      · simp [hN]
      by_cases hS : Sv z X i.1.1 i.1.2 i.2 = 0
      · simp [hS]
      rw [Jw_of_ne hN hS, one_mul]
    have J0 := Jw_nonneg X i.1.1 i.1.2 i.2
    calc bL i.1.1 * bL i.1.2 * Nq X i.1.1 i.1.2 i.2 * |Sv z X i.1.1 i.1.2 i.2|
        = bL i.1.1 * bL i.1.2 * Jw X i.1.1 i.1.2 i.2 * Nq X i.1.1 i.1.2 i.2 *
            |Sv z X i.1.1 i.1.2 i.2| := by
          rw [mul_assoc (bL i.1.1 * bL i.1.2), NJ]; ring
      _ ≤ bL i.1.1 * bL i.1.2 * Jw X i.1.1 i.1.2 i.2 * (K0 * (X / (Δr * Yr ^ 2)) *
            Acap i.1.1 i.1.2 i.2) * |Sv z X i.1.1 i.1.2 i.2| := by
          gcongr
      _ = K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) * (w i * f i * g i) := by
          simp only [w, f, g]; field_simp
  have hold := holder43 I w f g w0 f0 g0
  have pf : (∑ i ∈ I, w i * f i ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤ (K1 / c) ^ (3 / 4 : ℝ) :=
    rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (w0 i hi) (rpow_nonneg (f0 i hi) _)) sumf
      (by norm_num)
  have pg : (∑ i ∈ I, w i * g i ^ 4) ^ (1 / 4 : ℝ) ≤ (η4 / c) ^ (1 / 4 : ℝ) :=
    rpow_le_rpow (sum_nonneg fun i hi => mul_nonneg (w0 i hi) (pow_nonneg (g0 i hi) _)) sumg
      (by norm_num)
  have prod : (K1 / c) ^ (3 / 4 : ℝ) * (η4 / c) ^ (1 / 4 : ℝ) =
      K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) / c := by
    have : c ^ (3 / 4 : ℝ) * c ^ (1 / 4 : ℝ) = c := by
      rw [← rpow_add c0]; norm_num
    rw [div_rpow hK1.le c0.le, div_rpow hη4 c0.le, div_mul_div_comm, this]
  have wfg : ∑ i ∈ I, w i * f i * g i ≤ K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) / c := by
    rw [← prod]
    refine hold.trans (mul_le_mul pf pg (rpow_nonneg (sum_nonneg fun i hi =>
      mul_nonneg (w0 i hi) (pow_nonneg (g0 i hi) _)) _) (rpow_nonneg (div_nonneg hK1.le c0.le) _))
  rw [flat (fun L L' h => bL L * bL L' * Nq X L L' h * |Sv z X L L' h|)]
  have Xn : (0 : ℝ) ≤ X := by positivity
  have k0 : 0 ≤ K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) := by positivity
  calc ∑ i ∈ I, bL i.1.1 * bL i.1.2 * Nq X i.1.1 i.1.2 i.2 * |Sv z X i.1.1 i.1.2 i.2|
      ≤ ∑ i ∈ I, K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) * (w i * f i * g i) := sum_le_sum term
    _ = K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) * ∑ i ∈ I, w i * f i * g i := by rw [mul_sum]
    _ ≤ K0 * (X / (Δr * Yr ^ 2)) * (Yr / Δr) * (K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) / c) :=
        mul_le_mul_of_nonneg_left wfg k0
    _ = K0 * K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) * (X * M X ^ 2) := by
        have hMe : M X = Yr / Δr ^ 2 := rfl
        rw [hMe]; simp only [c]; field_simp

/-- (replace) of almost.tex from `QPair`, `Holder1` and `Fourth`. -/
theorem replace_of (qp : QPair) (h1 : Holder1) (h4 : Fourth) : Replace := by
  intro η hη
  obtain ⟨K0, hK0, hq⟩ := qp
  obtain ⟨K1, hK1, hh⟩ := h1
  set η4 : ℝ := (η / (2 * K0 * (K1 + 1))) ^ 4
  have η40 : 0 < η4 := by positivity
  filter_upwards [h4 η4 η40] with z hz
  filter_upwards [hz, hq, hh, ev_Y_sq, diag_small z (η / 2) (by positivity)]
    with X h4X hqX hhX hY hd
  have ms := meanSquare_le z X hY
  have off := offdiag_le hK0 hK1 η40.le hqX hhX h4X
  have M0 : 0 ≤ (X : ℝ) * M X ^ 2 := by positivity
  have r4 : η4 ^ (1 / 4 : ℝ) = η / (2 * K0 * (K1 + 1)) := by
    simp only [η4]
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have k34 : K1 ^ (3 / 4 : ℝ) ≤ K1 + 1 := by
    rcases le_or_gt K1 1 with h | h
    · have : K1 ^ (3 / 4 : ℝ) ≤ 1 := rpow_le_one hK1.le h (by norm_num)
      linarith
    · have : K1 ^ (3 / 4 : ℝ) ≤ K1 ^ (1 : ℝ) :=
        rpow_le_rpow_of_exponent_le h.le (by norm_num)
      rw [rpow_one] at this; linarith
  have coef : K0 * K1 ^ (3 / 4 : ℝ) * η4 ^ (1 / 4 : ℝ) ≤ η / 2 := by
    rw [r4]
    have : K0 * K1 ^ (3 / 4 : ℝ) ≤ K0 * (K1 + 1) := mul_le_mul_of_nonneg_left k34 hK0.le
    calc K0 * K1 ^ (3 / 4 : ℝ) * (η / (2 * K0 * (K1 + 1)))
        ≤ K0 * (K1 + 1) * (η / (2 * K0 * (K1 + 1))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = η / 2 := by field_simp
  have off' := off.trans (mul_le_mul_of_nonneg_right coef M0)
  calc ∑ n ∈ Icc X (2 * X), (F B X n - F (Bz z) X n) ^ 2
      ≤ _ := ms
    _ ≤ η / 2 * X * M X ^ 2 + η / 2 * (X * M X ^ 2) := add_le_add hd off'
    _ = η * X * M X ^ 2 := by ring

end Review.Almost
