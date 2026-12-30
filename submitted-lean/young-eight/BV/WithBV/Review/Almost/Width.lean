/- Source: claude-young-review, Review/Almost/Width.lean. -/
import WithBV.Review.Almost.Asymptotics
import WithBV.Review.Chebyshev
import WithBV.Review.Forms
import Young.TupleCounts

/-!
# almost.tex Theorem 1 from (replace) and (model)

A positive `F_B(n)` gives an admissible `(q, L, v)` with the four prime
conditions, hence a valid `Triple` of value `n` (Young's Section 4.3
parameters `u = L - 2v`). Chebyshev with the two limits gives the
intermediate width assertion for all but `eta X` odd `n` in `[X, 2X]`.
-/

open Finset Filter Real

namespace Review.Almost

open Classical in
/-- At most `eta X` odd `n` in `[X, 2X]` lack a valid triple of value `n`
with residue condition at `2^k` and width at most `W`. -/
def WidthAt (η W : ℝ) (k X : ℕ) : Prop :=
  ((((Icc X (2 * X)).filter fun n =>
      Odd n ∧ ¬ ∃ t : Young.Triple, t.value = n ∧ t.Valid (2 ^ k) ∧ (t.width : ℝ) ≤ W).card : ℕ)
    : ℝ) ≤ η * X

/-- The first assertion of almost.tex Theorem 1, for every `k` with
`2^k <= log log X` (the draft's `Delta` is a multiple of `2^k`). -/
def IntermediateWidth : Prop :=
  ∀ η > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2 : ℝ) ^ k ≤ log (log (X : ℝ)) →
    WidthAt η (200 * Y X ^ 2) k X

/-- A nonzero term of `F_B` gives a valid triple. -/
theorem triple_of_term {X k q L v : ℕ} (hΔ : 2 ≤ log (log (X : ℝ)))
    (hk : (2 : ℝ) ^ k ≤ log (log (X : ℝ))) (hY : 71 * Y X ^ 2 < X)
    (adm : Adm X q L v) (h1 : lam q ≠ 0) (h2 : lam (2 * L - 1) ≠ 0)
    (h3 : lam (2 * v - 1) ≠ 0) (h4 : lam (2 * L - 4 * v - 1) ≠ 0) :
    ∃ t : Young.Triple, t.value = q * L + 2 * v ∧ t.Valid (2 ^ k) ∧
      (t.width : ℝ) ≤ 200 * Y X ^ 2 := by
  obtain ⟨L1, L2, v1, v2, q1, q2, oL, hv, hq⟩ := adm
  have Yp := Y_pos X
  have two_v : 2 * v ≤ L := by
    have : (2 * v : ℝ) ≤ L := by push_cast; linarith
    exact_mod_cast this
  have three_v : L ≤ 3 * v := by
    have : (L : ℝ) ≤ 3 * v := by linarith
    exact_mod_cast this
  have eΔ := even_Δ hΔ
  have ov : Odd v := by
    have h2d : 2 ∣ Δ X := even_iff_two_dvd.mp eΔ
    have : v % 2 = L % 2 := by
      rw [← Nat.mod_mod_of_dvd v h2d, ← Nat.mod_mod_of_dvd L h2d, hv]
    rw [Nat.odd_iff] at oL ⊢; omega
  have oq : Odd q := by
    have : 2 ∣ q + 3 := (dvd_mul_right 2 (Δ X)).trans (Nat.dvd_of_mod_eq_zero hq)
    rw [Nat.odd_iff]; omega
  have ou : Odd (L - 2 * v) := Nat.Odd.sub_even two_v oL (even_two_mul v)
  have qlarge : L < q := by
    have hQ : Q X / 10 = X / (10 * Y X) := by unfold Q; field_simp
    have : (L : ℝ) < q := by
      have hX : (0 : ℝ) < X := by nlinarith
      have : 7.1 * Y X < X / (10 * Y X) := by
        rw [lt_div_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast this
  refine ⟨⟨L - 2 * v, v, q⟩, ?_, ⟨ou, ov, oq, by simp; omega, ?_, prime_of_lam_ne h3, ?_,
    prime_of_lam_ne h1, ?_, ?_⟩, ?_⟩
  · simp only [Young.Triple.value, Young.Triple.L]; congr 2; omega
  · show (2 * (L - 2 * v) - 1).Prime
    rw [show 2 * (L - 2 * v) - 1 = 2 * L - 4 * v - 1 by omega]; exact prime_of_lam_ne h4
  · show (2 * (L - 2 * v + 2 * v) - 1).Prime
    rw [show L - 2 * v + 2 * v = L by omega]; exact prime_of_lam_ne h2
  · show L - 2 * v + 2 * v < q
    omega
  · -- residue: 2 Delta divides the side, and 2^k divides Delta
    show 2 * 2 ^ k ∣ q * (L - 2 * v + 2 * v) + 2 * v - (L - 2 * v)
    have hk' := pow_dvd_Δ hk
    apply (Nat.mul_dvd_mul_left 2 hk').trans
    rw [show L - 2 * v + 2 * v = L by omega]
    have d1 : ((2 * Δ X : ℕ) : ℤ) ∣ (q : ℤ) + 3 := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero hq
    have d2 : ((Δ X : ℕ) : ℤ) ∣ (L : ℤ) - v := (Nat.modEq_iff_dvd.mp hv)
    obtain ⟨a, ha⟩ := d1
    obtain ⟨c, hc⟩ := d2
    have hle : L - 2 * v ≤ q * L + 2 * v := by
      have := Nat.le_mul_of_pos_left L oq.pos; omega
    rw [← Int.natCast_dvd_natCast]
    push_cast [Nat.cast_sub hle, Nat.cast_sub two_v]
    refine ⟨a * L - 2 * c, ?_⟩
    push_cast at ha
    linear_combination (L : ℤ) * ha - 4 * hc
  · -- width <= 8 u v <= 200 Y^2
    simp only [Young.Triple.width]
    have up : 0 < L - 2 * v := ou.pos
    have lcm := Nat.lcm_le_mul up ov.pos
    have hs := (Review.Forms.almost_sizes (Y X) L v Yp L1 L2 v1 v2).2.2
    have cast : ((L - 2 * v : ℕ) : ℝ) = (L : ℝ) - 2 * v := by
      rw [Nat.cast_sub two_v]; push_cast; ring
    have : ((8 * (L - 2 * v).lcm v : ℕ) : ℝ) ≤ 8 * (((L - 2 * v : ℕ) : ℝ) * v) := by
      exact_mod_cast Nat.mul_le_mul_left 8 lcm
    rw [cast] at this
    linarith

/-- If `n` has no valid triple then `F_B(n) <= 0`. -/
theorem F_nonpos_of_no_triple {X k n : ℕ} (hΔ : 2 ≤ log (log (X : ℝ)))
    (hk : (2 : ℝ) ^ k ≤ log (log (X : ℝ))) (hY : 71 * Y X ^ 2 < X)
    (h : ¬ ∃ t : Young.Triple, t.value = n ∧ t.Valid (2 ^ k) ∧ (t.width : ℝ) ≤ 200 * Y X ^ 2) :
    F B X n ≤ 0 := by
  classical
  unfold F
  apply le_of_eq
  apply sum_eq_zero
  intro x hx
  obtain ⟨hxa, hn⟩ := mem_filter.mp hx
  have adm := (mem_filter.mp hxa).2
  by_contra hne
  unfold B at hne
  have h1 : lam x.1 ≠ 0 := fun e => hne (by rw [e]; ring)
  have h2 : lam (2 * x.2.1 - 1) ≠ 0 := fun e => hne (by rw [e]; ring)
  have h3 : lam (2 * x.2.2 - 1) ≠ 0 := fun e => hne (by rw [e]; ring)
  have h4 : lam (2 * x.2.1 - 4 * x.2.2 - 1) ≠ 0 := fun e => hne (by rw [e]; ring)
  obtain ⟨t, ht, valid, w⟩ := triple_of_term hΔ hk hY adm h1 h2 h3 h4
  exact h ⟨t, ht.trans hn, valid, w⟩

/-- almost.tex Theorem 1 (first assertion) from (replace) and (model). -/
theorem intermediateWidth (rep : Replace) (mod : Model) : IntermediateWidth := by
  intro η hη
  obtain ⟨ε, hε, hm⟩ := mod (η / 2) (by positivity)
  have hr := rep (η / 2 * ε ^ 2) (by positivity)
  obtain ⟨z, hz⟩ := (hm.and hr).exists
  filter_upwards [hz.1, hz.2, ev_loglog_ge 2, ev_Y_sq] with X hb he hΔ hY k hk
  classical
  set N := (Icc X (2 * X)).filter fun n => Odd n
  have hM : 0 < ε * M X := mul_pos hε (M_pos X)
  have rep' : ∑ n ∈ N, (F B X n - F (Bz z) X n) ^ 2 ≤ η / 2 * ε ^ 2 * X * M X ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _).trans he
  have mod' : ((N.filter fun n => F (Bz z) X n < ε * M X).card : ℝ) ≤ η / 2 * X := by
    rw [filter_filter]; exact hb
  have step := Review.Chebyshev.finite_step N (F B X) (F (Bz z) X) ε (M X) _ _ hM rep' mod'
  have last : η / 2 * ε ^ 2 * X * M X ^ 2 / (ε * M X) ^ 2 = η / 2 * X := by
    have := M_pos X
    field_simp
  rw [last] at step
  unfold WidthAt
  have sub : ((Icc X (2 * X)).filter fun n =>
      Odd n ∧ ¬ ∃ t : Young.Triple, t.value = n ∧ t.Valid (2 ^ k) ∧
        (t.width : ℝ) ≤ 200 * Y X ^ 2) ⊆ N.filter fun n => F B X n ≤ 0 := by
    intro n hn
    obtain ⟨hI, ho, hno⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hI, ho⟩, F_nonpos_of_no_triple hΔ hk hY hno⟩
  have := card_le_card sub
  have : (((Icc X (2 * X)).filter fun n =>
      Odd n ∧ ¬ ∃ t : Young.Triple, t.value = n ∧ t.Valid (2 ^ k) ∧
        (t.width : ℝ) ≤ 200 * Y X ^ 2).card : ℝ) ≤ (N.filter fun n => F B X n ≤ 0).card := by
    exact_mod_cast this
  linarith

end Review.Almost
