/- Source: claude-young-review, Review/Almost/ModelLower.lean. -/
import WithBV.Review.Almost.ShortDef
import WithBV.Review.Almost.Window
import WithBV.Review.Almost.ModelLocal
import WithBV.Review.Almost.DiagBound

/-!
# The kernel sums bound `F_{B_z}(n)` from below (almost.tex Section 5)

For odd `n` and `t in [n, n+1)`, every nonzero term of the kernel sum
`sum_{r'} S_{r'}(t)` (with `q = r' mod W`, `q = -3 mod 2 Delta`, coefficients
`a_L = c_z^2 lambda(2L-1) 1[L = -n mod 2 Delta, local conditions]`) is a
distinct admissible triple of `F_{B_z}(n)` with `B_z = c_z^2`.
-/

open Finset Real

namespace Review.Almost

/-- `W = prod_{3 <= p <= z} p`. -/
noncomputable def Ws (z : ℕ) : ℕ := ∏ p ∈ primesIn 3 z, p

/-- The modulus `d = 2 Delta W`. -/
noncomputable def dz (X z : ℕ) : ℕ := 2 * Δ X * Ws z

theorem Ws_pos (z : ℕ) : 0 < Ws z := prod_pos fun p hp => (mem_filter.mp hp).2.pos

theorem Ws_odd (z : ℕ) : Odd (Ws z) := by
  unfold Ws
  apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
  intro p hp
  have pp := (mem_filter.mp hp).2
  have p3 := (mem_Icc.mp (mem_filter.mp hp).1).1
  exact pp.odd_of_ne_two (by omega)

theorem cop_ΔW (X z : ℕ) : Nat.Coprime (2 * Δ X) (Ws z) := by
  obtain ⟨c, hc⟩ : ∃ c, Δ X = 2 ^ c := ⟨_, rfl⟩
  rw [hc, ← pow_succ']
  exact (Nat.coprime_two_left.mpr (Ws_odd z)).pow_left _

/-- The class of `q` modulo `d`: `-3` modulo `2 Delta` and `r'` modulo `W`. -/
noncomputable def rc (X z r' : ℕ) : ℕ := Nat.chineseRemainder (cop_ΔW X z) (2 * Δ X - 3) r'

theorem rc_mod (X z r' : ℕ) :
    rc X z r' % (2 * Δ X) = (2 * Δ X - 3) % (2 * Δ X) ∧ rc X z r' % Ws z = r' % Ws z :=
  (Nat.chineseRemainder (cop_ΔW X z) (2 * Δ X - 3) r').2

open Classical in
/-- The coefficients `a_L` for the class `r'`. -/
noncomputable def aN (X z n r' L : ℕ) : ℝ :=
  cz z ^ 2 * lam (2 * L - 1) *
    (if 7 * Y X ≤ L ∧ (L : ℝ) ≤ 7.1 * Y X ∧ (L + n) % (2 * Δ X) = 0 ∧
        ∀ p ∈ primesIn 3 z, goodN n p (L % p) (r' % p) then 1 else 0)

theorem aN_nonneg (X z n r' L : ℕ) : 0 ≤ aN X z n r' L := by
  unfold aN
  have := lam_nonneg (2 * L - 1)
  split_ifs <;> positivity

/-- `C_z(m) = c_z` when `m` is odd and prime to every `3 <= p <= z`. -/
theorem Cz_eq (z m : ℕ) (hm : Odd m) (hp : ∀ p ∈ primesIn 3 z, ¬ p ∣ m) : Cz z m = cz z := by
  unfold Cz cz
  refine prod_congr rfl fun p hpz => ?_
  rw [if_neg]
  intro d
  have pp := (mem_filter.mp hpz).2
  have pz := mem_range.mp (mem_filter.mp hpz).1
  by_cases h2 : p = 2
  · subst h2; exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr d)
  · exact hp p (mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pp.two_le; omega, by omega⟩, pp⟩) d

set_option maxHeartbeats 2000000 in
/-- A nonzero kernel term is an admissible triple with `B_z = c_z^2`. -/
theorem term_adm {X z n r' L q m : ℕ} {t : ℝ} (hY : 1000 ≤ Y X)
    (hXY : 100000 * Y X ^ 2 ≤ X) (hΔ : 2 ≤ Δ X) (hn : Odd n) (hn1 : X ≤ n) (hn2 : n ≤ 2 * X)
    (ht1 : (n : ℝ) ≤ t) (ht2 : t < n + 1)
    (hc : |(n : ℝ) / X * (5.1 / (1 + (m + 1 / 2) / 50)) - 5.1| ≤ 0.051)
    (ha : aN X z n r' L ≠ 0) (hlq : lam q ≠ 0) (hb : (bBump : ℝ → ℝ) (q / Q X) ≠ 0)
    (hφ : (kBump m : ℝ → ℝ) (Q X * log (L * q / t)) ≠ 0)
    (hq : q % dz X z = rc X z r' % dz X z) :
    (q, L, (n - q * L) / 2) ∈ adm X ∧ q * L + 2 * ((n - q * L) / 2) = n ∧
      Bz z L ((n - q * L) / 2) = cz z ^ 2 := by
  classical
  -- unpack the coefficient
  unfold aN at ha
  split_ifs at ha with hcond
  swap
  · simp at ha
  obtain ⟨hL1, hL2, hLn, hgood⟩ := hcond
  have hl2 : lam (2 * L - 1) ≠ 0 := fun h => ha (by rw [h]; ring)
  have pq := prime_of_lam_ne hlq
  have Yp := Y_pos X
  have Xp : (0 : ℝ) < X := by nlinarith
  have Qp : 0 < Q X := by unfold Q; positivity
  -- the cutoff b
  have hbsupp : (q : ℝ) / Q X ∈ Set.Ioo (1 / 10) (1 / 3) := bBump_props.2.2.1 hb
  have hq1 : Q X / 10 ≤ q := by
    have := hbsupp.1; rw [lt_div_iff₀ Qp] at this; linarith
  have hq2 : (q : ℝ) ≤ Q X / 3 := by
    have := hbsupp.2; rw [div_lt_iff₀ Qp] at this; linarith
  -- the kernel window
  set c := -(5.1 / (1 + (m + 1 / 2) / 50) : ℝ)
  set sv := Q X * log (L * q / t)
  have hsc : |sv - c| < 0.01 := (kBump_props m).2.2.2.2 sv hφ
  have Lpos : (0 : ℝ) < L := by linarith
  have qpos : (0 : ℝ) < q := by exact_mod_cast pq.pos
  have tpos : (0 : ℝ) < t := by
    have : (X : ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  have hP : (L : ℝ) * q = t * exp (sv / (X / Y X)) := by
    have : sv / (X / Y X) = log (L * q / t) := by
      simp only [sv]; unfold Q; field_simp
    rw [this, exp_log (by positivity)]; field_simp
  have hc' : |(n : ℝ) / X * (-c) - 5.1| ≤ 0.051 := by simpa [c] using hc
  have hn1' : (X : ℝ) ≤ n := by exact_mod_cast hn1
  have hn2' : (n : ℝ) ≤ 2 * X := by exact_mod_cast hn2
  obtain ⟨w1, w2⟩ := window X (Y X) n t sv c (L * q) hY hXY hn1' hn2' ht1 ht2 hc' hsc hP
  have qLn : q * L < n := by
    have : ((q * L : ℕ) : ℝ) < n := by push_cast; nlinarith
    exact_mod_cast this
  -- congruences
  have d2 : 2 * Δ X ∣ dz X z := ⟨Ws z, rfl⟩
  have dW : Ws z ∣ dz X z := ⟨2 * Δ X, by unfold dz; ring⟩
  have q2 : q % (2 * Δ X) = 2 * Δ X - 3 := by
    rw [← Nat.mod_mod_of_dvd q d2, hq, Nat.mod_mod_of_dvd _ d2, (rc_mod X z r').1,
      Nat.mod_eq_of_lt (by omega)]
  have qW : q % Ws z = r' % Ws z := by
    rw [← Nat.mod_mod_of_dvd q dW, hq, Nat.mod_mod_of_dvd _ dW, (rc_mod X z r').2]
  have q3 : (q + 3) % (2 * Δ X) = 0 := by
    have h := Nat.div_add_mod q (2 * Δ X)
    rw [q2] at h
    have : q + 3 = 2 * Δ X * (q / (2 * Δ X) + 1) := by
      rw [Nat.mul_add, mul_one]; omega
    rw [this, Nat.mul_mod_right]
  obtain ⟨A, hA⟩ := Nat.dvd_of_mod_eq_zero q3
  obtain ⟨B, hB⟩ := Nat.dvd_of_mod_eq_zero hLn
  -- n - qL = 2 (Delta (B - A L) + L)
  have eZ : ((n - q * L : ℕ) : ℤ) = 2 * ((Δ X : ℤ) * (B - A * L) + L) := by
    rw [Nat.cast_sub qLn.le]; push_cast
    have h1 : (q : ℤ) + 3 = 2 * Δ X * A := by exact_mod_cast hA
    have h2 : (L : ℤ) + n = 2 * Δ X * B := by exact_mod_cast hB
    linear_combination h2 - (L : ℤ) * h1
  have even : 2 ∣ n - q * L := by
    have : (2 : ℤ) ∣ ((n - q * L : ℕ) : ℤ) := ⟨_, eZ⟩
    exact_mod_cast this
  set v := (n - q * L) / 2
  have hv2 : 2 * v = n - q * L := Nat.mul_div_cancel' even
  have hvR : (v : ℝ) = ((n : ℝ) - L * q) / 2 := by
    have : ((2 * v : ℕ) : ℝ) = ((n - q * L : ℕ) : ℝ) := by rw [hv2]
    rw [Nat.cast_sub qLn.le] at this; push_cast at this; linarith
  have vZ : (v : ℤ) = (Δ X : ℤ) * (B - A * L) + L := by
    have : ((2 * v : ℕ) : ℤ) = ((n - q * L : ℕ) : ℤ) := by rw [hv2]
    rw [eZ] at this; push_cast at this; linarith
  have vmod : v % Δ X = L % Δ X := by
    have : L ≡ v [MOD Δ X] := (Nat.modEq_iff_dvd.mpr ⟨B - A * L, by rw [vZ]; ring⟩)
    exact this.symm
  have Lodd : Odd L := by
    have : 2 ∣ L + n := (dvd_mul_right 2 (Δ X)).trans (Nat.dvd_of_mod_eq_zero hLn)
    rw [Nat.odd_iff] at hn ⊢; omega
  have v1 : 2.51 * Y X < v := by rw [hvR]; linarith
  have v2 : (v : ℝ) < 2.59 * Y X := by rw [hvR]; linarith
  -- box bounds
  have qbox : q < 2 * X + 1 := by
    have : (q : ℝ) < 2 * X + 1 := by
      have : Q X ≤ X := by unfold Q; rw [div_le_iff₀ Yp]; nlinarith
      linarith
    exact_mod_cast this
  have Lbox : L < 2 * X + 1 := by
    have : (L : ℝ) < 2 * X + 1 := by nlinarith
    exact_mod_cast this
  have vbox : v < 2 * X + 1 := by omega
  refine ⟨?_, by omega, ?_⟩
  · -- admissibility
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr qbox,
      mem_product.mpr ⟨mem_range.mpr Lbox, mem_range.mpr vbox⟩⟩, ?_⟩
    exact ⟨hL1, hL2, by linarith, by linarith, hq1, hq2, Lodd, vmod, q3⟩
  · -- the model weight
    have pmod : ∀ p ∈ primesIn 3 z, (q : ZMod p) = ((r' % p : ℕ) : ZMod p) ∧
        (L : ZMod p) = ((L % p : ℕ) : ZMod p) := by
      intro p hp
      have dp : p ∣ Ws z := dvd_prod_of_mem _ hp
      refine ⟨?_, (ZMod.natCast_mod L p).symm⟩
      rw [ZMod.natCast_mod]
      exact (ZMod.natCast_eq_natCast_iff' q r' p).mpr (by
        rw [← Nat.mod_mod_of_dvd q dp, qW, Nat.mod_mod_of_dvd r' dp])
    have v1' : 1 ≤ v := by
      have : (1 : ℝ) ≤ v := by linarith
      exact_mod_cast this
    have big : 4 * v + 1 ≤ 2 * L := by
      have : (4 * v + 1 : ℝ) ≤ 2 * L := by linarith
      exact_mod_cast this
    unfold Bz
    rw [Cz_eq z (2 * v - 1), Cz_eq z (2 * L - 4 * v - 1)]
    · ring
    · rw [Nat.odd_iff]; omega
    · intro p hp hd
      obtain ⟨g1, g2, g3, g4⟩ := hgood p hp
      obtain ⟨cq, cL⟩ := pmod p hp
      apply g4
      have : ((2 * L - 4 * v - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [← cq, ← cL]
      have e : ((2 * L - 4 * v - 1 : ℕ) : ZMod p) =
          2 * (L : ZMod p) - 2 * (n : ZMod p) + 2 * (q : ZMod p) * (L : ZMod p) - 1 := by
        have h4 : 4 * v = 2 * n - 2 * (q * L) := by omega
        have : 2 * L - 4 * v - 1 + 2 * n + 1 = 2 * L + 2 * (q * L) := by omega
        have h' : ((2 * L - 4 * v - 1 : ℕ) : ZMod p) + 2 * n + 1 = 2 * L + 2 * (q * L) := by
          exact_mod_cast congrArg (fun k : ℕ => (k : ZMod p)) this
        linear_combination h'
      rw [← e]; exact this
    · rw [Nat.odd_iff]; omega
    · intro p hp hd
      obtain ⟨g1, g2, g3, g4⟩ := hgood p hp
      obtain ⟨cq, cL⟩ := pmod p hp
      apply g3
      have : ((2 * v - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [← cq, ← cL]
      have e : ((2 * v - 1 : ℕ) : ZMod p) = (n : ZMod p) - (q : ZMod p) * (L : ZMod p) - 1 := by
        have : 2 * v - 1 + q * L + 1 = n := by omega
        have h' : ((2 * v - 1 : ℕ) : ZMod p) + q * L + 1 = n := by
          exact_mod_cast congrArg (fun k : ℕ => (k : ZMod p)) this
        linear_combination h'
      rw [← e]; exact this

end Review.Almost
