/- Source: claude-six-products and codex-young-two, Young/Two/GoodSetup.lean. -/
import Young.Filler.Section1

/-!
# two.tex Section 1: the setup with good primes and good fillers

The construction of Section 1 with the primes and fillers restricted to a
predicate.  Few excluded primes keep `.65 P0/(r+1)` primes for the pigeonhole;
few excluded fillers keep `F` above `15/16` of the interval.
-/

open Real Finset

namespace Young.Filler

/-- `window_count` with `.65` in place of `.66`. -/
theorem window_count' {T J n0 t r : ℝ} (hT : 0.65 * n0 ≤ (r + 1) * T) (hJ1 : 1 ≤ J)
    (hJ : J * r ≤ 100.8 * t) (hr : 690 ≤ r) (tp : 0 < t) (hn : 1000 * t ≤ n0) :
    n0 / (202 * t) ≤ (T - J) / J := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have rp : 0 < r := by linarith
  have h1 : (n0 * J + 202 * t * J) * r ≤ 121.2 * t * n0 := by
    have : J * r * n0 ≤ 100.8 * t * n0 := by nlinarith
    have : 202 * t * (J * r) ≤ 202 * t * (100.8 * t) := by nlinarith
    nlinarith
  have h2 : 131 * t * n0 ≤ 202 * t * T * r := by
    have : 0.65 * n0 * r ≤ (r + 1) * T * r := by nlinarith
    have Tn : 0 ≤ T := by nlinarith
    have : (r + 1) * T * r ≤ (691 / 690) * r * T * r := by
      have := mul_le_mul_of_nonneg_right (show r + 1 ≤ 691 / 690 * r by linarith)
        (show 0 ≤ T * r by positivity)
      linarith
    nlinarith
  nlinarith

theorem exists_setup_good (h m : ℕ) (hh : h = 3 ∨ h = 6) (large : 3900 < m.log2 + 1)
    (gp gf : ℕ → Prop) [DecidablePred gp] [DecidablePred gf]
    (hp : (((Ioc (P0 h m) (2 * P0 h m)).filter (fun p => p.Prime ∧ ¬ gp p)).card : ℝ) *
      ((r h m : ℝ) + 1) ≤ 0.01 * P0 h m)
    (hf : ∀ b : ℕ, P0 h m < b → b ≤ 2 * P0 h m →
      (b : ℝ) ≤ X h m / (b : ℝ) ^ (⌊t h m / logb 2 b⌋₊ - 1) →
      X h m / (b : ℝ) ^ (⌊t h m / logb 2 b⌋₊ - 1) < (b : ℝ) ^ 2 →
      ((FullF h m b).filter fun f => ¬ gf f).card * 16 ≤ (FullF h m b).card) :
    ∃ σ : Setup, σ.h = h ∧ σ.m = m ∧ (∀ p ∈ σ.P, gp p) ∧ σ.F = σ.Ffull.filter gf := by
  set r := r h m with hr_def
  set n0 := P0 h m with hn0
  have n0_eq : n0 = 2 ^ r := rfl
  have tg := t_gt' hh large
  have tp : 0 < t h m := by linarith
  have rge := r_ge' hh large
  have rle := r_le_t hh large
  have n0ge := P0_ge hh large
  set J := ⌈100 * t h m / r⌉₊ + 1 with hJ
  set w := n0 / J with hw
  let W : ℕ → Finset ℕ := fun i =>
    (Ioc (n0 + i * w) (n0 + (i + 1) * w)).filter fun p => p.Prime ∧ gp p
  set E := (Ioc n0 (2 * n0)).filter (fun p => p.Prime ∧ ¬ gp p) with hE
  have rR : (690:ℝ) ≤ r := by exact_mod_cast rge
  have rpos : (0:ℝ) < r := by linarith
  have J_lo : 100 * t h m / r ≤ J := by
    rw [hJ]; push_cast; linarith [Nat.le_ceil (100 * t h m / r)]
  have J_hi : (J:ℝ) ≤ 100 * t h m / r + 2 := by
    rw [hJ]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 100 * t h m / r by positivity)]
  have Jr : (J:ℝ) * r ≤ 100.8 * t h m := by
    have := mul_le_mul_of_nonneg_right J_hi rpos.le
    rw [add_mul, div_mul_cancel₀ _ rpos.ne'] at this
    linarith
  have J1 : 1 ≤ J := by rw [hJ]; omega
  have n0R : (n0:ℝ) = 2 ^ r := by rw [n0_eq]; push_cast; rfl
  have J_le_n0 : J ≤ n0 := by
    have : (J:ℝ) ≤ n0 := by
      have := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ r by linarith) (Nat.cast_nonneg (α := ℝ) J)
      linarith
    exact_mod_cast this
  have wpos : 0 < w := Nat.div_pos J_le_n0 (by omega)
  have Jw : J * w ≤ n0 := by rw [hw, mul_comm]; exact Nat.div_mul_le_self _ _
  -- primes outside the windows
  have cover : (Ioc n0 (2 * n0)).filter Nat.Prime ⊆
      (((range J).biUnion W) ∪ Ioc (n0 + J * w) (2 * n0)) ∪ E := by
    intro x hx
    obtain ⟨hx1, px⟩ := mem_filter.1 hx
    by_cases gx : gp x
    swap
    · exact mem_union_right _ (mem_filter.2 ⟨hx1, px, gx⟩)
    apply mem_union_left
    rw [mem_Ioc] at hx1
    rw [mem_union]
    by_cases c : x ≤ n0 + J * w
    · left
      rw [mem_biUnion]
      refine ⟨(x - n0 - 1) / w, ?_, ?_⟩
      · rw [mem_range]
        have : (x - n0 - 1) / w * w ≤ x - n0 - 1 := Nat.div_mul_le_self _ _
        by_contra cc
        have : J * w ≤ (x - n0 - 1) / w * w := Nat.mul_le_mul_right _ (by omega)
        omega
      · refine mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, px, gx⟩
        · have : (x - n0 - 1) / w * w ≤ x - n0 - 1 := Nat.div_mul_le_self _ _
          omega
        · have := Nat.lt_div_mul_add (a := x - n0 - 1) wpos
          rw [add_mul, one_mul]
          omega
    · right; rw [mem_Ioc]; omega
  have count : (((Ioc n0 (2 * n0)).filter Nat.Prime).card : ℝ) ≤
      ∑ i ∈ range J, ((W i).card : ℝ) + J + E.card := by
    have c1 := card_le_card cover
    have c0 := card_union_le (((range J).biUnion W) ∪ Ioc (n0 + J * w) (2 * n0)) E
    have c2 := card_union_le ((range J).biUnion W) (Ioc (n0 + J * w) (2 * n0))
    have c3 := card_biUnion_le (s := range J) (t := W)
    have c4 : (Ioc (n0 + J * w) (2 * n0)).card ≤ J := by
      rw [Nat.card_Ioc]
      have := Nat.lt_div_mul_add (a := n0) (show 0 < J by omega)
      rw [← hw] at this
      have : w * J = J * w := mul_comm _ _
      omega
    have : (((Ioc n0 (2 * n0)).filter Nat.Prime).card) ≤
        ∑ i ∈ range J, (W i).card + J + E.card := by
      omega
    exact_mod_cast this
  have pc := primes_count r rge
  rw [← n0_eq, ← n0R] at pc
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (((Ioc n0 (2 * n0)).filter Nat.Prime).card : ℝ) - E.card :=
    ⟨_, rfl⟩
  have hp' : (E.card : ℝ) * ((r : ℝ) + 1) ≤ 0.01 * n0 := hp
  have pc' : 0.65 * (n0 : ℝ) ≤ ((r : ℝ) + 1) * T := by
    rw [hT, mul_sub]
    have e1 : ((r : ℝ) + 1) * (E.card : ℝ) = (E.card : ℝ) * ((r : ℝ) + 1) := mul_comm _ _
    linarith
  -- pigeonhole
  obtain ⟨i, hi, big⟩ : ∃ i ∈ range J, (T - J) / J ≤ ((W i).card : ℝ) := by
    apply exists_le_of_sum_le (nonempty_range_iff.mpr (by omega))
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    linarith
  rw [mem_range] at hi
  have wle : (w:ℝ) ≤ n0 * r / (100 * t h m) := by
    have : (w:ℝ) ≤ n0 / J := Nat.cast_div_le
    refine this.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (n0:ℝ) * (100 * t h m) = n0 * r * (100 * t h m / r) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left J_lo (by positivity)
  set b := n0 + (i + 1) * w with hb
  have f_gt : ∀ p ∈ W i, n0 < p := fun p hp => by
    have := (mem_Ioc.1 (mem_filter.1 hp).1).1
    omega
  have f_le : ∀ p ∈ W i, p ≤ b := fun p hp => (mem_Ioc.1 (mem_filter.1 hp).1).2
  have f_ble : b ≤ 2 * n0 := by
    have : (i + 1) * w ≤ J * w := Nat.mul_le_mul_right _ (by omega)
    omega
  have f_lower : ∀ p ∈ W i, (b : ℝ) * (1 - r / (100 * t h m)) ≤ p := fun p hp => by
    have hp1 := (mem_Ioc.1 (mem_filter.1 hp).1).1
    have pN : b ≤ p + w := by
      rw [hb, add_mul, one_mul]; omega
    have pR : (b : ℝ) ≤ p + w := by exact_mod_cast pN
    have bge : (n0:ℝ) ≤ b := by exact_mod_cast (show n0 ≤ b by omega)
    have : (w:ℝ) ≤ b * (r / (100 * t h m)) := by
      refine wle.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bge (by positivity))
        (by positivity)
    rw [mul_sub, mul_one]
    linarith
  have f_card : (n0 : ℝ) / (202 * t h m) ≤ (W i).card :=
    le_trans (window_count' pc' (by exact_mod_cast J1) Jr rR tp (by linarith)) big
  have hb1 : n0 < b := by
    have : 0 < (i + 1) * w := Nat.mul_pos (by omega) wpos
    omega
  let σ0 : Setup := Setup.mk h m b (W i) hh large (fun p hp => (mem_filter.1 hp).2.1) f_gt f_le
    f_ble f_lower f_card (FullF h m b) (subset_refl _) (Nat.le_add_right _ _)
  have hfb := hf b hb1 f_ble σ0.b_le_D0' σ0.D0_lt'
  have hbig : (FullF h m b).card ≤ ((FullF h m b).filter gf).card + (FullF h m b).card / 16 := by
    have e := card_filter_add_card_filter_not (s := FullF h m b) (p := gf)
    have : ((FullF h m b).filter fun f => ¬ gf f).card ≤ (FullF h m b).card / 16 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; exact hfb
    omega
  exact ⟨Setup.mk h m b (W i) hh large (fun p hp => (mem_filter.1 hp).2.1) f_gt f_le f_ble
    f_lower f_card ((FullF h m b).filter gf) (filter_subset _ _) hbig, rfl, rfl,
    fun p hp => (mem_filter.1 hp).2.2, rfl⟩

end Young.Filler
