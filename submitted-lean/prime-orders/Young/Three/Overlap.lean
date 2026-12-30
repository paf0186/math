/- Source: claude-six-products, Young/Three/Overlap.lean. -/
import Mathlib

/-!
# three.tex (6): change of variables `θ' = Wθ` on the arcs of a box

For centers `a/d` with `D ≤ d < 2D`, the images `fract(Wa/d)` are spaced at
least `1/(4D^2)`.  A center with `(W,d) = g` shares its image with at most
`g - 1` others of the same `d`, and the image fixes `d` given `g`.  With the
weight `1/g`, each image therefore carries total weight at most the number of
divisors of `W` below `2D`.
-/

open Real Finset MeasureTheory

namespace Young.Three

/-- Points of `V` within `ρ` of `x`, for `V` spaced at least `s` and `2ρ ≤ K s`. -/
theorem card_near (V : Finset ℝ) {s ρ : ℝ} (K : ℕ) (hs : 0 < s)
    (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → s ≤ |v - v'|) (hρ : 2 * ρ ≤ K * s) (x : ℝ) :
    (V.filter fun v => |x - v| ≤ ρ).card ≤ K + 1 := by
  set f : ℝ → ℕ := fun v => ⌊(v - (x - ρ)) / s⌋₊
  have hmap : ∀ v ∈ V.filter (fun v => |x - v| ≤ ρ), f v ∈ range (K + 1) := by
    intro v hv
    rw [mem_filter, abs_le] at hv
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hs]
    linarith
  have hinj : Set.InjOn f (V.filter fun v => |x - v| ≤ ρ) := by
    intro v hv v' hv' he
    rw [mem_coe, mem_filter, abs_le] at hv hv'
    by_contra hne
    have h1 := hsep v hv.1 v' hv'.1 hne
    have a0 : 0 ≤ (v - (x - ρ)) / s := div_nonneg (by linarith) hs.le
    have a1 : 0 ≤ (v' - (x - ρ)) / s := div_nonneg (by linarith) hs.le
    have f1 := Nat.floor_le a0
    have f2 := Nat.lt_floor_add_one ((v - (x - ρ)) / s)
    have f3 := Nat.floor_le a1
    have f4 := Nat.lt_floor_add_one ((v' - (x - ρ)) / s)
    simp only [f] at he
    rw [he] at f1 f2
    have : |v - v'| / s < 1 := by
      rw [show |v - v'| / s = |(v - v') / s| by rw [abs_div, abs_of_pos hs], abs_lt]
      have e : (v - v') / s = (v - (x - ρ)) / s - (v' - (x - ρ)) / s := by ring
      constructor <;> linarith
    rw [div_lt_one hs] at this
    linarith
  calc _ ≤ (range (K + 1)).card := card_le_card_of_injOn f hmap hinj
    _ = K + 1 := card_range _

theorem integral_window (φ : ℝ → ℝ) (v ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫ y in -ρ..ρ, φ (v + y) = ∫ x, (Set.Icc (v - ρ) (v + ρ)).indicator φ x := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_add_left]
  ring_nf

theorem integral_three (φ : ℝ → ℝ) (hc : Continuous φ) (hp : Function.Periodic φ 1) :
    ∫ x, (Set.Icc (-1 : ℝ) 2).indicator φ x = 3 * ∫ x in (0 : ℝ)..1, φ x := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have ii : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b => hc.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii (-1) 0) (ii 0 2),
    ← intervalIntegral.integral_add_adjacent_intervals (ii 0 1) (ii 1 2)]
  have e1 : ∫ x in (-1 : ℝ)..0, φ x = ∫ x in (0 : ℝ)..1, φ x := by
    simpa using hp.intervalIntegral_add_eq (-1) 0
  have e2 : ∫ x in (1 : ℝ)..2, φ x = ∫ x in (0 : ℝ)..1, φ x := by
    have := hp.intervalIntegral_add_eq 1 0
    norm_num at this; exact this
  rw [e1, e2]; ring

/-- Windows of radius `ρ` about points of `[0,1)` spaced at least `s`, `2ρ ≤ K s`. -/
theorem sum_windows (φ : ℝ → ℝ) (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hp : Function.Periodic φ 1) (V : Finset ℝ) (hV : ∀ v ∈ V, 0 ≤ v ∧ v < 1) {s ρ : ℝ}
    (K : ℕ) (hs : 0 < s) (hsep : ∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → s ≤ |v - v'|)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ : 2 * ρ ≤ K * s) :
    ∑ v ∈ V, ∫ y in -ρ..ρ, φ (v + y) ≤ 3 * (K + 1) * ∫ x in (0 : ℝ)..1, φ x := by
  have hint : ∀ v ∈ V, Integrable ((Set.Icc (v - ρ) (v + ρ)).indicator φ) := fun v _ =>
    (hc.integrableOn_Icc).integrable_indicator measurableSet_Icc
  simp_rw [integral_window φ _ ρ hρ0]
  rw [← integral_finsetSum V hint]
  have hI : Integrable (fun x => ((K : ℝ) + 1) * (Set.Icc (-1 : ℝ) 2).indicator φ x) :=
    ((hc.integrableOn_Icc).integrable_indicator measurableSet_Icc).const_mul _
  calc ∫ x, ∑ v ∈ V, (Set.Icc (v - ρ) (v + ρ)).indicator φ x
      ≤ ∫ x, ((K : ℝ) + 1) * (Set.Icc (-1 : ℝ) 2).indicator φ x := by
        refine integral_mono (integrable_finsetSum V hint) hI fun x => ?_
        have hsum : ∑ v ∈ V, (Set.Icc (v - ρ) (v + ρ)).indicator φ x =
            ((V.filter fun v => |x - v| ≤ ρ).card : ℝ) * φ x := by
          rw [Finset.card_filter, Nat.cast_sum, sum_mul]
          refine sum_congr rfl fun v _ => ?_
          by_cases h : |x - v| ≤ ρ
          · have h' := abs_le.mp h
            rw [Set.indicator_of_mem (show x ∈ Set.Icc (v - ρ) (v + ρ) from
              ⟨by linarith, by linarith⟩), if_pos h]
            simp
          · rw [Set.indicator_of_notMem (show x ∉ Set.Icc (v - ρ) (v + ρ) from fun hx =>
              h (abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩)), if_neg h]
            simp
        rw [hsum]
        by_cases hx : x ∈ Set.Icc (-1 : ℝ) 2
        · rw [Set.indicator_of_mem hx]
          have hc' := card_near V K hs hsep hρ x
          have hc'' : ((V.filter fun v => |x - v| ≤ ρ).card : ℝ) ≤ K + 1 := by
            exact_mod_cast hc'
          exact mul_le_mul_of_nonneg_right (by convert hc'' using 3) (h0 x)
        · rw [Set.indicator_of_notMem hx, mul_zero]
          have : (V.filter fun v => |x - v| ≤ ρ) = ∅ := by
            rw [filter_eq_empty_iff]
            intro v hv hxv
            rw [abs_le] at hxv
            apply hx
            obtain ⟨a, b⟩ := hV v hv
            constructor <;> linarith
          rw [this, card_empty, Nat.cast_zero, zero_mul]
    _ = ((K : ℝ) + 1) * ∫ x, (Set.Icc (-1 : ℝ) 2).indicator φ x := integral_const_mul _ _
    _ = 3 * (K + 1) * ∫ x in (0 : ℝ)..1, φ x := by rw [integral_three φ hc hp]; ring

/-- `fract(Wa/d)` times `d` is an integer. -/
theorem fract_mul_den (W a d : ℕ) (hd : 0 < d) :
    ∃ n : ℤ, Int.fract ((W : ℝ) * a / d) * d = n := by
  refine ⟨W * a - d * ⌊(W : ℝ) * a / d⌋, ?_⟩
  rw [Int.fract]
  have : (d : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem fract_sep (W a d a' d' : ℕ) (hd : 0 < d) (hd' : 0 < d')
    (hne : Int.fract ((W : ℝ) * a / d) ≠ Int.fract ((W : ℝ) * a' / d')) :
    1 / ((d : ℝ) * d') ≤ |Int.fract ((W : ℝ) * a / d) - Int.fract ((W : ℝ) * a' / d')| := by
  obtain ⟨n, hn⟩ := fract_mul_den W a d hd
  obtain ⟨n', hn'⟩ := fract_mul_den W a' d' hd'
  set x := Int.fract ((W : ℝ) * a / d)
  set x' := Int.fract ((W : ℝ) * a' / d')
  have hdd : (0 : ℝ) < d * d' := by positivity
  have key : (x - x') * (d * d') = ((n * d' - n' * d : ℤ) : ℝ) := by
    push_cast; rw [← hn, ← hn']; ring
  have hz : (n * d' - n' * d : ℤ) ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, mul_eq_zero] at key
    rcases key with h | h
    · exact hne (sub_eq_zero.mp h)
    · exact hdd.ne' h
  have h1 : (1 : ℝ) ≤ |((n * d' - n' * d : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  rw [← key, abs_mul, abs_of_pos hdd] at h1
  rw [div_le_iff₀ hdd]
  exact h1

/-- If `fract(Wa/d) = fract(Wa'/d)` then `a ≡ a' mod d/(W,d)`. -/
theorem modEq_of_fract (W a a' d : ℕ) (hd : 0 < d)
    (he : Int.fract ((W : ℝ) * a / d) = Int.fract ((W : ℝ) * a' / d)) :
    a ≡ a' [MOD d / Nat.gcd W d] := by
  have hdr : (d : ℝ) ≠ 0 := by positivity
  have h1 : ((W : ℝ) * a / d) - (W * a' / d) =
      ((⌊(W : ℝ) * a / d⌋ - ⌊(W : ℝ) * a' / d⌋ : ℤ) : ℝ) := by
    push_cast; rw [← Int.self_sub_fract, ← Int.self_sub_fract ((W : ℝ) * a' / d), he]; ring
  set k : ℤ := ⌊(W : ℝ) * a / d⌋ - ⌊(W : ℝ) * a' / d⌋
  have h2 : (W : ℤ) * ((a' : ℤ) - a) = d * (-k) := by
    have : (W : ℝ) * a - W * a' = d * k := by
      rw [← h1]; field_simp
    have : (W : ℝ) * ((a' : ℝ) - a) = d * (-k) := by linarith
    exact_mod_cast this
  have hdvd : (d : ℤ) ∣ (W : ℤ) * ((a' : ℤ) - a) := ⟨-k, h2⟩
  set g := Nat.gcd W d
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hcop : Nat.Coprime (d / g) (W / g) := (Nat.coprime_div_gcd_div_gcd hg).symm
  have hW : (W : ℤ) = g * (W / g : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left W d)).symm
  have hD : (d : ℤ) = g * (d / g : ℕ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right W d)).symm
  rw [hW, hD, mul_assoc] at hdvd
  have hdvd' : ((d / g : ℕ) : ℤ) ∣ ((W / g : ℕ) : ℤ) * ((a' : ℤ) - a) :=
    (mul_dvd_mul_iff_left (by exact_mod_cast hg.ne')).mp hdvd
  have := (Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop)).dvd_of_dvd_mul_left hdvd'
  exact (Nat.modEq_iff_dvd).mpr this

/-- At most `(W,d)` residues `a < d` share the same image. -/
theorem card_fiber_le (W d : ℕ) (hd : 0 < d) (A : Finset ℕ) (hA : ∀ a ∈ A, a < d)
    (hfr : ∀ a ∈ A, ∀ a' ∈ A, Int.fract ((W : ℝ) * a / d) = Int.fract ((W : ℝ) * a' / d)) :
    A.card ≤ Nat.gcd W d := by
  set g := Nat.gcd W d
  set q := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hq : d = g * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right W d)).symm
  have hq0 : 0 < q := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hq; omega)
  have hmap : ∀ a ∈ A, a / q ∈ range g := by
    intro a ha
    rw [mem_range, Nat.div_lt_iff_lt_mul hq0]
    have := hA a ha; rw [hq] at this; exact this
  have hinj : Set.InjOn (fun a => a / q) A := by
    intro a ha a' ha' he
    have hm := modEq_of_fract W a a' d hd (hfr a ha a' ha')
    have h1 := Nat.div_add_mod a q
    have h2 := Nat.div_add_mod a' q
    simp only at he
    unfold Nat.ModEq at hm
    rw [← h1, ← h2, he, hm]
  calc A.card ≤ (range g).card := card_le_card_of_injOn _ hmap hinj
    _ = g := card_range g

/-- Given `(W,d) = (W,d')` and reduced `a/d`, `a'/d'` with the same image, `d = d'`. -/
theorem den_eq (W a d a' d' : ℕ) (hd : 0 < d) (hd' : 0 < d')
    (ha : Nat.Coprime a d) (ha' : Nat.Coprime a' d') (hg : Nat.gcd W d = Nat.gcd W d')
    (he : Int.fract ((W : ℝ) * a / d) = Int.fract ((W : ℝ) * a' / d')) : d = d' := by
  have hg0 : 0 < Nat.gcd W d := Nat.gcd_pos_of_pos_right _ hd
  obtain ⟨W1, hW1⟩ := Nat.gcd_dvd_left W d
  obtain ⟨q, hq⟩ := Nat.gcd_dvd_right W d
  obtain ⟨q', hq'⟩ := Nat.gcd_dvd_right W d'
  rw [← hg] at hq'
  have dv : ∀ m k : ℕ, m = Nat.gcd W d * k → m / Nat.gcd W d = k := fun m k h => by
    rw [h]; exact Nat.mul_div_cancel_left k hg0
  have hW1q : Nat.Coprime W1 q := by
    have := Nat.coprime_div_gcd_div_gcd (m := W) (n := d) hg0
    rwa [dv W W1 hW1, dv d q hq] at this
  have hW1q' : Nat.Coprime W1 q' := by
    have := Nat.coprime_div_gcd_div_gcd (m := W) (n := d') (hg ▸ hg0)
    rwa [← hg, dv W W1 hW1, dv d' q' hq'] at this
  have haq : Nat.Coprime a q := Nat.Coprime.coprime_dvd_right ⟨Nat.gcd W d, hq.trans (mul_comm _ _)⟩ ha
  have haq' : Nat.Coprime a' q' :=
    Nat.Coprime.coprime_dvd_right ⟨Nat.gcd W d, hq'.trans (mul_comm _ _)⟩ ha'
  have hdr : (d : ℝ) ≠ 0 := by positivity
  have hdr' : (d' : ℝ) ≠ 0 := by positivity
  have h1 : ((W : ℝ) * a / d) - (W * a' / d') =
      ((⌊(W : ℝ) * a / d⌋ - ⌊(W : ℝ) * a' / d'⌋ : ℤ) : ℝ) := by
    push_cast; rw [← Int.self_sub_fract, ← Int.self_sub_fract ((W : ℝ) * a' / d'), he]; ring
  set k : ℤ := ⌊(W : ℝ) * a / d⌋ - ⌊(W : ℝ) * a' / d'⌋
  have h1' : (W : ℝ) * a * d' - W * a' * d = k * d * d' := by
    have e : (W : ℝ) * a * d' - W * a' * d = ((W : ℝ) * a / d - W * a' / d') * (d * d') := by
      first | (field_simp; ring) | field_simp
    rw [e, h1]; ring
  have hWr : (W : ℝ) = Nat.gcd W d * W1 := by exact_mod_cast hW1
  have hqr : (d : ℝ) = Nat.gcd W d * q := by exact_mod_cast hq
  have hqr' : (d' : ℝ) = Nat.gcd W d * q' := by exact_mod_cast hq'
  have hG : ((Nat.gcd W d : ℕ) : ℝ) ≠ 0 := by positivity
  have h2r : (W1 : ℝ) * a * q' - W1 * a' * q = k * q * q' := by
    have : ((Nat.gcd W d : ℕ) : ℝ) ^ 2 * ((W1 : ℝ) * a * q' - W1 * a' * q - k * q * q') = 0 := by
      rw [hWr, hqr, hqr'] at h1'; linear_combination h1'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) hG
    · linarith
  have h2 : ((W1 : ℤ) * a * q' : ℤ) - W1 * a' * q = k * q * q' := by exact_mod_cast h2r
  have d1 : (q : ℤ) ∣ ((W1 * a : ℕ) : ℤ) * q' := ⟨k * q' + W1 * a', by push_cast; linarith⟩
  have d2 : (q' : ℤ) ∣ ((W1 * a' : ℕ) : ℤ) * q := ⟨-(k * q) + W1 * a, by push_cast; linarith⟩
  have c1 : Nat.Coprime q (W1 * a) := Nat.Coprime.mul_right hW1q.symm haq.symm
  have c2 : Nat.Coprime q' (W1 * a') := Nat.Coprime.mul_right hW1q'.symm haq'.symm
  have e1 : q ∣ q' := c1.dvd_of_dvd_mul_left (by exact_mod_cast d1)
  have e2 : q' ∣ q := c2.dvd_of_dvd_mul_left (by exact_mod_cast d2)
  rw [hq, hq', Nat.dvd_antisymm e1 e2]

/-- Arc centers `a/d`, `0 ≤ a < d`, `(a,d) = 1`, `D ≤ d < 2D`. -/
def boxCenters (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ico D (2 * D)).sigma fun d => (range d).filter fun a => Nat.Coprime a d

/-- Total weight `Σ 1/(W,d)` of the centers with a given image is at most the number of
divisors of `W` below `2D`. -/
theorem fiber_weight (W D : ℕ) (hW : 1 ≤ W) (v : ℝ) :
    ∑ c ∈ (boxCenters D).filter (fun c => Int.fract ((W : ℝ) * c.2 / c.1) = v),
      (1 / (Nat.gcd W c.1 : ℝ)) ≤ ((W.divisors.filter (· < 2 * D)).card : ℝ) := by
  classical
  set A : ℕ → Finset ℕ := fun d => ((range d).filter fun a => Nat.Coprime a d).filter
    fun a => Int.fract ((W : ℝ) * a / d) = v
  have e1 : ∑ c ∈ (boxCenters D).filter (fun c => Int.fract ((W : ℝ) * c.2 / c.1) = v),
      (1 / (Nat.gcd W c.1 : ℝ)) = ∑ d ∈ Ico D (2 * D), ((A d).card : ℝ) / Nat.gcd W d := by
    rw [sum_filter, boxCenters, sum_sigma]
    refine sum_congr rfl fun d _ => ?_
    simp only [A, card_filter, Nat.cast_sum]
    rw [sum_div]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [e1]
  set Dv := (Ico D (2 * D)).filter fun d => (A d).Nonempty
  have e2 : ∀ d ∈ Ico D (2 * D), ((A d).card : ℝ) / Nat.gcd W d ≤ if (A d).Nonempty then 1 else 0 := by
    intro d hd
    have hd0 : 0 < d := by rw [mem_Ico] at hd; omega
    have hg : (0 : ℝ) < Nat.gcd W d := by exact_mod_cast Nat.gcd_pos_of_pos_right _ hd0
    split_ifs with hne
    · rw [div_le_one hg]
      have := card_fiber_le W d hd0 (A d)
        (fun a ha => by simp only [A, mem_filter, mem_range] at ha; exact ha.1.1)
        (fun a ha a' ha' => by
          simp only [A, mem_filter] at ha ha'; rw [ha.2, ha'.2])
      exact_mod_cast this
    · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
  calc ∑ d ∈ Ico D (2 * D), ((A d).card : ℝ) / Nat.gcd W d
      ≤ ∑ d ∈ Ico D (2 * D), (if (A d).Nonempty then (1 : ℝ) else 0) := sum_le_sum e2
    _ = (Dv.card : ℝ) := by rw [← sum_filter]; simp [Dv]
    _ ≤ _ := by
        have : Dv.card ≤ (W.divisors.filter (· < 2 * D)).card := by
          refine card_le_card_of_injOn (fun d => Nat.gcd W d) (fun d hd => ?_) ?_
          · rw [Finset.mem_coe] at hd ⊢
            rw [mem_filter, mem_Ico] at hd
            rw [mem_filter, Nat.mem_divisors]
            refine ⟨⟨Nat.gcd_dvd_left W d, by omega⟩, ?_⟩
            have := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right W d)
            show Nat.gcd W d < 2 * D
            omega
          · intro d hd d' hd' he
            simp only [Dv, coe_filter, Set.mem_setOf_eq, mem_Ico] at hd hd'
            obtain ⟨a, ha⟩ := hd.2
            obtain ⟨a', ha'⟩ := hd'.2
            simp only [A, mem_filter, mem_range] at ha ha'
            exact den_eq W a d a' d' (by omega) (by omega) ha.1.2 ha'.1.2 he
              (ha.2.trans ha'.2.symm)
        exact_mod_cast this

/-- three.tex (6), the change of variables: the arcs of a box, weighted by `1/(W,d)` and
pulled back by `θ ↦ Wθ`, cover the circle at most `9 M` times, `M` the number of divisors
of `W` below `2D`. -/
theorem overlap (φ : ℝ → ℝ) (hc : Continuous φ) (h0 : ∀ x, 0 ≤ φ x)
    (hp : Function.Periodic φ 1) (W D : ℕ) (hW : 1 ≤ W) (hD : 1 ≤ D) (L N : ℝ) (hL : 0 ≤ L)
    (hN : 0 < N) (hrad : (W : ℝ) * L / N * D ^ 2 ≤ 1) :
    ∑ c ∈ boxCenters D, (1 / (Nat.gcd W c.1 : ℝ)) *
        ∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N)) ≤
      27 * ((W.divisors.filter (· < 2 * D)).card : ℝ) * (N / W) * ∫ x in (0 : ℝ)..1, φ x := by
  classical
  set M : ℝ := ((W.divisors.filter (· < 2 * D)).card : ℝ)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hD0 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set ρ := (W : ℝ) * L / N
  have hρ0 : 0 ≤ ρ := by positivity
  have hρD : ρ * D ^ 2 ≤ 1 := hrad
  have hρ1 : ρ ≤ 1 := le_trans (le_mul_of_one_le_right hρ0 (by nlinarith)) hρD
  set x : (Σ _ : ℕ, ℕ) → ℝ := fun c => Int.fract ((W : ℝ) * c.2 / c.1)
  set Ψ : ℝ → ℝ := fun v => ∫ y in -ρ..ρ, φ (v + y)
  have hΨ0 : ∀ v, 0 ≤ Ψ v := fun v =>
    intervalIntegral.integral_nonneg (by linarith) fun y _ => h0 _
  have hstep : ∀ c : Σ _ : ℕ, ℕ,
      ∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N)) = (N / W) * Ψ (x c) := by
    intro c
    set β : ℝ := (W : ℝ) * c.2 / c.1
    have hWN : (W : ℝ) / N ≠ 0 := by positivity
    rw [show (∫ u in -L..L, φ (W * ((c.2 : ℝ) / c.1 + u / N))) =
        ∫ u in -L..L, φ ((W / N) * u + β) by
      congr 1; funext u; congr 1; simp only [β]; ring]
    rw [intervalIntegral.integral_comp_mul_add _ hWN, smul_eq_mul, inv_div]
    congr 1
    have e3 : ∫ y in -ρ..ρ, φ (β + y) = ∫ z in β + -ρ..β + ρ, φ z :=
      intervalIntegral.integral_comp_add_left (fun z => φ z) β
    rw [show (W : ℝ) / N * -L + β = β + -ρ by simp only [ρ]; ring,
      show (W : ℝ) / N * L + β = β + ρ by simp only [ρ]; ring, ← e3]
    simp only [Ψ, x]
    congr 1; funext y
    have := (hp.int_mul ⌊β⌋) (Int.fract β + y)
    rw [mul_one] at this
    have h2 : β + y = Int.fract β + y + ⌊β⌋ := by linarith [Int.fract_add_floor β]
    rw [h2, this]
  simp_rw [hstep]
  have hsum : ∑ c ∈ boxCenters D, 1 / (Nat.gcd W c.1 : ℝ) * ((N / W) * Ψ (x c)) =
      (N / W) * ∑ c ∈ boxCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) := by
    rw [mul_sum]; refine sum_congr rfl fun c _ => by ring
  rw [hsum]
  set V := (boxCenters D).image x
  have hfib : ∑ c ∈ boxCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) ≤ M * ∑ v ∈ V, Ψ v := by
    rw [← sum_fiberwise_of_maps_to (g := x) (t := V) (fun c hc => mem_image_of_mem x hc), mul_sum]
    refine sum_le_sum fun v _ => ?_
    have e4 : ∑ c ∈ (boxCenters D).filter (fun c => x c = v), 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c) =
        (∑ c ∈ (boxCenters D).filter (fun c => x c = v), 1 / (Nat.gcd W c.1 : ℝ)) * Ψ v := by
      rw [sum_mul]
      refine sum_congr rfl fun c hc => ?_
      rw [(mem_filter.mp hc).2]
    rw [e4]
    exact mul_le_mul_of_nonneg_right (fiber_weight W D hW v) (hΨ0 v)
  have hwin : ∑ v ∈ V, Ψ v ≤ 3 * (8 + 1) * ∫ z in (0 : ℝ)..1, φ z := by
    have := sum_windows φ hc h0 hp V (s := 1 / (4 * D ^ 2)) (ρ := ρ)
      (fun v hv => by
        obtain ⟨c, -, rfl⟩ := mem_image.mp hv
        exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) 8
      (by positivity)
      (fun v hv v' hv' hne => by
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
        obtain ⟨c', hc', rfl⟩ := mem_image.mp hv'
        simp only [boxCenters, mem_sigma, mem_Ico] at hc hc'
        have hd1 : 0 < c.1 := by omega
        have hd2 : 0 < c'.1 := by omega
        refine le_trans ?_ (fract_sep W c.2 c.1 c'.2 c'.1 hd1 hd2 hne)
        have h1 : (c.1 : ℝ) < 2 * D := by exact_mod_cast hc.1.2
        have h2 : (c'.1 : ℝ) < 2 * D := by exact_mod_cast hc'.1.2
        have h3 : (0 : ℝ) < c.1 := by exact_mod_cast hd1
        have h4 : (0 : ℝ) < c'.1 := by exact_mod_cast hd2
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith)
      hρ0 hρ1 (by
        rw [show ((8 : ℕ) : ℝ) * (1 / (4 * D ^ 2)) = 2 / D ^ 2 by push_cast; field_simp; ring,
          le_div_iff₀ (by positivity)]
        linarith)
    calc ∑ v ∈ V, Ψ v = ∑ v ∈ V, ∫ y in -ρ..ρ, φ (v + y) := rfl
      _ ≤ _ := this
      _ = _ := by push_cast; ring
  have hI0 : 0 ≤ ∫ z in (0 : ℝ)..1, φ z :=
    intervalIntegral.integral_nonneg (by norm_num) fun y _ => h0 _
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  calc (N / W) * ∑ c ∈ boxCenters D, 1 / (Nat.gcd W c.1 : ℝ) * Ψ (x c)
      ≤ (N / W) * (M * (3 * (8 + 1) * ∫ z in (0 : ℝ)..1, φ z)) := by
        gcongr
        exact hfib.trans (mul_le_mul_of_nonneg_left hwin hM0)
    _ = 27 * M * (N / W) * ∫ x in (0 : ℝ)..1, φ x := by ring

end Young.Three
