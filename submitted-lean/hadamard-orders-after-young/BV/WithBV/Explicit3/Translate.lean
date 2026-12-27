/- Source: claude-lean-analytic, Young/Explicit3/Translate.lean. -/
/-
The translated-arcs estimate of smaller-full.tex Appendix A ("Proof of the sharper
estimate"): for an exponential sum over primes larger than `X`,
`(∑_r 1/φ(r)) ∫_{arcs} |F|² ≤ ∫_0^1 |F|²`, the sum over squarefree `r ≤ X` whose
prime factors exceed `T`, provided `Y > 2 T³ X²`.
-/
import WithBV.Circle.VinogradovMajorArcEval
import WithBV.Circle.LinBasic
import Mathlib.Algebra.Order.Chebyshev

open Real Complex Finset MeasureTheory intervalIntegral
open RHDirect.Vinogradov

namespace Young.Explicit3

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- The arcs of radius `T/Y` about all fractions with denominator at most `T`. -/
def Arc (T : ℕ) (Y : ℝ) : Set ℝ :=
  {α | ∃ q : ℕ, 1 ≤ q ∧ q ≤ T ∧ ∃ b : ℤ, |α - b / q| ≤ T / Y}

/-- Squarefree `r ≤ X` with every prime factor above `T`. -/
def Rough (T X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun r => Squarefree r ∧ ∀ p ∈ r.primeFactors, T < p

/-- The exponential sum `F(α) = ∑_{n ∈ S} c n e(n α)`. -/
def Fsum (S : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ := ∑ n ∈ S, c n * ee ((n : ℝ) * α)

theorem Fsum_add_int (S : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) (k : ℤ) :
    Fsum S c (α + k) = Fsum S c α := by
  unfold Fsum
  refine sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (α + k) = (n : ℝ) * α + ((n * k : ℤ) : ℝ) by push_cast; ring,
    Young.Linear.e_int_mul_period]

theorem Arc_add_int (T : ℕ) (Y : ℝ) (α : ℝ) (k : ℤ) : α + k ∈ Arc T Y ↔ α ∈ Arc T Y := by
  constructor
  · rintro ⟨q, h1, h2, b, hb⟩
    refine ⟨q, h1, h2, b - k * q, ?_⟩
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    convert hb using 2; push_cast; field_simp; ring
  · rintro ⟨q, h1, h2, b, hb⟩
    refine ⟨q, h1, h2, b + k * q, ?_⟩
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    convert hb using 2; push_cast; field_simp; ring

theorem norm_sum_sq_le_card' (s : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ a ∈ s, z a‖ ^ 2 ≤ s.card * ∑ a ∈ s, ‖z a‖ ^ 2 := by
  calc ‖∑ a ∈ s, z a‖ ^ 2 ≤ (∑ a ∈ s, ‖z a‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- Ramanujan sums at a prime larger than `r`: `∑_{(a,r)=1} e(na/r) = μ(r)`. -/
theorem ramanujan_large_prime {r n : ℕ} (hr : 1 ≤ r) (hn : n.Prime) (hrn : r < n) :
    ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), ee ((n : ℝ) * ((a : ℝ) / r)) =
      (ArithmeticFunction.moebius r : ℂ) := by
  have hsum := ramanujanSum_eq_sum_moebius r n (by omega)
  have g : Nat.gcd r n = 1 := by
    rw [Nat.gcd_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hn).mpr fun h => by
      have := Nat.le_of_dvd (by omega) h; omega
  rw [g, Nat.divisors_one, sum_singleton, Nat.div_one] at hsum
  unfold ramanujanSum at hsum
  simp only [Nat.cast_one, one_mul] at hsum
  rw [← hsum]
  refine sum_congr rfl fun a _ => ?_
  congr 1; ring

/-- One modulus: `|F(α)|² ≤ φ(r) ∑_{(a,r)=1} |F(α + a/r)|²` when `r` is squarefree and
every frequency is a prime larger than `r`. -/
theorem one_modulus (S : Finset ℕ) (c : ℕ → ℂ) {r : ℕ} (hr : 1 ≤ r) (sq : Squarefree r)
    (hS : ∀ n ∈ S, n.Prime ∧ r < n) (α : ℝ) :
    ‖Fsum S c α‖ ^ 2 ≤
      r.totient * ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), ‖Fsum S c (α + a / r)‖ ^ 2 := by
  have key : ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r), Fsum S c (α + a / r) =
      (ArithmeticFunction.moebius r : ℂ) * Fsum S c α := by
    unfold Fsum
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have e1 : ∀ a : ℕ, c n * ee ((n : ℝ) * (α + a / r)) =
        c n * ee ((n : ℝ) * α) * ee ((n : ℝ) * ((a : ℝ) / r)) := by
      intro a; rw [mul_assoc, ← e_add]; congr 2; ring
    simp_rw [e1, ← mul_sum]
    rw [ramanujan_large_prime hr (hS n hn).1 (hS n hn).2]
    ring
  have mu : ‖(ArithmeticFunction.moebius r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ArithmeticFunction.moebius_apply_of_squarefree sq]
    simp
  have cs := norm_sum_sq_le_card' ((range r).filter (fun a => Nat.Coprime a r))
    (fun a => Fsum S c (α + a / r))
  rw [key, norm_mul, mu, one_mul] at cs
  have card : (((range r).filter (fun a => Nat.Coprime a r)).card : ℝ) = r.totient := by
    rw [Nat.totient]; congr 1; congr 1; ext a; simp [Nat.coprime_comm]
  rwa [card] at cs

theorem coprime_of_rough {T r q : ℕ} (hr : r ≠ 0) (hrough : ∀ p ∈ r.primeFactors, T < p)
    (hq : 1 ≤ q) (hqT : q ≤ T) : Nat.Coprime r q := by
  apply Nat.coprime_of_dvd
  intro p pp pr pq
  have := hrough p (Nat.mem_primeFactors.mpr ⟨pp, pr, hr⟩)
  have := Nat.le_of_dvd (by omega) pq
  omega

/-- At most one translate `Arc + a/r` contains a given point. -/
theorem translate_unique {T X : ℕ} {Y : ℝ} (hY : 2 * (T : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y) (T1 : 1 ≤ T)
    {β : ℝ} {r a r' a' : ℕ} (hr : r ∈ Rough T X) (ha : a ∈ (range r).filter (fun a => Nat.Coprime a r))
    (hr' : r' ∈ Rough T X) (ha' : a' ∈ (range r').filter (fun a => Nat.Coprime a r'))
    (h1 : β - a / r ∈ Arc T Y) (h2 : β - a' / r' ∈ Arc T Y) : r = r' ∧ a = a' := by
  simp only [Rough, mem_filter, mem_Icc] at hr hr'
  simp only [mem_filter, mem_range] at ha ha'
  obtain ⟨⟨r1, rX⟩, rsq, rrough⟩ := hr
  obtain ⟨⟨r1', rX'⟩, rsq', rrough'⟩ := hr'
  obtain ⟨q, q1, qT, b, hb⟩ := h1
  obtain ⟨q', q1', qT', b', hb'⟩ := h2
  have Ypos : 0 < Y := lt_of_le_of_lt (by positivity) hY
  have rq : Nat.Coprime r q := coprime_of_rough (by omega) rrough q1 qT
  have rq' : Nat.Coprime r q' := coprime_of_rough (by omega) rrough q1' qT'
  have r'q : Nat.Coprime r' q := coprime_of_rough (by omega) rrough' q1 qT
  have r'q' : Nat.Coprime r' q' := coprime_of_rough (by omega) rrough' q1' qT'
  -- the integer numerator of the difference of the two centres
  set N : ℤ := ((a : ℤ) * q + b * r) * r' * q' - ((a' : ℤ) * q' + b' * r') * r * q with hN
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hr0' : (r' : ℝ) ≠ 0 := by exact_mod_cast (show r' ≠ 0 by omega)
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hq0' : (q' : ℝ) ≠ 0 := by exact_mod_cast (show q' ≠ 0 by omega)
  have Dform : ((a : ℝ) / r + b / q) - ((a' : ℝ) / r' + b' / q') = (N : ℝ) / (r * q * r' * q') := by
    rw [hN]; push_cast; field_simp
  have Dsmall : |((a : ℝ) / r + b / q) - ((a' : ℝ) / r' + b' / q')| ≤ 2 * T / Y := by
    have : ((a : ℝ) / r + b / q) - ((a' : ℝ) / r' + b' / q') =
        (β - a' / r' - b' / q') - (β - a / r - b / q) := by ring
    rw [this]
    calc _ ≤ |β - a' / r' - b' / q'| + |β - a / r - b / q| := abs_sub _ _
      _ ≤ T / Y + T / Y := add_le_add hb' hb
      _ = 2 * T / Y := by ring
  have N0 : N = 0 := by
    by_contra hne
    have N1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      have : (1 : ℤ) ≤ |N| := Int.one_le_abs hne
      exact_mod_cast this
    have den : (r : ℝ) * q * r' * q' ≤ (X : ℝ) ^ 2 * (T : ℝ) ^ 2 := by
      have a1 : (r : ℝ) ≤ X := by exact_mod_cast rX
      have a2 : (r' : ℝ) ≤ X := by exact_mod_cast rX'
      have a3 : (q : ℝ) ≤ T := by exact_mod_cast qT
      have a4 : (q' : ℝ) ≤ T := by exact_mod_cast qT'
      calc (r : ℝ) * q * r' * q' = (r * r') * (q * q') := by ring
        _ ≤ (X * X) * (T * T) := by gcongr
        _ = _ := by ring
    have dpos : (0 : ℝ) < r * q * r' * q' := by positivity
    rw [Dform, abs_div, abs_of_pos dpos] at Dsmall
    have : 1 / ((X : ℝ) ^ 2 * (T : ℝ) ^ 2) ≤ 2 * T / Y := by
      calc 1 / ((X : ℝ) ^ 2 * (T : ℝ) ^ 2) ≤ 1 / ((r : ℝ) * q * r' * q') :=
            one_div_le_one_div_of_le dpos den
        _ ≤ |(N : ℝ)| / ((r : ℝ) * q * r' * q') := div_le_div_of_nonneg_right N1 dpos.le
        _ ≤ _ := Dsmall
    have Tp : (0 : ℝ) < T := by exact_mod_cast T1
    have Xp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
    rw [div_le_div_iff₀ (by positivity) Ypos] at this
    nlinarith
  -- `r ∣ r'` and `r' ∣ r`
  have e : ((a : ℤ) * q + b * r) * r' * q' = ((a' : ℤ) * q' + b' * r') * r * q := by omega
  have d1 : (r : ℤ) ∣ (a : ℤ) * q * q' * r' := ⟨(a' * q' + b' * r') * q - b * r' * q', by linear_combination e⟩
  have d2 : (r' : ℤ) ∣ (a' : ℤ) * q' * q * r := ⟨(a * q + b * r) * q' - b' * r * q, by linear_combination -e⟩
  have c1 : IsCoprime (r : ℤ) ((a : ℤ) * q * q') := by
    rw [show (a : ℤ) * q * q' = ((a * q * q' : ℕ) : ℤ) by push_cast; ring, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.coprime_comm.mp ha.2) rq) rq'
  have c2 : IsCoprime (r' : ℤ) ((a' : ℤ) * q' * q) := by
    rw [show (a' : ℤ) * q' * q = ((a' * q' * q : ℕ) : ℤ) by push_cast; ring, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.coprime_comm.mp ha'.2) r'q') r'q
  have rr : r = r' := by
    have x1 : (r : ℤ) ∣ r' := c1.dvd_of_dvd_mul_left d1
    have x2 : (r' : ℤ) ∣ r := c2.dvd_of_dvd_mul_left d2
    exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp x1) (Int.natCast_dvd_natCast.mp x2)
  subst rr
  refine ⟨rfl, ?_⟩
  have e' : ((a : ℤ) * q + b * r) * q' = ((a' : ℤ) * q' + b' * r) * q := by
    have hr0z : (r : ℤ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
    apply mul_right_cancel₀ hr0z
    linear_combination e
  have d3 : (r : ℤ) ∣ ((a : ℤ) - a') * (q * q') := ⟨b' * q - b * q', by linear_combination e'⟩
  have c3 : IsCoprime (r : ℤ) ((q : ℤ) * q') := by
    rw [show (q : ℤ) * q' = ((q * q' : ℕ) : ℤ) by push_cast; ring, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.mul_right rq rq'
  have d4 : (r : ℤ) ∣ (a : ℤ) - a' := c3.dvd_of_dvd_mul_right d3
  obtain ⟨k, hk⟩ := d4
  have : k = 0 := by
    have h1 : (a : ℤ) < r := by exact_mod_cast ha.1
    have h2 : (a' : ℤ) < r := by exact_mod_cast ha'.1
    have h3 : (0 : ℤ) ≤ a := by positivity
    have h4 : (0 : ℤ) ≤ a' := by positivity
    have hrp : (0 : ℤ) < r := by exact_mod_cast (show 0 < r by omega)
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with h | h
    · nlinarith
    · nlinarith
  subst this
  omega

theorem Arc_measurable (T : ℕ) (Y : ℝ) : MeasurableSet (Arc T Y) := by
  have : Arc T Y = ⋃ q ∈ Icc 1 T, ⋃ b : ℤ, {α : ℝ | |α - b / q| ≤ T / Y} := by
    ext α
    simp only [Arc, Set.mem_setOf_eq, Set.mem_iUnion, mem_Icc, exists_prop]
    constructor
    · rintro ⟨q, h1, h2, b, hb⟩; exact ⟨q, ⟨h1, h2⟩, b, hb⟩
    · rintro ⟨q, ⟨h1, h2⟩, b, hb⟩; exact ⟨q, h1, h2, b, hb⟩
  rw [this]
  refine Finset.measurableSet_biUnion _ fun q _ => MeasurableSet.iUnion fun b => ?_
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem Fsum_continuous (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (Fsum S c) := by
  unfold Fsum; have := Young.Linear.continuous_e; fun_prop

theorem ii_indicator {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable (s.indicator f) volume a b := by
  rw [intervalIntegrable_iff]
  exact ((hf.continuousOn.integrableOn_compact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc).indicator hs

theorem ii_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have e : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by
    funext x; simp [Finset.sum_apply]
  rw [e]; exact IntervalIntegrable.sum s h

/-- `|F|²` on the translate `Arc + d`. -/
def tr (S : Finset ℕ) (c : ℕ → ℂ) (T : ℕ) (Y d : ℝ) : ℝ → ℝ :=
  {β : ℝ | β - d ∈ Arc T Y}.indicator (fun β => ‖Fsum S c β‖ ^ 2)

theorem tr_shift (S : Finset ℕ) (c : ℕ → ℂ) (T : ℕ) (Y d α : ℝ) :
    (Arc T Y).indicator (fun α => ‖Fsum S c (α + d)‖ ^ 2) α = tr S c T Y d (α + d) := by
  unfold tr
  by_cases h : α ∈ Arc T Y
  · have h' : α + d ∈ {β : ℝ | β - d ∈ Arc T Y} := by
      simp only [Set.mem_setOf_eq, add_sub_cancel_right]; exact h
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
  · have h' : α + d ∉ {β : ℝ | β - d ∈ Arc T Y} := by
      simp only [Set.mem_setOf_eq, add_sub_cancel_right]; exact h
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

theorem tr_periodic (S : Finset ℕ) (c : ℕ → ℂ) (T : ℕ) (Y d : ℝ) :
    Function.Periodic (tr S c T Y d) 1 := by
  intro β
  unfold tr
  have h1 : β + 1 - d = (β - d) + ((1 : ℤ) : ℝ) := by push_cast; ring
  have hm : (β + 1 ∈ {β : ℝ | β - d ∈ Arc T Y}) ↔ (β ∈ {β : ℝ | β - d ∈ Arc T Y}) := by
    simp only [Set.mem_setOf_eq, h1, Arc_add_int]
  have hF : ‖Fsum S c (β + 1)‖ ^ 2 = ‖Fsum S c β‖ ^ 2 := by
    rw [show β + 1 = β + ((1 : ℤ) : ℝ) by push_cast; ring, Fsum_add_int]
  by_cases h : β ∈ {β : ℝ | β - d ∈ Arc T Y}
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, hF]
  · rw [Set.indicator_of_notMem (fun h' => h (hm.mp h')), Set.indicator_of_notMem h]

theorem tr_ii (S : Finset ℕ) (c : ℕ → ℂ) (T : ℕ) (Y d : ℝ) (a b : ℝ) :
    IntervalIntegrable (tr S c T Y d) volume a b :=
  ii_indicator ((Arc_measurable T Y).preimage (by fun_prop)) (by have := Fsum_continuous S c; fun_prop) a b

/-- Translation: `∫_0^1 1_Arc(α) |F(α + d)|² = ∫_0^1 1_{Arc + d}(β) |F(β)|²`. -/
theorem integral_translate (S : Finset ℕ) (c : ℕ → ℂ) (T : ℕ) (Y d : ℝ) :
    ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S c (α + d)‖ ^ 2) α =
      ∫ β in (0 : ℝ)..1, tr S c T Y d β := by
  simp_rw [tr_shift]
  rw [intervalIntegral.integral_comp_add_right (tr S c T Y d) d, zero_add]
  have := (tr_periodic S c T Y d).intervalIntegral_add_eq d 0
  rw [zero_add, add_comm] at this
  exact this

/-- The translated-arcs estimate. -/
theorem translated_arcs (S : Finset ℕ) (c : ℕ → ℂ) {T X : ℕ} {Y : ℝ} (T1 : 1 ≤ T)
    (hY : 2 * (T : ℝ) ^ 3 * (X : ℝ) ^ 2 < Y) (hS : ∀ n ∈ S, n.Prime ∧ X < n) :
    (∑ r ∈ Rough T X, 1 / (r.totient : ℝ)) *
        ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S c α‖ ^ 2) α ≤
      ∫ α in (0 : ℝ)..1, ‖Fsum S c α‖ ^ 2 := by
  classical
  have Fc := Fsum_continuous S c
  have Fc2 : Continuous fun α => ‖Fsum S c α‖ ^ 2 := by fun_prop
  have meas := Arc_measurable T Y
  set I := (Rough T X).sigma fun r => (range r).filter (fun a => Nat.Coprime a r)
  have shiftii : ∀ d : ℝ, IntervalIntegrable
      ((Arc T Y).indicator (fun α => ‖Fsum S c (α + d)‖ ^ 2)) volume 0 1 :=
    fun d => ii_indicator meas (by fun_prop) 0 1
  have step : ∀ r ∈ Rough T X,
      1 / (r.totient : ℝ) * ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S c α‖ ^ 2) α ≤
        ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ∫ β in (0 : ℝ)..1, tr S c T Y ((a : ℝ) / r) β := by
    intro r hr
    have hr' := hr
    simp only [Rough, mem_filter, mem_Icc] at hr'
    obtain ⟨⟨r1, rX⟩, sq, _⟩ := hr'
    have tp : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    simp_rw [← integral_translate S c T Y]
    rw [← intervalIntegral.integral_finsetSum (fun a _ => shiftii _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((ii_indicator meas Fc2 0 1).const_mul _)
      (ii_sum _ _ fun a _ => shiftii _) fun α _ => ?_
    by_cases hα : α ∈ Arc T Y
    · simp only [Set.indicator_of_mem hα]
      have := one_modulus S c r1 sq (fun n hn => ⟨(hS n hn).1, by have := (hS n hn).2; omega⟩) α
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ tp]
      linarith
    · simp only [Set.indicator_of_notMem hα, mul_zero]
      exact sum_nonneg fun a _ => by first | positivity | simp
  have one : ∀ β : ℝ, ∑ x ∈ I, tr S c T Y ((x.2 : ℝ) / x.1) β ≤ ‖Fsum S c β‖ ^ 2 := by
    intro β
    set J := I.filter fun x : (Σ _ : ℕ, ℕ) => β - (x.2 : ℝ) / x.1 ∈ Arc T Y
    have card : J.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      simp only [J, I, mem_filter, mem_sigma] at hx hy
      obtain ⟨e1, e2⟩ := translate_unique hY T1 hx.1.1 (mem_filter.mpr hx.1.2) hy.1.1 (mem_filter.mpr hy.1.2) hx.2 hy.2
      rcases x with ⟨r, a⟩; rcases y with ⟨r', a'⟩
      simp only at e1 e2; subst e1; subst e2; rfl
    have hsum : ∑ x ∈ I, tr S c T Y ((x.2 : ℝ) / x.1) β = (J.card : ℝ) * ‖Fsum S c β‖ ^ 2 := by
      rw [← sum_filter_add_sum_filter_not I (fun x : (Σ _ : ℕ, ℕ) => β - (x.2 : ℝ) / x.1 ∈ Arc T Y)]
      rw [sum_eq_zero (s := I.filter fun x : (Σ _ : ℕ, ℕ) => ¬ β - (x.2 : ℝ) / x.1 ∈ Arc T Y)
        (fun x hx => by
          unfold tr; exact Set.indicator_of_notMem (by simpa using (mem_filter.mp hx).2) _), add_zero]
      rw [sum_congr rfl (fun x hx => by
        unfold tr; exact Set.indicator_of_mem (by simpa using (mem_filter.mp hx).2) _),
        sum_const, nsmul_eq_mul]
    rw [hsum]
    have hc : (J.card : ℝ) ≤ 1 := by exact_mod_cast card
    nlinarith [sq_nonneg ‖Fsum S c β‖]
  calc (∑ r ∈ Rough T X, 1 / (r.totient : ℝ)) *
        ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S c α‖ ^ 2) α
      = ∑ r ∈ Rough T X, 1 / (r.totient : ℝ) *
          ∫ α in (0 : ℝ)..1, (Arc T Y).indicator (fun α => ‖Fsum S c α‖ ^ 2) α := by rw [sum_mul]
    _ ≤ ∑ r ∈ Rough T X, ∑ a ∈ (range r).filter (fun a => Nat.Coprime a r),
          ∫ β in (0 : ℝ)..1, tr S c T Y ((a : ℝ) / r) β := sum_le_sum step
    _ = ∫ β in (0 : ℝ)..1, ∑ x ∈ I, tr S c T Y ((x.2 : ℝ) / x.1) β := by
        rw [intervalIntegral.integral_finsetSum (fun x _ => tr_ii S c T Y _ 0 1), sum_sigma]
    _ ≤ _ := intervalIntegral.integral_mono_on (by norm_num)
        (ii_sum _ _ fun x _ => tr_ii S c T Y _ 0 1) (Fc2.intervalIntegrable 0 1) fun β _ => one β

end

end Young.Explicit3
