/- Source: claude-review-four, Young/Review/ModelAssembly.lean. -/
import WithBV.Four.FourFirst
import WithBV.Four.ModelLocal
import WithBV.Four.ModelBands

/-!
# (model) from the residue-class masses (four-density.tex Section 5)

`ModelMass` states, for the smoothed measure `σ` of Section 5, the mass of
every intersection of local failure events: it is (eq:class) summed over
the failing classes by the Chinese remainder theorem. From it, the banded
lower sieve (`Sieve.fundamental`), the local densities (`Local`) and the
band estimates (`Bands`) give `Model`.
-/

open Finset Filter Real
namespace Young.Review
open scoped Classical

/-- Failure at `l`: `l` divides `2v-1` or `2u-1 = 2L-2v-1`. -/
def fails (l : ℕ) (t : ℕ × ℕ × ℕ) : Prop := l ∣ 2*t.2.1-1 ∨ l ∣ 2*t.1-2*t.2.1-1

noncomputable def fi (t : ℕ × ℕ × ℕ) (l : ℕ) : ℝ := if fails l t then 1 else 0

/-- The triples of the model sum: stronger congruences, `p` in the window. -/
noncomputable def omega (X : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  (params8 (Yof X) (X/Yof X)).filter fun t => pval t ∈ pwin X (Yof X) (X/Yof X)

/-- (eq:class) of four-density.tex, summed over failing classes: for every
set `T` of odd primes up to `z = (log X)^12` with product at most
`(log X)^B`, the `σ`-mass of the triples failing at every `l ∈ T` is
`M0 prod rho_l` up to `XY/(log X)^A`. `σ` is at most the prime weights. -/
def ModelMass : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ A B : ℕ, ∀ᶠ X : ℝ in atTop, ∃ (σ : ℕ × ℕ × ℕ → ℝ) (M0 : ℝ),
    a*X*Yof X ≤ M0 ∧
    (∀ t ∈ omega X, 0 ≤ σ t ∧ σ t ≤ lam (pval t) * (lam (t.1-1) * lam t.2.2)) ∧
    ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime ∧ l ≠ 2 ∧ (l:ℝ) ≤ log X ^ 12) →
      (∏ l ∈ T, (l:ℝ)) ≤ log X ^ B →
      |∑ t ∈ omega X, σ t * ∏ l ∈ T, fi t l - M0 * ∏ l ∈ T, Local.rho l| ≤
        X*Yof X / log X ^ A

theorem window_eq (g : ℕ × ℕ × ℕ → ℝ) (X Y Q : ℝ) :
    ∑ p ∈ pwin X Y Q, lam p * F g Y Q p =
      ∑ t ∈ (params8 Y Q).filter (fun t => pval t ∈ pwin X Y Q),
        lam (pval t) * (lam (t.1-1) * lam t.2.2 * g t) := by
  simp_rw [F, mul_sum]
  rw [sum_filter, ← sum_fiberwise_of_maps_to (g := pval) (s := params8 Y Q)
    (t := pset Y Q) (fun t ht => mem_image_of_mem pval ht)]
  rw [← sum_filter_add_sum_filter_not (pset Y Q) (· ∈ pwin X Y Q)]
  have z : ∑ p ∈ (pset Y Q).filter (· ∉ pwin X Y Q),
      ∑ t ∈ (params8 Y Q).filter (fun t => pval t = p),
        (if pval t ∈ pwin X Y Q then lam (pval t) * (lam (t.1-1) * lam t.2.2 * g t) else 0) = 0 := by
    refine sum_eq_zero fun p hp => sum_eq_zero fun t ht => ?_
    rw [(mem_filter.mp ht).2, if_neg (mem_filter.mp hp).2]
  have hf : (pset Y Q).filter (· ∈ pwin X Y Q) = pwin X Y Q := by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
  rw [z, add_zero, hf]
  refine sum_congr rfl fun p hp => sum_congr rfl fun t ht => ?_
  have e := (mem_filter.mp ht).2
  rw [if_pos (e ▸ hp), ← e]

/-- The primes up to `z`, and the odd ones. -/
noncomputable def primesTo (z : ℝ) : Finset ℕ := (range (⌊z⌋₊+1)).filter Nat.Prime
noncomputable def oddPrimesTo (z : ℝ) : Finset ℕ := (primesTo z).filter (· ≠ 2)

noncomputable def Pi (z : ℝ) : ℝ := ∏ l ∈ primesTo z, (1 - 1/(l:ℝ))⁻¹

theorem Cz_eq (z : ℝ) (m : ℕ) :
    Cz z m = Pi z * ∏ l ∈ primesTo z, (if l ∣ m then (0:ℝ) else 1) := by
  unfold Cz Pi primesTo
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun l _ => by split <;> simp

theorem Az_eq (z : ℝ) {t : ℕ × ℕ × ℕ} (h1 : (2*t.2.1-1) % 2 = 1) (h2 : (2*t.1-2*t.2.1-1) % 2 = 1) :
    Az z t = Pi z ^ 2 * ∏ l ∈ oddPrimesTo z, (1 - fi t l) := by
  unfold Az
  rw [Cz_eq, Cz_eq]
  have two : ∀ m, m % 2 = 1 → ∏ l ∈ primesTo z, (if l ∣ m then (0:ℝ) else 1) =
      ∏ l ∈ oddPrimesTo z, (if l ∣ m then (0:ℝ) else 1) := by
    intro m hm
    unfold oddPrimesTo
    rw [prod_filter]
    refine prod_congr rfl fun l _ => ?_
    by_cases hl : l = 2
    · subst hl; simp [Nat.two_dvd_ne_zero.mpr hm]
    · simp [hl]
  rw [two _ h1, two _ h2]
  have : (∏ l ∈ oddPrimesTo z, (if l ∣ 2*t.2.1-1 then (0:ℝ) else 1)) *
      (∏ l ∈ oddPrimesTo z, (if l ∣ 2*t.1-2*t.2.1-1 then (0:ℝ) else 1)) =
      ∏ l ∈ oddPrimesTo z, (1 - fi t l) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    unfold fi fails
    by_cases a : l ∣ 2*t.2.1-1 <;> by_cases b : l ∣ 2*t.1-2*t.2.1-1 <;> simp [a, b]
  rw [← this]; ring

theorem Pi_pos (z : ℝ) : 0 < Pi z := by
  unfold Pi primesTo
  refine prod_pos fun l hl => ?_
  have : (2:ℝ) ≤ l := by exact_mod_cast (mem_filter.mp hl).2.two_le
  have : 0 < 1 - 1/(l:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  positivity

/-- `prod_{l <= z} (1-1/l)^{-1} <= z` by telescoping over all integers. -/
theorem Pi_le (z : ℝ) (hz : 1 ≤ z) : Pi z ≤ z := by
  unfold Pi primesTo
  set N := ⌊z⌋₊
  have each : ∀ n ∈ Icc 2 N, (1:ℝ) ≤ (1 - 1/(n:ℝ))⁻¹ := by
    intro n hn
    have : (2:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    have p : 0 < 1 - 1/(n:ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [one_le_inv₀ p]; have : 0 < 1/(n:ℝ) := by positivity
    linarith
  have sub : (range (N+1)).filter Nat.Prime ⊆ Icc 2 N := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_filter.mp hl
    exact mem_Icc.mpr ⟨h2.two_le, Nat.lt_succ_iff.mp (mem_range.mp h1)⟩
  have tel : ∀ M : ℕ, 1 ≤ M → ∏ n ∈ Icc 2 M, (1 - 1/(n:ℝ))⁻¹ = M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M h ih =>
      rw [prod_Icc_succ_top (by omega), ih]
      have : (1:ℝ) ≤ M := by exact_mod_cast h
      push_cast
      have M0 : (0:ℝ) < M := by linarith
      rw [show (1:ℝ) - 1/((M:ℝ)+1) = M/(M+1) by field_simp; ring, inv_div]
      field_simp
  have N1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hz)
  calc _ ≤ ∏ n ∈ Icc 2 N, (1 - 1/(n:ℝ))⁻¹ :=
        prod_le_prod_of_subset_of_one_le₀ sub (fun n hn => by
          have := each n (sub hn); linarith) fun n hn _ => each n hn
    _ = N := tel N N1
    _ ≤ z := Nat.floor_le (by linarith)

/-! ### Bands `(z^(2^-(i+1)), z^(2^-i)]` -/

noncomputable def bidx (z : ℝ) (l : ℕ) : ℕ := Nat.log 2 ⌊log z / log l⌋₊

noncomputable def band (z : ℝ) (i : ℕ) : Finset ℕ := (oddPrimesTo z).filter (bidx z · = i)

noncomputable def nb (z : ℝ) : ℕ := Nat.log 2 ⌊log z / log 3⌋₊ + 1

theorem mem_odd {z : ℝ} {l : ℕ} (h : l ∈ oddPrimesTo z) : l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ z := by
  unfold oddPrimesTo primesTo at h
  obtain ⟨⟨hr, pr⟩, h2⟩ := by simpa only [mem_filter] using h
  refine ⟨pr, ?_, ?_⟩
  · have := pr.two_le; omega
  · have : l ≤ ⌊z⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have z0 : 0 ≤ z := by
      by_contra hz; push_neg at hz
      have : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := pr.two_le; omega
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le z0)

theorem band_disj (z : ℝ) (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint (band z) := by
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro l hi hj
  exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem band_union (z : ℝ) (hz : 1 ≤ z) : (range (nb z)).biUnion (band z) = oddPrimesTo z := by
  ext l
  simp only [mem_biUnion, mem_range, band, mem_filter]
  constructor
  · rintro ⟨i, _, h, _⟩; exact h
  · intro h
    refine ⟨bidx z l, ?_, h, rfl⟩
    obtain ⟨pr, l3, lz⟩ := mem_odd h
    unfold bidx nb
    have l3r : (3:ℝ) ≤ l := by exact_mod_cast l3
    have lz0 : 0 ≤ log z := log_nonneg hz
    have lg3 : 0 < log (3:ℝ) := log_pos (by norm_num)
    have : log z / log l ≤ log z / log 3 :=
      div_le_div_of_nonneg_left lz0 lg3 (log_le_log (by norm_num) l3r)
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor this))

/-- `l ∈ band i` lies in `(y, y^2]` with `y = exp(log z / 2^(i+1))`. -/
theorem band_range {z : ℝ} {i l : ℕ} (h : l ∈ band z i) :
    log z / 2^(i+1) < log l ∧ 2^i * log l ≤ log z := by
  obtain ⟨ho, hb⟩ := mem_filter.mp h
  obtain ⟨pr, l3, lz⟩ := mem_odd ho
  have l3r : (3:ℝ) ≤ l := by exact_mod_cast l3
  have ll : 0 < log (l:ℝ) := log_pos (by linarith)
  have lzl : log (l:ℝ) ≤ log z := log_le_log (by linarith) lz
  have r1 : 1 ≤ log z / log l := by rw [le_div_iff₀ ll]; linarith
  have f1 : 1 ≤ ⌊log z / log l⌋₊ := Nat.le_floor (by exact_mod_cast r1)
  unfold bidx at hb
  constructor
  · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊log z / log l⌋₊
    rw [hb] at hlt
    have h2 : log z / log l < 2^(i+1) := by
      have hf := Nat.lt_floor_add_one (log z / log l)
      have hc : ((⌊log z / log l⌋₊ : ℕ):ℝ) + 1 ≤ ((2^(i+1) : ℕ):ℝ) := by exact_mod_cast hlt
      push_cast at hc; linarith
    rw [div_lt_iff₀ ll] at h2
    rw [div_lt_iff₀ (by positivity)]; linarith
  · have := Nat.pow_log_le_self 2 (show ⌊log z / log l⌋₊ ≠ 0 by omega)
    rw [hb] at this
    have : ((2^i : ℕ):ℝ) ≤ log z / log l :=
      (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    push_cast at this
    rwa [le_div_iff₀ ll] at this

theorem rho_le_three {l : ℕ} (hl : 3 ≤ l) : Local.rho l ≤ 3/(l:ℝ) := by
  have := Local.rho_le (show 2 ≤ l by omega)
  have l3 : (3:ℝ) ≤ l := by exact_mod_cast hl
  have : 2/((l:ℝ)-1) ≤ 3/l := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  linarith

theorem rho_le_58 {l : ℕ} (pr : l.Prime) (hl : 3 ≤ l) : Local.rho l ≤ 5/8 := by
  rcases Nat.lt_or_ge l 5 with h | h
  · interval_cases l
    · rw [Local.rho_three]
    · exact absurd pr (by decide)
  · have := Local.rho_le (show 2 ≤ l by omega)
    have l5 : (5:ℝ) ≤ l := by exact_mod_cast h
    have : 2/((l:ℝ)-1) ≤ 5/8 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

/-- The sum of `rho` over a band is at most 36. -/
theorem band_rho (z : ℝ) (hz : 1 ≤ z) (i : ℕ) : ∑ l ∈ band z i, Local.rho l ≤ 36 := by
  set y := exp (log z / 2^(i+1))
  have y1 : 1 ≤ y := one_le_exp (div_nonneg (log_nonneg hz) (by positivity))
  have sub : band z i ⊆ (Ioc ⌊y⌋₊ ⌊y^2⌋₊).filter Nat.Prime := by
    intro l hl
    obtain ⟨r1, r2⟩ := band_range hl
    obtain ⟨pr, l3, _⟩ := mem_odd (mem_filter.mp hl).1
    have l3r : (3:ℝ) ≤ l := by exact_mod_cast l3
    have l0 : (0:ℝ) < l := by linarith
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, pr⟩
    · have : y < l := by
        rw [← exp_log l0]; exact exp_lt_exp.mpr r1
      exact Nat.floor_lt (by linarith) |>.mpr this
    · apply Nat.le_floor
      have : log (l:ℝ) ≤ log (y^2) := by
        rw [log_pow, log_exp]
        have e : ((2:ℕ):ℝ) * (log z / 2^(i+1)) = log z / 2^i := by
          rw [pow_succ]; push_cast; field_simp
        rw [e, le_div_iff₀ (by positivity)]; linarith
      exact (log_le_log_iff l0 (by positivity)).mp this
  have rb := Bands.recip_band y y1
  calc ∑ l ∈ band z i, Local.rho l ≤ ∑ l ∈ band z i, 3 * (1/(l:ℝ)) :=
        sum_le_sum fun l hl => by
          have := rho_le_three (mem_odd (mem_filter.mp hl).1).2.1
          rw [mul_one_div]; exact this
    _ = 3 * ∑ l ∈ band z i, 1/(l:ℝ) := (mul_sum ..).symm
    _ ≤ 3 * ∑ p ∈ (Ioc ⌊y⌋₊ ⌊y^2⌋₊).filter Nat.Prime, 1/(p:ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
          fun _ _ _ => by positivity) (by norm_num)
    _ ≤ 36 := by linarith

theorem geo_sum (c : ℝ) (n : ℕ) :
    ∑ i ∈ range n, (c + 2*i)/2^i = 2*c + 4 - (2*c + 4*n + 4)/2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

theorem geo_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : ∑ i ∈ range n, (c + 2*i)/2^i ≤ 2*c + 4 := by
  rw [geo_sum]
  have : 0 ≤ (2*c + 4*n + 4)/2^n := by positivity
  linarith

theorem mem_band_iff {z : ℝ} {T : Finset ℕ} (hT : T ⊆ oddPrimesTo z) (i : ℕ) :
    T ∩ band z i = T.filter (bidx z · = i) := by
  ext l
  simp only [mem_inter, band, mem_filter]
  constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, hT h1, h2⟩

/-- An admissible set of primes has product at most `z^(4K+6)`. -/
theorem prod_le (z : ℝ) (hz : 1 ≤ z) (K : ℕ) (T : Finset ℕ) (hT : T ⊆ oddPrimesTo z)
    (hc : ∀ i ∈ range (nb z), (T ∩ band z i).card ≤ 2*(K+i) + 1) :
    ∏ l ∈ T, (l:ℝ) ≤ z^(4*K+6) := by
  have lz : 0 ≤ log z := log_nonneg hz
  have pos : ∀ l ∈ T, (0:ℝ) < l := fun l hl => by
    have := (mem_odd (hT hl)).2.1; exact_mod_cast (show 0 < l by omega)
  have maps : ∀ l ∈ T, bidx z l ∈ range (nb z) := by
    intro l hl
    have h := band_union z hz ▸ hT hl
    obtain ⟨i, hi, hli⟩ := mem_biUnion.mp h
    rwa [(mem_filter.mp hli).2]
  have hlog : ∑ l ∈ T, log (l:ℝ) ≤ (4*K+6) * log z := by
    rw [← sum_fiberwise_of_maps_to maps]
    calc ∑ i ∈ range (nb z), ∑ l ∈ T.filter (bidx z · = i), log (l:ℝ)
        ≤ ∑ i ∈ range (nb z), ((2*K+1:ℝ) + 2*i)/2^i * log z := by
          refine sum_le_sum fun i hi => ?_
          have card := hc i hi
          rw [mem_band_iff hT] at card
          calc ∑ l ∈ T.filter (bidx z · = i), log (l:ℝ)
              ≤ ∑ l ∈ T.filter (bidx z · = i), log z / 2^i := by
                refine sum_le_sum fun l hl => ?_
                obtain ⟨hlT, hb⟩ := mem_filter.mp hl
                have := (band_range (mem_filter.mpr ⟨hT hlT, hb⟩)).2
                rw [le_div_iff₀ (by positivity)]; linarith
            _ = (T.filter (bidx z · = i)).card * (log z / 2^i) := by
                rw [sum_const, nsmul_eq_mul]
            _ ≤ ((2*K+1:ℝ) + 2*i) * (log z / 2^i) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have : ((T.filter (bidx z · = i)).card : ℝ) ≤ ((2*(K+i)+1 : ℕ) : ℝ) := by
                  exact_mod_cast card
                push_cast at this; linarith
            _ = ((2*K+1:ℝ) + 2*i)/2^i * log z := by ring
      _ = (∑ i ∈ range (nb z), ((2*K+1:ℝ) + 2*i)/2^i) * log z := (sum_mul ..).symm
      _ ≤ (2*(2*K+1) + 4) * log z :=
          mul_le_mul_of_nonneg_right (geo_le _ (by positivity) _) lz
      _ = (4*K+6) * log z := by ring
  have z0 : 0 < z := by linarith
  calc ∏ l ∈ T, (l:ℝ) = exp (∑ l ∈ T, log (l:ℝ)) := by
        rw [exp_sum]; exact (prod_congr rfl fun l hl => exp_log (pos l hl)).symm
    _ ≤ exp ((4*K+6) * log z) := exp_le_exp.mpr hlog
    _ = z^(4*K+6) := by
        rw [← exp_log z0, ← exp_nat_mul, exp_log z0]; push_cast; ring_nf

/-- A family of sets of primes with products at most `D` has at most `D` members. -/
theorem card_le_of_prod {𝒜 : Finset (Finset ℕ)} {D : ℝ} (hD : 1 ≤ D)
    (hp : ∀ T ∈ 𝒜, ∀ l ∈ T, l.Prime) (hprod : ∀ T ∈ 𝒜, ∏ l ∈ T, (l:ℝ) ≤ D) :
    (𝒜.card : ℝ) ≤ D := by
  have maps : ∀ T ∈ 𝒜, (∏ l ∈ T, l) ∈ Icc 1 ⌊D⌋₊ := by
    intro T hT
    refine mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (prod_ne_zero_iff.mpr fun l hl => (hp T hT l hl).ne_zero), Nat.le_floor ?_⟩
    push_cast; exact hprod T hT
  have inj : Set.InjOn (fun T : Finset ℕ => ∏ l ∈ T, l) (𝒜 : Set (Finset ℕ)) := by
    intro T1 h1 T2 h2 he
    simp only at he
    rw [← Nat.primeFactors_prod (hp T1 h1), ← Nat.primeFactors_prod (hp T2 h2), he]
  have := card_le_card_of_injOn _ maps inj
  rw [Nat.card_Icc] at this
  calc (𝒜.card : ℝ) ≤ ((⌊D⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ = ⌊D⌋₊ := by simp
    _ ≤ D := Nat.floor_le (by linarith)

theorem one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 5/8) : exp (-(8/3)*x) ≤ 1 - x := by
  have p : 0 < 1 - x := by linarith
  have e := add_one_le_exp (x/(1-x))
  have : x/(1-x) + 1 = (1-x)⁻¹ := by field_simp; ring
  rw [this] at e
  have e2 : exp (-(x/(1-x))) ≤ 1 - x := by
    rw [exp_neg]; rw [inv_le_comm₀ (exp_pos _) p]; exact e
  have : -(8/3)*x ≤ -(x/(1-x)) := by
    rw [neg_mul, neg_le_neg_iff, div_le_iff₀ p]; nlinarith
  exact (exp_le_exp.mpr this).trans e2

theorem ratio_small : exp 168 * (8/3) ≤ (2:ℝ)^261 := by
  have e1 : (8/3:ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
  calc exp 168 * (8/3) ≤ exp 168 * exp 1 := mul_le_mul_of_nonneg_left e1 (exp_pos _).le
    _ = exp 169 := by rw [← exp_add]; norm_num
    _ ≤ exp (261 * log 2) := exp_le_exp.mpr (by have := log_two_gt_d9; linarith)
    _ = (2:ℝ)^261 := by rw [← exp_log (by norm_num : (0:ℝ) < 2), ← exp_nat_mul]; simp [exp_log]

theorem rho_props {z : ℝ} {l : ℕ} (h : l ∈ oddPrimesTo z) :
    0 ≤ Local.rho l ∧ Local.rho l ≤ 5/8 := by
  obtain ⟨pr, l3, _⟩ := mem_odd h
  exact ⟨Local.rho_nonneg l, rho_le_58 pr l3⟩

theorem band_sub {z : ℝ} {i : ℕ} : band z i ⊆ oddPrimesTo z := filter_subset _ _

/-- The model main term of the banded sieve is at least half the
independent prediction, with `K = 130`. -/
theorem main_lower (z : ℝ) (hz : 1 ≤ z) :
    (1/2) * ∏ l ∈ oddPrimesTo z, (1 - Local.rho l) ≤
      ∏ i ∈ range (nb z), Sieve.tr Local.rho (band z i) (· ≤ 2*(130+i)) +
      ∑ i ∈ range (nb z), Sieve.tr Local.rho (band z i) (· = 2*(130+i)+1) *
        ∏ j ∈ (range (nb z)).erase i, Sieve.tr Local.rho (band z j) (· ≤ 2*(130+j)) := by
  set s := range (nb z)
  set EU : ℕ → ℝ := fun i => Sieve.tr Local.rho (band z i) (· ≤ 2*(130+i)) with hEU
  set c : ℕ → ℝ := fun i => ∏ l ∈ band z i, (1 - Local.rho l) with hc
  set e : ℕ → ℝ := fun i => Bands.esum Local.rho (band z i) (2*(130+i)+1) with he
  have r01 : ∀ i, ∀ l ∈ band z i, 0 ≤ Local.rho l ∧ Local.rho l ≤ 1 := fun i l hl => by
    have := rho_props (band_sub hl); exact ⟨this.1, by linarith [this.2]⟩
  have cEU : ∀ i, c i ≤ EU i := fun i =>
    (Sieve.bonferroni Local.rho (band z i) (r01 i) (2*(130+i))).1 (by simp)
  have cexp : ∀ i, exp (-96) ≤ c i := by
    intro i
    have h1 : exp (-(8/3) * ∑ l ∈ band z i, Local.rho l) ≤ c i := by
      rw [mul_sum, exp_sum]
      exact prod_le_prod₀ (fun l _ => (exp_pos _).le) fun l hl =>
        one_sub_ge_exp (rho_props (band_sub hl)).1 (rho_props (band_sub hl)).2
    have h2 : exp (-96) ≤ exp (-(8/3) * ∑ l ∈ band z i, Local.rho l) := by
      apply exp_le_exp.mpr; have := band_rho z hz i; linarith
    linarith
  have EUpos : ∀ i, 0 < EU i := fun i => lt_of_lt_of_le (exp_pos _) ((cexp i).trans (cEU i))
  have tr_e : ∀ i, Sieve.tr Local.rho (band z i) (· = 2*(130+i)+1) = -e i := by
    intro i; rw [Bands.tr_eq, pow_succ, pow_mul]; simp [he]
  have e_le : ∀ i, e i ≤ exp 168 / 2^(2*(130+i)+1) * EU i := by
    intro i
    set m := 2*(130+i)+1
    have h1 := Bands.esum_le Local.rho (fun l => Local.rho_nonneg l) (band z i) m
    have S36 := band_rho z hz i
    have S0 : 0 ≤ ∑ l ∈ band z i, Local.rho l := sum_nonneg fun l _ => Local.rho_nonneg l
    have f0 : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    have h2 : (∑ l ∈ band z i, Local.rho l)^m / m.factorial ≤ 36^m / m.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ S0 S36 m) f0.le
    have h3 : (36:ℝ)^m / m.factorial ≤ exp 72 / 2^m := by
      have := pow_div_factorial_le_exp (x := (72:ℝ)) (by norm_num) m
      rw [show (36:ℝ)^m = 72^m / 2^m by rw [eq_div_iff (by positivity), ← mul_pow]; norm_num]
      rw [div_div, mul_comm, ← div_div]
      exact div_le_div_of_nonneg_right this (by positivity)
    have h4 : exp 72 / 2^m = exp 168 / 2^m * exp (-96) := by
      rw [div_mul_eq_mul_div, ← exp_add]; norm_num
    calc e i ≤ exp 168 / 2^m * exp (-96) := by rw [← h4]; exact h1.trans (h2.trans h3)
      _ ≤ exp 168 / 2^m * EU i :=
          mul_le_mul_of_nonneg_left ((cexp i).trans (cEU i)) (by positivity)
  -- sum of ratios
  have rsum : ∑ i ∈ s, exp 168 / 2^(2*(130+i)+1) ≤ 1/2 := by
    have eq : ∀ i, exp 168 / (2:ℝ)^(2*(130+i)+1) = exp 168 / 2^261 * (1/4)^i := by
      intro i
      rw [show 2*(130+i)+1 = 261 + 2*i by ring, pow_add, pow_mul]
      field_simp
      rw [← mul_pow]; norm_num
    rw [sum_congr rfl fun i _ => eq i, ← mul_sum]
    have g : ∑ i ∈ s, (1/4:ℝ)^i ≤ 4/3 := by
      rw [geom_sum_eq (by norm_num)]
      have : (0:ℝ) ≤ (1/4)^(nb z) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; nlinarith
    have rs := ratio_small
    have p0 : (0:ℝ) < 2^261 := by positivity
    calc exp 168 / 2^261 * ∑ i ∈ s, (1/4:ℝ)^i ≤ exp 168 / 2^261 * (4/3) :=
          mul_le_mul_of_nonneg_left g (by positivity)
      _ ≤ 1/2 := by
        with_reducible_and_instances rw [div_mul_eq_mul_div, div_le_iff₀ p0]
        rw [show exp 168 * (4/3) = 1/2 * (exp 168 * (8/3)) by ring]
        with_reducible_and_instances exact mul_le_mul_of_nonneg_left rs (by norm_num)
  -- assemble
  have Ppos : 0 < ∏ i ∈ s, EU i := prod_pos fun i _ => EUpos i
  have erase : ∀ i ∈ s, ∏ j ∈ s.erase i, EU j = (∏ j ∈ s, EU j) / EU i := by
    intro i hi
    rw [eq_div_iff (EUpos i).ne', mul_comm, mul_prod_erase s EU hi]
  have mainEq : ∏ i ∈ s, EU i + ∑ i ∈ s, Sieve.tr Local.rho (band z i) (· = 2*(130+i)+1) *
      ∏ j ∈ s.erase i, EU j = (∏ i ∈ s, EU i) * (1 - ∑ i ∈ s, e i / EU i) := by
    rw [mul_sub, mul_one, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [tr_e, erase i hi]; ring
  have ratio : ∑ i ∈ s, e i / EU i ≤ 1/2 := by
    refine le_trans (sum_le_sum fun i _ => ?_) rsum
    rw [div_le_iff₀ (EUpos i)]; exact e_le i
  have lowerEU : ∏ l ∈ oddPrimesTo z, (1 - Local.rho l) ≤ ∏ i ∈ s, EU i := by
    rw [← band_union z hz, prod_biUnion (band_disj z s)]
    exact prod_le_prod₀ (fun i _ => prod_nonneg fun l hl => by linarith [(r01 i l hl).2])
      fun i _ => cEU i
  show (1/2) * ∏ l ∈ oddPrimesTo z, (1 - Local.rho l) ≤
    ∏ i ∈ s, EU i + ∑ i ∈ s, Sieve.tr Local.rho (band z i) (· = 2*(130+i)+1) *
      ∏ j ∈ s.erase i, EU j
  rw [mainEq]
  nlinarith

theorem adm_card_le (z : ℝ) (hz : 1 ≤ z) (c : ℕ → ℕ → Prop) [∀ i, DecidablePred (c i)]
    (hc : ∀ i n, c i n → n ≤ 2*(130+i) + 1) :
    ((Sieve.adm (range (nb z)) (band z) c).card : ℝ) ≤ z^(4*130+6) := by
  apply card_le_of_prod (one_le_pow₀ hz)
  · intro T hT l hl
    have := (mem_powerset.mp (mem_filter.mp hT).1) hl
    rw [band_union z hz] at this
    exact (mem_odd this).1
  · intro T hT
    obtain ⟨h1, h2⟩ := mem_filter.mp hT
    have sub := mem_powerset.mp h1
    rw [band_union z hz] at sub
    exact prod_le z hz 130 T sub fun i hi => hc i _ (h2 i hi)

theorem Pi_sq (z : ℝ) (hz : 2 ≤ z) :
    Pi z ^ 2 = 4 * ∏ l ∈ oddPrimesTo z, ((1 - 1/(l:ℝ))^2)⁻¹ := by
  have h2 : 2 ∈ primesTo z := by
    unfold primesTo
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (by exact_mod_cast hz))),
      Nat.prime_two⟩
  have e : primesTo z = insert 2 (oddPrimesTo z) := by
    ext l; unfold oddPrimesTo; simp only [mem_insert, mem_filter]
    constructor
    · intro h; by_cases hl : l = 2
      · exact Or.inl hl
      · exact Or.inr ⟨h, hl⟩
    · rintro (rfl | ⟨h, _⟩)
      · exact h2
      · exact h
  unfold Pi
  rw [e, prod_insert (by unfold oddPrimesTo; simp), mul_pow, ← prod_pow]
  norm_num

theorem fi01 (t : ℕ × ℕ × ℕ) (l : ℕ) : fi t l = 0 ∨ fi t l = 1 := by
  unfold fi; split
  · right; rfl
  · left; rfl

/-- The sieve step at one scale. -/
theorem sieve_at (X : ℝ) (z : ℝ) (hz : z = log X ^ 12) (zR1 : 1 ≤ z) (σ : ℕ × ℕ × ℕ → ℝ)
    (M0 ε : ℝ) (hσ : ∀ t ∈ omega X, 0 ≤ σ t)
    (hmass : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime ∧ l ≠ 2 ∧ (l:ℝ) ≤ log X ^ 12) →
      (∏ l ∈ T, (l:ℝ)) ≤ log X ^ (12*(4*130+6)) →
      |∑ t ∈ omega X, σ t * ∏ l ∈ T, fi t l - M0 * ∏ l ∈ T, Local.rho l| ≤ ε) :
    M0 * (∏ i ∈ range (nb z), Sieve.tr Local.rho (band z i) (· ≤ 2*(130+i)) +
      ∑ i ∈ range (nb z), Sieve.tr Local.rho (band z i) (· = 2*(130+i)+1) *
        ∏ j ∈ (range (nb z)).erase i, Sieve.tr Local.rho (band z j) (· ≤ 2*(130+j))) -
      (((Sieve.adm (range (nb z)) (band z) (fun i n => n ≤ 2*(130+i))).card : ℝ) +
        ∑ i ∈ range (nb z), ((Sieve.adm (range (nb z)) (band z)
          (fun j n => if j = i then n = 2*(130+j) + 1 else n ≤ 2*(130+j))).card : ℝ)) * ε ≤
      ∑ t ∈ omega X, σ t * ∏ l ∈ oddPrimesTo z, (1 - fi t l) := by
  have fund := Sieve.fundamental (omega X) σ hσ fi fi01 Local.rho M0 ε
    (range (nb z)) (band z) (fun i => 2*(130+i)) (fun i _ => by simp) (band_disj z _)
    (fun T hT hc => by
      rw [band_union z zR1] at hT
      refine hmass T (fun l hl => ?_) ?_
      · obtain ⟨pr, l3, lz⟩ := mem_odd (hT hl)
        exact ⟨pr, by omega, hz ▸ lz⟩
      · have := prod_le z zR1 130 T hT hc
        rw [hz, ← pow_mul] at this; exact this)
  rwa [band_union z zR1] at fund

theorem nb_le (z : ℝ) (zR1 : 1 ≤ z) : (nb z : ℝ) ≤ z := by
  unfold nb
  set n := ⌊log z / log 3⌋₊
  have h1 : Nat.log 2 n ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact (Nat.lt_two_pow_self).le.trans (Nat.pow_log_le_self 2 h.ne')
  have l3 : 1 ≤ log (3:ℝ) := by
    rw [le_log_iff_exp_le (by norm_num)]; have := exp_one_lt_d9; linarith
  have h2 : (n:ℝ) ≤ log z := by
    have : (n:ℝ) ≤ log z / log 3 := Nat.floor_le (div_nonneg (log_nonneg zR1) (by linarith))
    exact this.trans (div_le_self (log_nonneg zR1) l3)
  have h3 : log z ≤ z - 1 := log_le_sub_one_of_pos (by linarith)
  have : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ h1
  push_cast at this ⊢
  linarith

theorem err_total (z : ℝ) (zR1 : 1 ≤ z) :
    (((Sieve.adm (range (nb z)) (band z) (fun i n => n ≤ 2*(130+i))).card : ℝ) +
      ∑ i ∈ range (nb z), ((Sieve.adm (range (nb z)) (band z)
        (fun j n => if j = i then n = 2*(130+j) + 1 else n ≤ 2*(130+j))).card : ℝ)) ≤
      (z + 1) * z^(4*130+6) := by
  have D0 := adm_card_le z zR1 (fun i n => n ≤ 2*(130+i)) fun i n h => by omega
  have Di : ∀ i ∈ range (nb z), ((Sieve.adm (range (nb z)) (band z)
      (fun j n => if j = i then n = 2*(130+j) + 1 else n ≤ 2*(130+j))).card : ℝ) ≤ z^(4*130+6) :=
    fun i _ => adm_card_le z zR1 _ fun j n h => by split_ifs at h <;> omega
  have := sum_le_sum Di
  rw [sum_const, card_range, nsmul_eq_mul] at this
  have nbz := nb_le z zR1
  rw [add_mul, one_mul, add_comm (z * _)]
  exact add_le_add D0 (this.trans (mul_le_mul_of_nonneg_right nbz
    (pow_nonneg (le_trans zero_le_one zR1) _)))

theorem err_small {L W P2 E : ℝ} (N : ℕ) (hL : 1 ≤ L) (W0 : 0 ≤ W) (P0 : 0 ≤ P2)
    (hP : P2 ≤ (L^12)^2) (hE : E ≤ (L^12 + 1) * (L^12)^N) (E0 : 0 ≤ E) :
    P2 * (E * (W / L^(12*N+40))) ≤ 2 * W / L^4 := by
  have Lp : 0 < L := by linarith
  have h1 : L^12 + 1 ≤ 2 * L^12 := by have : (1:ℝ) ≤ L^12 := one_le_pow₀ hL; linarith
  have bound : P2 * E ≤ 2 * L^(12*N+36) := by
    calc P2 * E ≤ (L^12)^2 * ((L^12 + 1) * (L^12)^N) := mul_le_mul hP hE E0 (by positivity)
      _ ≤ (L^12)^2 * ((2 * L^12) * (L^12)^N) := by gcongr
      _ = 2 * L^(12*N+36) := by ring
  calc P2 * (E * (W / L^(12*N+40))) = (P2 * E) * W / L^(12*N+40) := by ring
    _ ≤ (2 * L^(12*N+36)) * W / L^(12*N+40) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right bound W0) (by positivity)
    _ = 2 * W / L^4 := by
        rw [show 12*N+40 = (12*N+36) + 4 by ring, pow_add]; field_simp; ring

theorem combine {P2 M0 Main E ε S1 Msum R W a : ℝ} (ha : 0 < a) (W0 : 0 < W) (Pp : 0 < P2)
    (hM0 : a * W ≤ M0) (fund : M0 * Main - E * ε ≤ S1) (lower : P2 * S1 ≤ Msum)
    (ml : (1/2) * R ≤ Main) (key : 9/8 ≤ P2 * R) (err : P2 * (E * ε) ≤ (5/16) * a * W) :
    a/4 * W ≤ Msum := by
  have M0p : 0 ≤ M0 := le_trans (by positivity) hM0
  have s1 : P2 * (M0 * Main - E * ε) ≤ Msum := le_trans (mul_le_mul_of_nonneg_left fund Pp.le) lower
  have s2 : P2 * ((1/2) * R) ≤ P2 * Main := mul_le_mul_of_nonneg_left ml Pp.le
  have s3 : M0 * (9/16) ≤ M0 * (P2 * Main) := mul_le_mul_of_nonneg_left (by linarith) M0p
  nlinarith

/-- (model) of four-density.tex from the residue-class masses. -/
theorem model_of_mass (mass : ModelMass) : Model := by
  obtain ⟨a, ha, hm⟩ := mass
  refine ⟨a/4, by positivity, ?_⟩
  have big : ∀ᶠ X : ℝ in atTop, exp 2 ≤ log X ∧ 32/(5*a) ≤ log X ^ 4 :=
    (tendsto_log_atTop.eventually_ge_atTop _).and
      ((tendsto_pow_atTop (by norm_num : (4:ℕ) ≠ 0)).comp tendsto_log_atTop |>.eventually_ge_atTop _)
  filter_upwards [hm (12*(4*130+6) + 40) (12*(4*130+6)), big, eventually_gt_atTop 0]
    with X ⟨σ, M0, hM0, hσ, hmass⟩ ⟨lX, lX4⟩ X0
  have Y0 : 0 < Yof X := Yof_pos X
  have l1 : 6 ≤ log X := Recip.exp_two_gt.le.trans lX
  set z := log X ^ 12 with hz
  have z6 : 6 ≤ z := le_trans l1 (le_self_pow₀ (by linarith) (by norm_num))
  have zR1 : 1 ≤ z := by linarith
  set ε := X * Yof X / log X ^ (12*(4*130+6) + 40)
  have fund := sieve_at X z hz zR1 σ M0 ε (fun t ht => (hσ t ht).1) hmass
  -- the model sum dominates the sieved σ-sum
  have Az_form : ∀ t ∈ omega X, Az z t = Pi z ^ 2 * ∏ l ∈ oddPrimesTo z, (1 - fi t l) := by
    intro t ht
    obtain ⟨hp8, _⟩ := mem_filter.mp ht
    obtain ⟨hp, ⟨_, _, hv⟩⟩ := mem_filter.mp hp8
    obtain ⟨-, ⟨L1, L2, v1, v2, -, -, -, -, -⟩⟩ := mem_filter.mp hp
    have vL : t.2.1 < t.1 := by
      have : (t.2.1:ℝ) < t.1 := by linarith
      exact_mod_cast this
    exact Az_eq z (by omega) (by omega)
  have p01 : ∀ t, 0 ≤ ∏ l ∈ oddPrimesTo z, (1 - fi t l) := fun t =>
    prod_nonneg fun l _ => by rcases fi01 t l with h | h <;> rw [h] <;> norm_num
  have lower : Pi z ^ 2 * ∑ t ∈ omega X, σ t * ∏ l ∈ oddPrimesTo z, (1 - fi t l) ≤
      ∑ p ∈ pwin X (Yof X) (X/Yof X), lam p * F (Az z) (Yof X) (X/Yof X) p := by
    rw [window_eq, mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [Az_form t ht]
    have w := (hσ t ht).2
    have := mul_le_mul_of_nonneg_right w (mul_nonneg (sq_nonneg (Pi z)) (p01 t))
    nlinarith [this]
  have er := Local.euler_ratio (oddPrimesTo z) fun l hl => by
    unfold oddPrimesTo at hl; obtain ⟨h1, h2⟩ := mem_filter.mp hl
    exact ⟨(mem_filter.mp h1).2, h2⟩
  have key : 9/8 ≤ Pi z ^ 2 * ∏ l ∈ oddPrimesTo z, (1 - Local.rho l) := by
    rw [Pi_sq z (by linarith), mul_assoc, ← prod_mul_distrib]
    have : ∏ l ∈ oddPrimesTo z, ((1 - 1/(l:ℝ))^2)⁻¹ * (1 - Local.rho l) =
        ∏ l ∈ oddPrimesTo z, (1 - Local.rho l) * ((1 - 1/(l:ℝ))^2)⁻¹ :=
      prod_congr rfl fun l _ => by ring
    rw [this]; linarith
  have Pp : 0 < Pi z ^ 2 := by have := Pi_pos z; positivity
  have Pi2 : Pi z ^ 2 ≤ (log X ^ 12)^2 := pow_le_pow_left₀ (Pi_pos z).le (Pi_le z zR1) 2
  have E0 : 0 ≤ (((Sieve.adm (range (nb z)) (band z) (fun i n => n ≤ 2*(130+i))).card : ℝ) +
      ∑ i ∈ range (nb z), ((Sieve.adm (range (nb z)) (band z)
        (fun j n => if j = i then n = 2*(130+j) + 1 else n ≤ 2*(130+j))).card : ℝ)) :=
    add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have es := err_small (4*130+6) (by linarith) (mul_pos X0 Y0).le Pp.le Pi2 (err_total z zR1) E0
  have fin : 2 * (X * Yof X) / log X ^ 4 ≤ (5/16) * a * (X * Yof X) := by
    rw [div_le_iff₀ (by positivity)]
    have h : (5/16)*a*(32/(5*a)) = 2 := by field_simp; ring
    have h2 : 2 ≤ (5/16)*a*log X^4 := by
      have := mul_le_mul_of_nonneg_left lX4 (le_of_lt (by positivity : 0 < (5/16)*a))
      linarith
    have W0 := mul_pos X0 Y0
    nlinarith [mul_le_mul_of_nonneg_left h2 W0.le]
  rw [mul_assoc]
  exact combine ha (mul_pos X0 Y0) Pp (by rw [← mul_assoc]; exact hM0) fund lower (main_lower z zR1) key (es.trans fin)

end Young.Review
