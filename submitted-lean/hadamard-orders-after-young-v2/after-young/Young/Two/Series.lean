/- Source: claude-six-products and codex-young-two, Young/Two/Series.lean. -/
import Young.Filler.AssemblyFinal
import Young.Filler.Minor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# two.tex Section 3: the singular series for two products

`c_d(m) = Σ_{g | (d,m)} μ(d/g) g`, so
`Σ_{d≤T} c_d(m)/d^2 = Σ_{g | m, g ≤ T} (1/g) Σ_{l ≤ T/g} μ(l)/l^2 ≥ 1/4`.
-/

open Real Finset

namespace Young.Filler

theorem e_eq_one_iff_int (x : ℝ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((x : ℂ)) = n := by
      have := hn; rw [show 2 * (π : ℂ) * Complex.I * x = x * (2 * π * Complex.I) by ring] at this
      exact mul_right_cancel₀ h2 this
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- `Σ_{a<d} e(-am/d) = d [d | m]`. -/
theorem sum_e_range (m d : ℕ) (hd : 0 < d) :
    ∑ a ∈ range d, e (-((a : ℝ) * m / d)) = if d ∣ m then (d : ℂ) else 0 := by
  set ζ := e (-((m : ℝ) / d))
  have hterm : ∀ a : ℕ, e (-((a : ℝ) * m / d)) = ζ ^ a := by
    intro a
    rw [← Minor.e_nat_mul]; congr 1; ring
  simp_rw [hterm]
  have hd' : (d : ℝ) ≠ 0 := by positivity
  split_ifs with hdm
  · obtain ⟨q, rfl⟩ := hdm
    have : ζ = 1 := by
      simp only [ζ]
      rw [show -(((d * q : ℕ) : ℝ) / d) = ((-(q : ℤ) : ℤ) : ℝ) by push_cast; field_simp]
      exact e_int _
    simp [this]
  · have hζ1 : ζ ≠ 1 := by
      intro h
      obtain ⟨n, hn⟩ := (e_eq_one_iff_int _).mp h
      apply hdm
      have : (m : ℝ) = d * (-n) := by field_simp at hn; push_cast; linarith
      have : (m : ℤ) = d * (-n) := by exact_mod_cast this
      exact Int.natCast_dvd_natCast.mp ⟨-n, this⟩
    have hζd : ζ ^ d = 1 := by
      simp only [ζ]
      rw [← Minor.e_nat_mul, show (d : ℝ) * -((m : ℝ) / d) = ((-(m : ℤ) : ℤ) : ℝ) by
        push_cast; field_simp]
      exact e_int _
    rw [geom_sum_eq hζ1, hζd, sub_self, zero_div]

/-- Grouping `a < d` by `(a,d)`. -/
theorem sum_range_eq_sum_ram (m d : ℕ) (hd : 0 < d) :
    ∑ a ∈ range d, e (-((a : ℝ) * m / d)) = ∑ g ∈ d.divisors, ram m g := by
  unfold ram
  rw [sum_sigma']
  symm
  refine Finset.sum_bij' (fun x _ => x.2 * (d / x.1))
    (fun a _ => ⟨d / Nat.gcd a d, a / Nat.gcd a d⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hx ⊢
    obtain ⟨⟨hg, -⟩, ha, -⟩ := hx
    have hg0 : 0 < x.1 := Nat.pos_of_dvd_of_pos hg hd
    calc x.2 * (d / x.1) < x.1 * (d / x.1) :=
          Nat.mul_lt_mul_of_pos_right ha (Nat.div_pos (Nat.le_of_dvd hd hg) hg0)
      _ = d := Nat.mul_div_cancel' hg
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range]
    have hg0 : 0 < Nat.gcd a d := Nat.gcd_pos_of_pos_right _ hd
    refine ⟨⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a d), hd.ne'⟩, ?_, ?_⟩
    · exact Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_right a d) ha
    · exact Nat.coprime_div_gcd_div_gcd hg0
  · intro x hx
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hx
    obtain ⟨⟨hg, -⟩, ha, hco⟩ := hx
    obtain ⟨q, hq⟩ := hg
    have hg0 : 0 < x.1 := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hq; omega)
    have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hq; omega)
    have hdq : d / x.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hg0
    have hgcd : Nat.gcd (x.2 * q) d = q := by
      rw [hq, Nat.gcd_mul_right, Nat.Coprime.gcd_eq_one hco, one_mul]
    rw [hdq, hgcd]
    ext
    · simp only; rw [hq]; exact Nat.mul_div_cancel _ hq0
    · simp only; exact heq_of_eq (Nat.mul_div_cancel _ hq0)
  · intro a ha
    simp only
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left a d)
    rw [Nat.div_div_self (Nat.gcd_dvd_right a d) hd.ne', this]
  · intro x hx
    simp only [mem_sigma, Nat.mem_divisors, mem_filter, mem_range] at hx
    obtain ⟨⟨hg, -⟩, -, -⟩ := hx
    obtain ⟨q, hq⟩ := hg
    have hg0 : 0 < x.1 := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hq; omega)
    have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hq; omega)
    have hdq : d / x.1 = q := by rw [hq]; exact Nat.mul_div_cancel_left q hg0
    rw [hdq]
    congr 1
    rw [hq]; push_cast
    field_simp

/-- The Ramanujan sum by Möbius inversion. -/
theorem ram_moebius (m d : ℕ) (hd : 0 < d) :
    ram m d = ∑ x ∈ d.divisorsAntidiagonal,
      ((ArithmeticFunction.moebius x.1 : ℤ) : ℂ) * (if x.2 ∣ m then (x.2 : ℂ) else 0) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun g => ram m g) (g := fun n => if n ∣ m then (n : ℂ) else 0)).mp
    (fun n hn => by rw [← sum_range_eq_sum_ram m n hn, sum_e_range m n hn]) d hd
  rw [← h]

theorem moebius_tail (L : ℕ) (hL : 1 ≤ L) :
    1 / 4 ≤ ∑ l ∈ Icc 1 L, ((ArithmeticFunction.moebius l : ℤ) : ℝ) / (l : ℝ) ^ 2 := by
  have hb : ∀ l : ℕ, |((ArithmeticFunction.moebius l : ℤ) : ℝ)| ≤ 1 := fun l => by
    have := ArithmeticFunction.abs_moebius_le_one (n := l)
    exact_mod_cast this
  rcases Nat.lt_or_ge L 2 with h | h
  · have : L = 1 := by omega
    subst this
    norm_num [ArithmeticFunction.moebius_apply_one]
  have hsplit : Icc 1 L = insert 1 (insert 2 (Ioc 2 L)) := by
    ext d; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  have m1 : ArithmeticFunction.moebius 1 = 1 := ArithmeticFunction.moebius_apply_one
  have m2 : ArithmeticFunction.moebius 2 = -1 :=
    ArithmeticFunction.moebius_apply_prime Nat.prime_two
  rw [m1, m2]
  have tail : ∑ l ∈ Ioc 2 L, (l : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
    have := sum_rpow_tail (T₀ := 2) (Q₀ := L) (p := 2) (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have hneg : -(1 / 2 : ℝ) ≤ ∑ l ∈ Ioc 2 L, ((ArithmeticFunction.moebius l : ℤ) : ℝ) / (l : ℝ) ^ 2 := by
    rw [← neg_le_neg_iff, neg_neg, ← sum_neg_distrib]
    refine le_trans (sum_le_sum fun l hl => ?_) tail
    have hl0 : (0 : ℝ) < l := by
      have := (mem_Ioc.mp hl).1; exact_mod_cast (by omega : 0 < l)
    rw [rpow_neg hl0.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, neg_le]
    have hx : (0 : ℝ) < ((l : ℝ) ^ 2)⁻¹ := by positivity
    have hm := (abs_le.mp (hb l)).1
    rw [div_eq_mul_inv]
    nlinarith
  push_cast
  linarith

/-- two.tex Section 3: the singular series for two products is at least `1/4`. -/
theorem sing_series2 (m T : ℕ) (hT : 1 ≤ T) :
    1 / 4 ≤ ∑ d ∈ Icc 1 T, (ram m d).re / (d : ℝ) ^ 2 := by
  classical
  set F : ℕ × ℕ → ℝ := fun x =>
    ((ArithmeticFunction.moebius x.1 : ℤ) : ℝ) * (if x.2 ∣ m then (x.2 : ℝ) else 0) /
      ((x.1 * x.2 : ℕ) : ℝ) ^ 2
  have hre : ∀ d ∈ Icc 1 T, (ram m d).re / (d : ℝ) ^ 2 =
      ∑ x ∈ d.divisorsAntidiagonal, F x := by
    intro d hd
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    rw [ram_moebius m d hd0, Complex.re_sum, sum_div]
    refine sum_congr rfl fun x hx => ?_
    have hx' := Nat.mem_divisorsAntidiagonal.mp hx
    simp only [F, hx'.1]
    split_ifs <;> simp [Complex.mul_re]
  rw [sum_congr rfl hre]
  -- reindex by `(l, g)` with `l g ≤ T`
  have hU : ∑ d ∈ Icc 1 T, ∑ x ∈ d.divisorsAntidiagonal, F x =
      ∑ g ∈ Icc 1 T, ∑ l ∈ Icc 1 (T / g), F (l, g) := by
    rw [← sum_biUnion (fun d _ d' _ hdd' => by
      rw [Function.onFun, disjoint_left]
      intro x h1 h2
      exact hdd' ((Nat.mem_divisorsAntidiagonal.mp h1).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp h2).1))]
    rw [sum_sigma']
    refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1⟩) (fun y _ => (y.2, y.1)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨d, ⟨hd1, hdT⟩, hxd, -⟩ := hx
      simp only [mem_sigma, mem_Icc]
      have h1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hxd; omega)
      have h2 : 1 ≤ x.2 := Nat.pos_of_ne_zero (by rintro h; rw [h, mul_zero] at hxd; omega)
      refine ⟨⟨h2, ?_⟩, h1, ?_⟩
      · calc x.2 ≤ x.1 * x.2 := Nat.le_mul_of_pos_left _ h1
          _ ≤ T := by omega
      · rw [Nat.le_div_iff_mul_le h2]; omega
    · intro y hy
      simp only [mem_sigma, mem_Icc] at hy
      obtain ⟨⟨hg1, hgT⟩, hl1, hlT⟩ := hy
      rw [Nat.le_div_iff_mul_le hg1] at hlT
      simp only [mem_biUnion, mem_Icc, Nat.mem_divisorsAntidiagonal]
      exact ⟨y.2 * y.1, ⟨Nat.mul_pos hl1 hg1, hlT⟩, rfl, by positivity⟩
    · intro x _; rfl
    · intro y _; rfl
    · intro x _; rfl
  rw [hU]
  have hinner : ∀ g ∈ Icc 1 T, ∑ l ∈ Icc 1 (T / g), F (l, g) =
      (if g ∣ m then 1 / (g : ℝ) else 0) *
        ∑ l ∈ Icc 1 (T / g), ((ArithmeticFunction.moebius l : ℤ) : ℝ) / (l : ℝ) ^ 2 := by
    intro g hg
    have hg0 : (0 : ℝ) < g := by exact_mod_cast (mem_Icc.mp hg).1
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    have hl0 : (0 : ℝ) < l := by exact_mod_cast (mem_Icc.mp hl).1
    simp only [F]
    split_ifs
    · push_cast; field_simp
    · simp
  rw [sum_congr rfl hinner]
  have hnn : ∀ g ∈ Icc 1 T, 0 ≤ (if g ∣ m then 1 / (g : ℝ) else 0) *
      ∑ l ∈ Icc 1 (T / g), ((ArithmeticFunction.moebius l : ℤ) : ℝ) / (l : ℝ) ^ 2 := by
    intro g hg
    have h1 : 1 ≤ T / g := by
      rw [Nat.le_div_iff_mul_le (mem_Icc.mp hg).1, one_mul]; exact (mem_Icc.mp hg).2
    have := moebius_tail (T / g) h1
    refine mul_nonneg ?_ (by linarith)
    split_ifs <;> positivity
  have h1 : (1 : ℕ) ∈ Icc 1 T := mem_Icc.mpr ⟨le_rfl, hT⟩
  refine le_trans ?_ (single_le_sum hnn h1)
  simp only [Nat.cast_one, one_dvd, if_true, div_one, one_mul, Nat.div_one]
  exact moebius_tail T hT

end Young.Filler
