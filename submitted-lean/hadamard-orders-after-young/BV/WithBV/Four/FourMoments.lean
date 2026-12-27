/- Source: claude-review-four, Young/Review/FourMoments.lean. -/
import Young.Headlines

/-!
# The two moments of four-density.tex and the distinct values they give

`T Y Q n` is the five-prime weight of four-density.tex Section 1, with
the parameter box written out. `FirstMoment` and `SecondMoment` state
the two estimates of (eq:moments) exactly. From them, Cauchy-Schwarz
gives at least a fixed multiple of `X` distinct odd `n ≤ 4X`, each with
a `FourTuple n d` and `d ≤ 11 Y^2`.
-/

open Finset Filter
namespace Young.Review
open Young.Results
open scoped Classical

/-- `λ(m) = log m` on primes and zero elsewhere. -/
noncomputable def lam (m : ℕ) : ℝ := if m.Prime then Real.log m else 0

theorem lam_nonneg (m : ℕ) : 0 ≤ lam m := by
  unfold lam
  split
  · exact Real.log_nonneg (by exact_mod_cast (‹m.Prime›).one_lt.le)
  · exact le_rfl

theorem prime_of_lam_ne {m : ℕ} (h : lam m ≠ 0) : m.Prime := by
  by_contra hm
  exact h (by simp [lam, hm])

/-- The parameter conditions of four-density.tex Section 1. -/
def Box (Y Q : ℝ) (t : ℕ × ℕ × ℕ) : Prop :=
  7*Y ≤ t.1 ∧ (t.1:ℝ) ≤ 7.01*Y ∧ 5*Y ≤ t.2.1 ∧ (t.2.1:ℝ) ≤ 5.2*Y ∧
    Q/10 ≤ t.2.2 ∧ (t.2.2:ℝ) ≤ Q/3 ∧ t.1 % 4 = 2 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 4 = 3

/-- Triples `(L,v,q)` in the box. -/
noncomputable def params (Y Q : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  ((range (⌊8*Y⌋₊+1)) ×ˢ (range (⌊6*Y⌋₊+1)) ×ˢ (range (⌊Q⌋₊+1))).filter (Box Y Q)

/-- `n = qL + v`. -/
def key (t : ℕ × ℕ × ℕ) : ℕ := t.2.2*t.1 + t.2.1

/-- `λ(L-1) λ(q) λ(p) λ(2v-1) λ(2L-2v-1)` with `p = n-u-1`, `u = L-v`. -/
noncomputable def weight (t : ℕ × ℕ × ℕ) : ℝ :=
  lam (t.1-1) * lam t.2.2 * lam (key t - (t.1 - t.2.1) - 1) *
    lam (2*t.2.1-1) * lam (2*t.1-2*t.2.1-1)

noncomputable def T (Y Q : ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ (params Y Q).filter (fun t => key t = n), weight t

/-- The values `n` that have at least one representation. -/
noncomputable def values (Y Q : ℝ) : Finset ℕ := (params Y Q).image key

/-- `Y = exp((log X)^(9/10))`. -/
noncomputable def Yof (X : ℝ) : ℝ := Real.exp (Real.log X ^ (9/10:ℝ))

/-- First estimate of (eq:moments): `sum_n T(n) >> XY`. -/
def FirstMoment : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ X : ℝ in atTop,
    a*X*Yof X ≤ ∑ n ∈ values (Yof X) (X/Yof X), T (Yof X) (X/Yof X) n

/-- Second estimate of (eq:moments): `sum_n T(n)^2 << XY^2`. -/
def SecondMoment : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℝ in atTop,
    ∑ n ∈ values (Yof X) (X/Yof X), T (Yof X) (X/Yof X) n ^ 2 ≤ b*X*Yof X^2

theorem weight_nonneg (t : ℕ × ℕ × ℕ) : 0 ≤ weight t := by
  unfold weight
  have := lam_nonneg
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (this _) (this _)) (this _)) (this _)) (this _)

theorem T_nonneg (Y Q : ℝ) (n : ℕ) : 0 ≤ T Y Q n :=
  sum_nonneg fun t _ => weight_nonneg t

theorem sum_T (Y Q : ℝ) : ∑ n ∈ values Y Q, T Y Q n = ∑ t ∈ params Y Q, weight t :=
  sum_fiberwise_of_maps_to (fun _ ht => mem_image_of_mem key ht) _

/-- Values with a representation of positive weight. -/
noncomputable def support (Y Q : ℝ) : Finset ℕ := (values Y Q).filter (fun n => 0 < T Y Q n)

/-- Cauchy-Schwarz on the support. -/
theorem sq_sum_le (Y Q : ℝ) :
    (∑ n ∈ values Y Q, T Y Q n)^2 ≤
      (support Y Q).card * ∑ n ∈ values Y Q, T Y Q n ^ 2 := by
  have e1 : ∑ n ∈ values Y Q, T Y Q n = ∑ n ∈ support Y Q, T Y Q n := by
    unfold support
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split
    · rfl
    · exact le_antisymm (not_lt.mp ‹_›) (T_nonneg Y Q n)
  have e2 : ∑ n ∈ support Y Q, T Y Q n ^ 2 ≤ ∑ n ∈ values Y Q, T Y Q n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have cs := sum_mul_sq_le_sq_mul_sq (support Y Q) (fun _ => (1:ℝ)) (T Y Q)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [e1]
  exact cs.trans (mul_le_mul_of_nonneg_left e2 (by positivity))

theorem exists_weight {Y Q : ℝ} {n : ℕ} (h : n ∈ support Y Q) :
    ∃ t ∈ params Y Q, key t = n ∧ weight t ≠ 0 := by
  have hp := (mem_filter.mp h).2
  by_contra! hc
  have : T Y Q n = 0 := sum_eq_zero fun t ht => hc t (mem_filter.mp ht).1 (mem_filter.mp ht).2
  linarith

/-- A value of positive weight satisfies the hypotheses of the appendix lemma
(`FourTuple`), and the size bounds used in the final count. -/
theorem tuple_of_support {Y Q : ℝ} (hY : 0 < Y) (hQ : 4 ≤ Q) {n : ℕ} (h : n ∈ support Y Q) :
    Odd n ∧ (n:ℝ) ≤ 4*Q*Y ∧ ∃ d, FourTuple n d ∧ (d:ℝ) ≤ 11*Y^2 := by
  obtain ⟨⟨L,v,q⟩,ht,rfl,w⟩ := exists_weight h
  obtain ⟨-,⟨L1,L2,v1,v2,q1,q2,Lm,vm,qm⟩⟩ := mem_filter.mp ht
  simp only at L1 L2 v1 v2 q1 q2 Lm vm qm
  unfold weight key at w
  simp only at w
  have p1 := prime_of_lam_ne (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul w))))
  have p2 := prime_of_lam_ne (right_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul w))))
  have p3 := prime_of_lam_ne (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul w)))
  have p4 := prime_of_lam_ne (right_ne_zero_of_mul (left_ne_zero_of_mul w))
  have p5 := prime_of_lam_ne (right_ne_zero_of_mul w)
  have vL : v < L := by
    have : (v:ℝ) < L := by linarith
    exact_mod_cast this
  have two : 2*(L-v) ≤ v := by
    have : (2*L:ℝ) ≤ 3*v := by linarith
    have : 2*L ≤ 3*v := by exact_mod_cast this
    omega
  have uR : ((L-v:ℕ):ℝ) ≤ 2.01*Y := by
    rw [Nat.cast_sub vL.le]
    linarith
  have qL : L ≤ q*L := Nat.le_mul_of_pos_left L (by omega)
  have Lp : 1 ≤ L := by omega
  show Odd (q*L+v) ∧ ((q*L+v : ℕ):ℝ) ≤ 4*Q*Y ∧ ∃ d, FourTuple (q*L+v) d ∧ (d:ℝ) ≤ 11*Y^2
  refine ⟨?_, ?_, ⟨(L-v).lcm v, ⟨L-v, v, q, ?_, ?_, two, ?_, qm, p2, ?_, p4, ?_, ?_, ?_, rfl⟩, ?_⟩⟩
  · have : Even (q*L) := (Nat.even_iff.mpr (by omega)).mul_left q
    obtain ⟨k,hk⟩ := this
    exact Nat.odd_iff.mpr (by omega)
  · push_cast
    have : (q:ℝ)*L ≤ Q/3*(7.01*Y) :=
      mul_le_mul q2 L2 (by positivity) (by linarith)
    nlinarith
  · exact Nat.odd_iff.mpr (by omega)
  · exact Nat.odd_iff.mpr vm
  · unfold Nat.ModEq; omega
  · rwa [show 2*(L-v)-1 = 2*L-2*v-1 by omega]
  · rwa [show L-v+v-1 = L-1 by omega]
  · rw [show L-v+v = L by omega, add_mul, one_mul]
    rwa [show q*L+L-2*(L-v)-1 = q*L+v-(L-v)-1 by omega]
  · rw [show L-v+v = L by omega]
  · have hl : ((L-v).lcm v : ℝ) ≤ ((L-v)*v : ℕ) := by
      exact_mod_cast (Nat.div_le_self _ _)
    push_cast at hl
    calc ((L-v).lcm v : ℝ) ≤ ((L-v:ℕ):ℝ)*v := by simpa using hl
      _ ≤ (2.01*Y)*(5.2*Y) := mul_le_mul uR v2 (by positivity) (by positivity)
      _ ≤ 11*Y^2 := by nlinarith

/-- Cauchy-Schwarz with the two moments, at one scale. -/
theorem card_support {Y Q X a b : ℝ} (hX : 0 < X) (hY : 0 < Y) (ha : 0 < a) (hb : 0 < b)
    (m1 : a*X*Y ≤ ∑ n ∈ values Y Q, T Y Q n)
    (m2 : ∑ n ∈ values Y Q, T Y Q n ^ 2 ≤ b*X*Y^2) :
    a^2/b*X ≤ (support Y Q).card := by
  have cs := sq_sum_le Y Q
  have s0 : 0 ≤ a*X*Y := by positivity
  have sq : (a*X*Y)^2 ≤ (support Y Q).card * (b*X*Y^2) :=
    (pow_le_pow_left₀ s0 m1 2).trans (cs.trans (mul_le_mul_of_nonneg_left m2 (by positivity)))
  have pos : 0 < b*X*Y^2 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hb]
  have : (a^2*X)*(b*X*Y^2) ≤ ((support Y Q).card*b)*(b*X*Y^2) := by
    nlinarith
  exact le_of_mul_le_mul_right this pos

end Young.Review
