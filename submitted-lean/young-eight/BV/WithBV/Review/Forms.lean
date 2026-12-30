/- Source: claude-young-review, Review/Forms.lean. -/
import Mathlib

/-!
# Fixed forms and parameter arithmetic

* The two 18-form systems in seven variables (almost.tex Section 3 and
  four-density.tex Section 3) have pairwise nonproportional nonzero
  linear parts, checked by `decide`.
* The congruence and size bookkeeping of almost.tex Sections 1 and 5 and
  four-density.tex Sections 1 and 5.
* The local witnesses at small primes used in the model lower bounds.

Variables are ordered `(L, L', h, v1, v2, v3, v4)`.
-/

namespace Review.Forms

/-- Two integer vectors are proportional over `Q` iff all 2 by 2 minors
vanish. -/
def minorsVanish (a b : List ℤ) : Bool :=
  (List.range a.length).all fun i => (List.range a.length).all fun j =>
    a.getD i 0 * b.getD j 0 == a.getD j 0 * b.getD i 0

def nonzero (a : List ℤ) : Bool := a.any (· != 0)

def pairwiseNonprop (fs : List (List ℤ)) : Bool :=
  fs.all nonzero &&
  (List.range fs.length).all fun i => (List.range fs.length).all fun j =>
    i == j || !minorsVanish (fs.getD i []) (fs.getD j [])

/-- Unit vector `c * e_k` in seven variables. -/
def e (k : ℕ) (c : ℤ) : List ℤ := (List.range 7).map fun i => if i = k then c else 0

def add (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b

/-- almost.tex Section 3: linear parts of
`2L-1, 2L'-1` and for each `i`:
`2v_i-1, 2L-4v_i-1, 2(v_i+h)-1, 2L'-4(v_i+h)-1`. -/
def almostForms : List (List ℤ) :=
  [e 0 2, e 1 2] ++ (List.range 4).flatMap fun i =>
    [e (3+i) 2, add (e 0 2) (e (3+i) (-4)), add (e 2 2) (e (3+i) 2),
     add (add (e 1 2) (e 2 (-4))) (e (3+i) (-4))]

/-- four-density.tex Section 3: linear parts of
`L-1, L'-1` and for each `i`:
`2v_i-1, 2L-2v_i-1, 2(v_i+h)-1, 2L'-2(v_i+h)-1`. -/
def fourForms : List (List ℤ) :=
  [e 0 1, e 1 1] ++ (List.range 4).flatMap fun i =>
    [e (3+i) 2, add (e 0 2) (e (3+i) (-2)), add (e 2 2) (e (3+i) 2),
     add (add (e 1 2) (e 2 (-2))) (e (3+i) (-2))]

theorem almostForms_length : almostForms.length = 18 := by decide
theorem fourForms_length : fourForms.length = 18 := by decide

theorem almostForms_nonprop : pairwiseNonprop almostForms = true := by decide
theorem fourForms_nonprop : pairwiseNonprop fourForms = true := by decide

/-- `n` is `0` or `2^k` up to sign. -/
def zeroOrPow2 (n : ℤ) : Bool :=
  n == 0 || (List.range 12).any fun k => n.natAbs == 2 ^ k

/-- Every entry and every 2 by 2 minor of every pair of the almost.tex forms
is zero or a signed power of two, so the forms stay nonzero and pairwise
independent modulo every odd prime. -/
def minorsPow2 (fs : List (List ℤ)) : Bool :=
  fs.all (fun a => a.all zeroOrPow2) &&
  fs.all fun a => fs.all fun b =>
    (List.range 7).all fun i => (List.range 7).all fun j =>
      zeroOrPow2 (a.getD i 0 * b.getD j 0 - a.getD j 0 * b.getD i 0)

theorem almostForms_pow2 : minorsPow2 almostForms = true := by decide

/-! ## almost.tex Section 1: congruences -/

/-- With `L` odd, `v = L + Delta s`, `q = -3 + 2 Delta t` and `Delta` even:
`u, v` are odd, `n = -L mod 2 Delta`, `a = n - u` and `2 Delta | a`
-/
theorem almost_congruences (L s t Δ : ℤ) (hL : Odd L) (hΔ : Even Δ) :
    let v := L + Δ * s
    let q := -3 + 2 * Δ * t
    let n := q * L + 2 * v
    let u := L - 2 * v
    let a := (q + 1) * L - 2 * u
    Odd v ∧ Odd u ∧ a = n - u ∧ 2 * Δ ∣ a ∧ 2 * Δ ∣ n + L := by
  intro v q n u a
  obtain ⟨k, hk⟩ := hΔ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hL.add_even ⟨k * s, by rw [hk]; ring⟩
  · have hv : Odd v := hL.add_even ⟨k * s, by rw [hk]; ring⟩
    have : Even (2 * v) := even_two_mul v
    exact hL.sub_even this
  · simp only [a, n, u]; ring
  · exact ⟨t * L + 2 * s, by simp only [a, q, u, v]; ring⟩
  · exact ⟨t * L + s, by simp only [n, q, v]; ring⟩

/-- almost.tex Section 1: sizes.  With `7Y <= L <= 7.1Y` and
`2.5Y <= v <= 2.6Y`: `0 < u <= v` and `8 u v <= 200 Y^2`, so
`b = 8 lcm(u, v) <= 200 Y^2`. -/
theorem almost_sizes (Y L v : ℝ) (hY : 0 < Y) (h1 : 7 * Y ≤ L) (h2 : L ≤ 7.1 * Y)
    (h3 : 2.5 * Y ≤ v) (h4 : v ≤ 2.6 * Y) :
    0 < L - 2 * v ∧ L - 2 * v ≤ v ∧ 8 * ((L - 2 * v) * v) ≤ 200 * Y ^ 2 := by
  refine ⟨by linarith, by linarith, ?_⟩
  have hu : L - 2 * v ≤ 2.1 * Y := by linarith
  have hu0 : 0 ≤ L - 2 * v := by linarith
  nlinarith

/-- almost.tex Section 1: for `n` in `[X, 2X]` the forced `q = (n - 2v)/L`
lies in `[Q/10, Q/3]`, `Q = X/Y`, once `X >= 18 Y`. -/
theorem almost_q_range (X Y L v n : ℝ) (hY : 0 < Y) (hXY : 18 * Y ≤ X)
    (h1 : 7 * Y ≤ L) (h2 : L ≤ 7.1 * Y) (h3 : 2.5 * Y ≤ v) (h4 : v ≤ 2.6 * Y)
    (hn1 : X ≤ n) (hn2 : n ≤ 2 * X) :
    X / Y / 10 ≤ (n - 2 * v) / L ∧ (n - 2 * v) / L ≤ X / Y / 3 := by
  have hL : 0 < L := by linarith
  constructor
  · rw [div_div, le_div_iff₀ hL, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_le_iff₀ hL, div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith

/-- almost.tex Section 5: if `(n - Lq)/Y = -j s + e` with
`5.02 < -j s < 5.18` and `|e| <= 0.01` then `v = (n - Lq)/2` has
`2.5 Y <= v <= 2.6 Y`. -/
theorem almost_v_window (Y w js err : ℝ) (hY : 0 < Y) (h : w / Y = js + err)
    (h1 : 5.02 < js) (h2 : js < 5.18) (he : |err| ≤ 0.01) :
    2.5 * Y ≤ w / 2 ∧ w / 2 ≤ 2.6 * Y := by
  have hw : w = (js + err) * Y := by field_simp at h; linarith
  obtain ⟨he1, he2⟩ := abs_le.mp he
  constructor <;> nlinarith

/-- almost.tex Section 5, at `p = 3`: for every `n` some pair `(L, q)` mod 3
has `q, 2L-1, n-qL-1, 2L-2n+2qL-1` all nonzero. -/
theorem almost_K3 : ∀ n : ZMod 3, ∃ L q : ZMod 3,
    q ≠ 0 ∧ 2*L-1 ≠ 0 ∧ n-q*L-1 ≠ 0 ∧ 2*L-2*n+2*q*L-1 ≠ 0 := by decide

/-- almost.tex Section 5: the generic local factor
`((p-2)(p-3)+(p-1)) p^2 / (p-1)^4 = 1 - (p^2-4p+1)/(p-1)^4`. -/
theorem almost_generic_factor (p : ℝ) (hp : p ≠ 1) :
    ((p-2)*(p-3) + (p-1)) * p^2 / (p-1)^4 = 1 - (p^2-4*p+1)/(p-1)^4 := by
  have : (p-1)^4 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hp)
  field_simp; ring

/-- almost.tex Section 5: the worst local factor is at least `1 - 3/p`
for `p >= 5`. -/
theorem almost_bad_factor (p : ℝ) (hp : 5 ≤ p) :
    1 - 3 / p ≤ (p-2)*(p-3) * p^2 / (p-1)^4 := by
  have h1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have eq : 1 - 3 / p = (p - 3) / p := by field_simp
  rw [eq, div_le_div_iff₀ hp0 (by positivity)]
  have key : (p - 1) ^ 4 ≤ (p - 2) * p ^ 3 := by
    nlinarith [mul_pos hp0 hp0, mul_pos (mul_pos hp0 hp0) hp0, sq_nonneg (p - 5)]
  have h3 : 0 ≤ p - 3 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left key h3]

/-! ## four-density.tex Sections 1 and 5 -/

/-- four-density.tex Section 1: with `L = 2 mod 4`, `v` odd:
`u = L - v` is odd with `u = v mod 4`, and `a - 1 = p` where
`a = (q+1)L - 2u` and `p = n - u - 1`, `n = qL + v`. -/
theorem four_congruences (L v q : ℤ) (hL : L % 4 = 2) (hv : v % 2 = 1) :
    let u := L - v
    let n := q * L + v
    u % 2 = 1 ∧ u % 4 = v % 4 ∧ ((q + 1) * L - 2 * u) - 1 = n - u - 1 ∧
      n - u - 1 = (q - 1) * L + 2 * v - 1 := by
  intro u n
  refine ⟨by omega, by omega, by simp only [u, n]; ring, by simp only [u, n]; ring⟩

/-- four-density.tex Section 1: sizes.  `7Y <= L <= 7.01Y`,
`5Y <= v <= 5.2Y` give `0 < 2u <= v` and `4 u v <= 44 Y^2`. -/
theorem four_sizes (Y L v : ℝ) (hY : 0 < Y) (h1 : 7 * Y ≤ L) (h2 : L ≤ 7.01 * Y)
    (h3 : 5 * Y ≤ v) (h4 : v ≤ 5.2 * Y) :
    0 < 2 * (L - v) ∧ 2 * (L - v) ≤ v ∧ 4 * ((L - v) * v) ≤ 44 * Y ^ 2 ∧
      (L - v) * v ≤ 11 * Y ^ 2 := by
  have hu : L - v ≤ 2.01 * Y := by linarith
  have hu0 : 0 ≤ L - v := by linarith
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- four-density.tex Section 5: `p = 5`, `q = 3`, `L = 2 mod 8` make
`v = (p + 1 - (q-1)L)/2` an integer congruent to one modulo four. -/
theorem four_v_class (a b c : ℤ) :
    let p := 5 + 8 * a
    let q := 3 + 8 * b
    let L := 2 + 8 * c
    p + 1 - (q - 1) * L = 2 * (1 + 4 * (a - 2 * b - 2 * c - 8 * b * c)) := by
  intro p q L; simp only [p, q, L]; ring

/-- four-density.tex Section 5: the window for `2v/Y`. -/
theorem four_v_window (ly pj s err : ℝ) (h1 : 7 ≤ ly) (h2 : ly ≤ 7.01)
    (h3 : 1 ≤ pj) (h4 : pj ≤ 1.01) (h5 : -3.24 < s) (h6 : s < -3.12)
    (he : |err| ≤ 0.001) :
    10 < ly - pj * s + err ∧ ly - pj * s + err < 10.4 := by
  obtain ⟨he1, he2⟩ := abs_le.mp he
  constructor <;> nlinarith

/-- four-density.tex Section 5: the triple `(L, q, p) = (0, 1, -1)` is
allowed and survives at every odd prime: `pq(L-1)`, `2v-1 = p-(q-1)L` and
`2u-1 = (q+1)L-p-2` are all `-1` or `1`. -/
theorem four_witness (R : Type*) [CommRing R] :
    let L : R := 0
    let q : R := 1
    let p : R := -1
    p * q * (L - 1) = 1 ∧ p - (q - 1) * L = -1 ∧ (q + 1) * L - p - 2 = -1 := by
  intro L q p; simp only [L, q, p]; refine ⟨by ring, by ring, by ring⟩

/-- four-density.tex Section 5: for allowed `(L, q)` the two forbidden
values of `p` coincide only if `2L = 2`. -/
theorem four_forbidden_distinct (R : Type*) [CommRing R] (L q : R) :
    (q - 1) * L = (q + 1) * L - 2 ↔ 2 * L = 2 := by
  constructor <;> intro h <;> linear_combination -h

end Review.Forms
