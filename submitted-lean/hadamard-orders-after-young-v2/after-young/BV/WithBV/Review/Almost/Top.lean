/- Source: claude-young-review, Review/Almost/Top.lean. -/
import WithBV.Review.Almost.Width
import ButsonTowers.ShortIntervalLogGrowth

/-!
# almost.tex Section 6: from the intermediate width to `AlmostTuples`

`AlmostTuples` (Young/TupleCounts.lean) asks, for each auxiliary prime `p`,
a bound on odd `n` with `x <= pn <= 2x` lacking a valid triple of width
`<= 8p / 2^k`. It follows from `IntermediateWidth` at the scale
`X = ceil(x/p) >= x^(9/10)` and from a large reciprocal sum of primes
`p = 1 mod 2^(k+1)` in `[exp(4 (log x)^(9/10)), x^(1/10)]`
(`AuxReciprocal`, a Siegel-Walfisz consequence).
-/

open Finset Filter Real
open ButsonTowers.ShortIntervalBound

namespace Review.Almost

open Classical in
/-- The auxiliary primes of almost.tex Section 6 for modulus `D`. -/
noncomputable def auxSet (x D : ℕ) : Finset ℕ :=
  (range (x + 1)).filter fun p =>
    p.Prime ∧ p % D = 1 ∧ exp (4 * log x ^ (9 / 10 : ℝ)) ≤ p ∧ p ^ 10 ≤ x

/-- The reciprocal sum over `auxSet` tends to infinity, uniformly for
moduli `D <= (log log x)^(1/2)` (almost.tex Section 6, by Siegel-Walfisz and
partial summation). -/
def AuxReciprocal : Prop :=
  ∀ A : ℝ, ∀ᶠ x : ℕ in atTop, ∀ D : ℕ, 2 ≤ D → (D : ℝ) ^ 2 ≤ log (log (x : ℝ)) →
    A ≤ Young.recip (auxSet x D)

/-- `log_2 log_2 (8x) <= 2 log log x` for large `x`. -/
theorem ev_logb_logb : ∀ᶠ x : ℕ in atTop,
    logb 2 (logb 2 ((8 * x : ℕ) : ℝ)) ≤ 2 * log (log (x : ℝ)) := by
  filter_upwards [tendsto_logX.eventually_ge_atTop (log 8), ev_loglog_ge 7,
    eventually_gt_atTop 0] with x h1 h2 hx
  have l2 := log_two_gt_d9
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have lx : 0 < log (x : ℝ) := lt_of_lt_of_le (log_pos (by norm_num)) h1
  have a : logb 2 ((8 * x : ℕ) : ℝ) ≤ 3 * log x := by
    rw [logb, div_le_iff₀ (by linarith)]
    push_cast
    rw [log_mul (by norm_num) hx'.ne']
    nlinarith
  have b : 0 < logb 2 ((8 * x : ℕ) : ℝ) := by
    apply logb_pos (by norm_num); push_cast
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    linarith
  calc logb 2 (logb 2 ((8 * x : ℕ) : ℝ)) ≤ logb 2 (3 * log x) :=
        logb_le_logb_of_le (by norm_num) b a
    _ = (log 3 + log (log x)) / log 2 := by
        rw [logb, log_mul (by norm_num) lx.ne']
    _ ≤ 2 * log (log (x : ℝ)) := by
        rw [div_le_iff₀ (by linarith)]
        have : log 3 < 1.2 := by
          rw [log_lt_iff_lt_exp (by norm_num)]
          have h1 := add_one_le_exp (0.2 : ℝ)
          have h := exp_one_gt_d9
          have e : exp 1.2 = exp 1 * exp 0.2 := by rw [← exp_add]; norm_num
          rw [e]; nlinarith
        nlinarith

/-- `2^(8k) <= 2 log log x` for `k = scale C x`. -/
theorem ev_scale (C : ℕ) : ∀ᶠ x : ℕ in atTop,
    (2 : ℝ) ^ (8 * Young.Tuples.scale C x) ≤ 2 * log (log (x : ℝ)) := by
  have t8 : Tendsto (fun x : ℕ => (((8 * x : ℕ) : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_id.const_mul_atTop' (by norm_num)
  have g := t8.eventually (eventually_gap_pow_le_iterated_log C 8 2)
  filter_upwards [g, ev_logb_logb] with x h1 h2
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at h1
  unfold Young.Tuples.scale
  calc (2 : ℝ) ^ (8 * (C * 3 ^ logStar (((8 * x : ℕ) : ℝ))))
      = ((2 : ℝ) ^ (C * 3 ^ logStar (((8 * x : ℕ) : ℝ)))) ^ 8 := by rw [← pow_mul]; ring_nf
    _ ≤ _ := h1
    _ ≤ _ := h2

/-- `25 (log log x) Y(x)^2 <= exp(4 (log x)^(9/10))` for large `x`. -/
theorem ev_width : ∀ᶠ x : ℕ in atTop,
    25 * Y x ^ 2 * log (log (x : ℝ)) ≤ exp (4 * log x ^ (9 / 10 : ℝ)) := by
  filter_upwards [tendsto_logX.eventually_ge_atTop 19] with x hl
  set l := log (x : ℝ)
  set L := l ^ (9 / 10 : ℝ)
  have l0 : 0 < l := by linarith
  have L0 : 0 ≤ L := rpow_nonneg l0.le _
  have ll : log l ≤ l := (log_le_sub_one_of_pos l0).trans (by linarith)
  have cube : l ^ 2 ≤ L ^ 3 := by
    have : L ^ 3 = l ^ ((9 / 10 : ℝ) * 3) := by
      rw [← rpow_natCast, ← rpow_mul l0.le]; norm_num
    rw [this, show (9 / 10 : ℝ) * 3 = 2.7 by norm_num]
    have := rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ l) (by norm_num : (2 : ℝ) ≤ 2.7)
    simpa using this
  have e3 : (2 * L) ^ 3 / 6 ≤ exp (2 * L) := by
    have := pow_div_factorial_le_exp (2 * L) (by positivity) 3
    simpa [Nat.factorial] using this
  have big : 25 * log l ≤ exp (2 * L) := by nlinarith
  have hY : Y x ^ 2 = exp (2 * L) := by
    rw [show Y x = exp L from rfl, ← exp_nat_mul]; norm_num
  have h4 : exp (4 * L) = exp (2 * L) * exp (2 * L) := by rw [← exp_add]; ring_nf
  rw [hY, h4]
  have := exp_pos (2 * L)
  nlinarith

theorem two_pow_aux (k : ℕ) : 2 ^ k * 128 ≤ 2 ^ (8 * k) + 128 ∧ 4 * 4 ^ k * 16 ≤ 2 ^ (8 * k) + 64 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have h7 : 128 ≤ 2 ^ (7 * k) := by
      calc 128 = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (7 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h6 : 64 ≤ 2 ^ (6 * k) := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ (6 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e1 : 2 ^ (8 * k) = 2 ^ k * 2 ^ (7 * k) := by rw [← pow_add]; ring_nf
    have e2 : 2 ^ (8 * k) = 4 ^ k * 2 ^ (6 * k) := by
      rw [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num, ← pow_add]; ring_nf
    constructor
    · rw [e1]; have := Nat.mul_le_mul_left (2 ^ k) h7; omega
    · rw [e2]; have := Nat.mul_le_mul_left (4 ^ k) h6; omega

theorem Y_mono {X x : ℕ} (h1 : 1 ≤ X) (h : X ≤ x) : Y X ≤ Y x := by
  unfold Y
  apply exp_le_exp.mpr
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have hx : (X : ℝ) ≤ x := by exact_mod_cast h
  exact rpow_le_rpow (log_nonneg hX) (log_le_log (by linarith) hx) (by norm_num)

theorem ceil_div_le {x p : ℕ} (px : p ≤ x) (p1 : 1 ≤ p) : ⌈(x : ℝ) / p⌉₊ ≤ x := by
  apply Nat.ceil_le.mpr
  exact div_le_self (by positivity) (by exact_mod_cast p1)

open scoped Classical

noncomputable def failures (usable : ℕ → ℕ → ℕ → Prop) (x k p : ℕ) :=
  (Icc 1 (2*x)).filter fun n => Odd n ∧ x ≤ p*n ∧ p*n ≤ 2*x ∧ ¬usable n p k

/-- Transfer a dyadic exception estimate to the cofactors of the auxiliary
primes. A witness for n at scale X must fit the budget 8p at exponent k. -/
theorem auxiliary_count (narrow usable : ℕ → ℕ → ℕ → Prop)
    (iw : ∀ η > (0 : ℝ), ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, (2 : ℝ)^k ≤ log (log (X : ℝ)) →
      (((Icc X (2*X)).filter fun n => Odd n ∧ ¬narrow n k X).card : ℝ) ≤ η*X)
    (fit : ∀ n k X p : ℕ, narrow n k X →
      200 * Y X ^ 2 * (2 : ℝ)^k ≤ 8*p → usable n p k)
    (aux : AuxReciprocal) :
    ∀ C : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ∃ P : Finset ℕ, 8 ≤ ε*Young.recip P ∧ ∀ p ∈ P,
        p.Prime ∧ Odd p ∧ p ≤ x ∧ 2*2^(Young.Tuples.scale C x) ∣ p-1 ∧
          ((failures usable x (Young.Tuples.scale C x) p).card : ℝ) ≤ ε/4*x*(1/(p:ℝ)) := by
  intro C ε hε
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (iw (ε / 16) (by positivity))
  filter_upwards [aux (8 / ε), ev_scale C, ev_loglog_ge 64, eventually_ge_atTop (X0 ^ 10 + 1),
    ev_width, eventually_ge_atTop 2] with x ha hs hll hx hw hx2
  set k := Young.Tuples.scale C x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have aux2 := two_pow_aux k
  have hk2 : (2 : ℝ) ^ k * 128 ≤ 2 ^ (8 * k) + 128 := by exact_mod_cast aux2.1
  have hD2 : (4 : ℝ) * 4 ^ k * 16 ≤ 2 ^ (8 * k) + 64 := by exact_mod_cast aux2.2
  have Dge : 2 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
  have Dsq : ((2 * 2 ^ k : ℕ) : ℝ) ^ 2 ≤ log (log (x : ℝ)) := by
    have : ((2 * 2 ^ k : ℕ) : ℝ) ^ 2 = (4 : ℝ) * 4 ^ k := by
      push_cast; rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [this]; nlinarith
  refine ⟨auxSet x (2 * 2 ^ k), ?_, ?_⟩
  · have := ha (2 * 2 ^ k) Dge Dsq
    rw [div_le_iff₀ hε] at this; linarith
  intro p hp
  classical
  obtain ⟨hpr, ⟨pprime, pmod, plow, p10⟩⟩ := mem_filter.mp hp
  have px : p ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hpr)
  have p1 : 1 ≤ p := pprime.one_lt.le
  have hp0 : (0 : ℝ) < p := by exact_mod_cast pprime.pos
  have D2 : 2 ∣ 2 * 2 ^ k := dvd_mul_right 2 _
  refine ⟨pprime, ?_, px, ?_, ?_⟩
  · rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd p D2, pmod]
  · have h1 : 1 % (2 * 2 ^ k) = 1 := Nat.mod_eq_of_lt (by omega)
    exact (Nat.modEq_iff_dvd' p1).mp (h1.trans pmod.symm)
  -- the scale X = ceil(x/p)
  set X := ⌈(x : ℝ) / p⌉₊ with hXdef
  have xp1 : (1 : ℝ) ≤ x / p := by
    rw [le_div_iff₀ hp0]; have : (p : ℝ) ≤ x := by exact_mod_cast px
    linarith
  have Xge : (x : ℝ) / p ≤ X := Nat.le_ceil _
  have Xlt : (X : ℝ) < x / p + 1 := Nat.ceil_lt_add_one (by positivity)
  have pow10 : (x : ℝ) ^ 9 ≤ ((x : ℝ) / p) ^ 10 := by
    have hp10 : (p : ℝ) ^ 10 ≤ x := by exact_mod_cast p10
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc (x : ℝ) ^ 9 * (p : ℝ) ^ 10 ≤ (x : ℝ) ^ 9 * (x : ℝ) := by gcongr
      _ = (x : ℝ) ^ 10 := by ring
  have XX0 : X0 ≤ X := by
    have h1 : ((X0 : ℝ)) ^ 10 ≤ ((x : ℝ) / p) ^ 10 := by
      have : (X0 : ℝ) ^ 10 ≤ x := by exact_mod_cast (show X0 ^ 10 ≤ x by omega)
      calc (X0 : ℝ) ^ 10 ≤ x := this
        _ ≤ (x : ℝ) ^ 9 := by
            calc (x : ℝ) = x ^ 1 := (pow_one _).symm
              _ ≤ x ^ 9 := pow_le_pow_right₀ hx1 (by norm_num)
        _ ≤ _ := pow10
    have h2 : (X0 : ℝ) ≤ x / p :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
    exact_mod_cast h2.trans Xge
  have logX : 0.9 * log (x : ℝ) ≤ log (X : ℝ) := by
    have h := log_le_log (by positivity) pow10
    rw [log_pow, log_pow] at h
    have : log ((x : ℝ) / p) ≤ log (X : ℝ) := log_le_log (by positivity) Xge
    push_cast at h; linarith
  have lx : 0 < log (x : ℝ) := log_pos (by exact_mod_cast (show 1 < x by omega))
  have llX : log (log (x : ℝ)) - 0.2 ≤ log (log (X : ℝ)) := by
    have h1 : log (0.9 * log (x : ℝ)) ≤ log (log (X : ℝ)) := log_le_log (by positivity) logX
    rw [log_mul (by norm_num) lx.ne'] at h1
    have : -0.2 ≤ log (0.9 : ℝ) := by
      rw [le_log_iff_exp_le (by norm_num)]
      have h1 := add_one_le_exp (0.2 : ℝ)
      have e : exp (-0.2) * exp 0.2 = 1 := by rw [← exp_add]; norm_num
      nlinarith [exp_pos (-0.2 : ℝ)]
    linarith
  have kX : (2 : ℝ) ^ k ≤ log (log (X : ℝ)) := by linarith
  have bound := hX0 X XX0 k kX
  have sub : failures usable x k p ⊆ (Icc X (2 * X)).filter fun n =>
      Odd n ∧ ¬narrow n k X := by
    intro n hn
    obtain ⟨-, on, lo, hi, no⟩ := mem_filter.mp hn
    have lo' : (x : ℝ) ≤ p * n := by exact_mod_cast lo
    have hi' : (p : ℝ) * n ≤ 2 * x := by exact_mod_cast hi
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, on, ?_⟩
    · apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hp0]; linarith
    · have : (n : ℝ) ≤ 2 * X := by
        have : (n : ℝ) ≤ 2 * ((x : ℝ) / p) := by
          rw [mul_div_assoc', le_div_iff₀ hp0]; linarith
        linarith
      exact_mod_cast this
    · intro witness
      apply no
      refine fit n k X p witness ?_
      have X1 : 1 ≤ X := by exact_mod_cast (show (1 : ℝ) ≤ X from xp1.trans Xge)
      have YX : Y X ≤ Y x := Y_mono X1 (ceil_div_le px p1)
      have k2 : (2 : ℝ) ^ k ≤ log (log (x : ℝ)) := by nlinarith
      calc 200 * Y X ^ 2 * (2 : ℝ)^k ≤ 200 * Y x ^ 2 * log (log (x : ℝ)) := by
            have := Y_pos X
            gcongr
        _ = 8 * (25 * Y x ^ 2 * log (log (x : ℝ))) := by ring
        _ ≤ 8 * exp (4 * log x ^ (9 / 10 : ℝ)) := by linarith
        _ ≤ 8 * p := by linarith
  have card := card_le_card sub
  have : ((failures usable x k p).card : ℝ) ≤ ε / 16 * X := by
    exact le_trans (by exact_mod_cast card) bound
  calc ((failures usable x k p).card : ℝ) ≤ ε / 16 * X := this
    _ ≤ ε / 16 * (2 * (x / p)) := by gcongr; linarith
    _ ≤ ε / 4 * x * (1 / (p : ℝ)) := by
        rw [div_eq_mul_one_div (x : ℝ)]
        have : 0 ≤ (x : ℝ) * (1 / p) := by positivity
        nlinarith

/-- almost.tex Section 6 with prime triples as the witnesses. -/
theorem almostTuples (iw : IntermediateWidth) (aux : AuxReciprocal) :
    Young.Tuples.AlmostTuples := by
  refine auxiliary_count (fun n k X => ∃ t : Young.Triple, t.value = n ∧
    t.Valid (2 ^ k) ∧ (t.width : ℝ) ≤ 200 * Y X ^ 2) Young.Tuples.TupleAt iw ?_ aux
  rintro n k X p ⟨t, ht, valid, wt⟩ fit
  refine ⟨t, ht, valid, ?_⟩
  exact_mod_cast (mul_le_mul_of_nonneg_right wt (by positivity : (0 : ℝ) ≤ 2^k)).trans fit

end Review.Almost
