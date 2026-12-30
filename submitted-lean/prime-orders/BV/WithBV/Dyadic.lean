/-
Primes in dyadic intervals and classes modulo `2^m`, relative to all primes
in the interval, from the Bombieri-Vinogradov theorem of
kimihiro64/bombieri-vinogradov (Apache-2.0).
-/
import WithBV.BV
import Mathlib.Analysis.SpecificLimits.Normed

open Filter Finset Real
open scoped Classical

namespace Young.Analytic

/-- Primes `p ≤ n` with `p ≡ a` in `ZMod q`. -/
noncomputable def classCount (q n : ℕ) (a : ZMod q) : ℕ :=
  ((range (n+1)).filter fun p : ℕ => p.Prime ∧ (p : ZMod q) = a).card

theorem classCount_eq (q n : ℕ) (a : ZMod q) :
    {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ n}.ncard = classCount q n a := by
  rw [classCount, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.cast_le]
  tauto

/-- B-V for one modulus `q` with `q^4 ≤ n`. -/
theorem bvSingle (A : ℕ) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n → ∀ q : ℕ, 1 ≤ q → q^4 ≤ n → ∀ a : (ZMod q)ˣ,
      |(classCount q n a : ℝ) - (Nat.primeCounting n : ℝ) / q.totient| ≤
        c * n / Real.log n ^ A := by
  obtain ⟨c, cp, h⟩ := bv ((4 : ℕ) : ℝ)⁻¹ (by norm_num) ((A + 1 : ℕ) : ℝ)
    (by exact_mod_cast Nat.le_add_left 1 A)
  refine ⟨c, cp, fun n hn q hq hqn a => ?_⟩
  have hx : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have sum := h n hx
  have mem : q ∈ Icc (1 : ℕ) ⌊(n : ℝ) ^ ((4 : ℕ) : ℝ)⁻¹⌋₊ := by
    refine mem_Icc.mpr ⟨hq, Nat.le_floor ?_⟩
    have := Real.rpow_le_rpow (by positivity) (show ((q : ℝ) ^ 4) ≤ n by exact_mod_cast hqn)
      (by positivity : (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at this
  have nonneg : ∀ q : ℕ, 0 ≤ ⨆ a : (ZMod q)ˣ,
      |(({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ n}.ncard : ℕ) : ℝ) -
        ((Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℕ) : ℝ) / q.totient| := fun q =>
    le_ciSup_of_le (Set.finite_range _).bddAbove 1 (abs_nonneg _)
  have one := le_ciSup (Set.finite_range (fun a : (ZMod q)ˣ =>
      |(({p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ≤ n}.ncard : ℕ) : ℝ) -
        ((Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℕ) : ℝ) / q.totient|)).bddAbove a
  have chain := one.trans ((Finset.single_le_sum (fun q _ => nonneg q) mem).trans sum)
  rw [classCount_eq, Nat.floor_natCast] at chain
  refine chain.trans ?_
  have L1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx
  rw [Real.rpow_natCast, pow_succ]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact le_mul_of_one_le_right (by positivity) L1

theorem card_filter_Ico {P : ℕ → Prop} [DecidablePred P] {lo hi : ℕ} (h : lo ≤ hi) :
    (((Ico lo hi).filter P).card : ℝ) =
      ((range hi).filter P).card - ((range lo).filter P).card := by
  have u : range hi = range lo ∪ Ico lo hi := by
    rw [range_eq_Ico, range_eq_Ico, Ico_union_Ico_eq_Ico (Nat.zero_le _) h]
  have d : Disjoint (range lo) (Ico lo hi) := by
    rw [range_eq_Ico]; exact Ico_disjoint_Ico_consecutive _ _ _
  rw [u, filter_union, card_union_of_disjoint (disjoint_filter_filter d)]
  push_cast; ring

/-- Eventually `j^(4A) ≤ 2^j - 1`. -/
theorem poly_le_exp (A : ℕ) : ∀ᶠ j : ℕ in atTop, ((j : ℝ) ^ (4*A)) ≤ 2^j - 1 := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (4*A) (by norm_num : (1:ℝ) < 2)
  filter_upwards [t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop 1] with j hj j1
  have p : (0 : ℝ) < 2^j := by positivity
  have two : (2 : ℝ) ≤ 2^j := by
    calc (2 : ℝ) = 2^1 := by norm_num
      _ ≤ 2^j := pow_le_pow_right₀ (by norm_num) j1
  rw [div_lt_iff₀ p] at hj
  linarith

/-- Relative Siegel-Walfisz on dyadic intervals for moduli `2^m ≤ (log 2^j)^A`. -/
theorem dyadicRelative (A : ℕ) : ∃ K : ℝ, ∀ j m a : ℕ, a.Coprime (2^m) →
    (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ A →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ) / (Nat.totient (2^m) : ℝ)|
      ≤ K * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ A := by
  obtain ⟨c, cp, bvs⟩ := bvSingle A
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp ((poly_le_exp A).and (eventually_ge_atTop 2))
  set l2 := Real.log 2
  have l2p : 0 < l2 := Real.log_pos (by norm_num)
  have l2le : l2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  refine ⟨c * 2^(A+2) + 2 * ((j0 : ℝ) * l2)^A, fun j m a cop hm => ?_⟩
  have K0 : 0 ≤ c * 2^(A+2) + 2 * ((j0 : ℝ) * l2)^A := by positivity
  rw [Real.log_pow] at hm ⊢
  set q := 2^m
  set count := (((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD q]).card : ℝ)
  set total := (((Ico (2^j) (2^(j+1))).filter Nat.Prime).card : ℝ)
  have tq : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by positivity)
  rcases Nat.eq_zero_or_pos j with rfl | jpos
  · have c0 : count = 0 := by
      simp only [count, pow_zero, zero_add, pow_one]
      norm_num [Finset.filter_eq_empty_iff, Nat.not_prime_one]
    have t0 : total = 0 := by
      simp only [total, pow_zero, zero_add, pow_one]
      norm_num [Finset.filter_eq_empty_iff, Nat.not_prime_one]
    rw [c0, t0]; simp only [zero_div, sub_zero, abs_zero]; positivity
  have jl : 0 < (j : ℝ) * l2 := by positivity
  have jlA : 0 < ((j : ℝ) * l2) ^ A := by positivity
  rw [mul_div_assoc]
  by_cases big : j0 ≤ j
  · obtain ⟨poly, j2⟩ := hj0 j big
    have qpos : 1 ≤ q := Nat.one_le_two_pow
    -- `q^4 ≤ 2^j - 1`
    have q4 : q^4 ≤ 2^j - 1 := by
      have r1 : ((q : ℝ))^4 ≤ ((j : ℝ) * l2)^(4*A) := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) (by push_cast [q]; exact hm) 4
      have r2 : ((j : ℝ) * l2)^(4*A) ≤ (j : ℝ)^(4*A) :=
        pow_le_pow_left₀ jl.le (mul_le_of_le_one_right (by positivity) l2le) _
      have := r1.trans (r2.trans poly)
      have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
      exact_mod_cast (show ((q^4 : ℕ) : ℝ) ≤ ((2^j - 1 : ℕ) : ℝ) by
        push_cast [Nat.cast_sub h1]; exact this)
    have lo3 : 3 ≤ 2^j - 1 := by
      have : 4 ≤ 2^j := by
        calc 4 = 2^2 := by norm_num
          _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) j2
      omega
    have hle : 2^j - 1 ≤ 2^(j+1) - 1 := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ j); omega
    let u := ZMod.unitOfCoprime a cop
    have e_lo := bvs (2^j - 1) lo3 q qpos q4 u
    have e_hi := bvs (2^(j+1) - 1) (lo3.trans hle) q qpos (q4.trans hle) u
    rw [ZMod.coe_unitOfCoprime] at e_lo e_hi
    -- the interval counts as differences of cumulative counts
    have h1 : 1 ≤ 2^j := Nat.one_le_two_pow
    have h2 : 1 ≤ 2^(j+1) := Nat.one_le_two_pow
    have cnt : count = classCount q (2^(j+1) - 1) a - classCount q (2^j - 1) a := by
      simp only [count, classCount]
      rw [card_filter_Ico (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)),
        Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
      congr 3 <;> ext p <;> simp [ZMod.natCast_eq_natCast_iff]
    have tot : total = Nat.primeCounting (2^(j+1) - 1) - Nat.primeCounting (2^j - 1) := by
      simp only [total, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
      rw [card_filter_Ico (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)),
        Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]
    -- size of each error term
    have err : ∀ n : ℕ, 3 ≤ n → 2^j - 1 ≤ n → n ≤ 2^(j+1) - 1 →
        c * n / Real.log n ^ A ≤ c * 2^(A+1) * (2^j / ((j : ℝ) * l2)^A) := by
      intro n n3 nlo nhi
      have nhi' : (n : ℝ) ≤ 2 * 2^j := by
        have : n ≤ 2 * 2^j := by rw [← pow_succ']; omega
        exact_mod_cast this
      have nlo' : (2 : ℝ)^(j-1) ≤ n := by
        have : 2^(j-1) ≤ 2^j - 1 := by
          have : 2^j = 2 * 2^(j-1) := by rw [← pow_succ']; congr 1; omega
          have : 1 ≤ 2^(j-1) := Nat.one_le_two_pow
          omega
        exact_mod_cast this.trans nlo
      have L : (j : ℝ) * l2 / 2 ≤ Real.log n := by
        have := Real.log_le_log (by positivity) nlo'
        rw [Real.log_pow] at this
        have : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by push_cast [Nat.cast_sub jpos]; ring
        have jj : (2 : ℝ) ≤ j := by exact_mod_cast j2
        nlinarith
      have LA : ((j : ℝ) * l2 / 2)^A ≤ Real.log n ^ A := pow_le_pow_left₀ (by positivity) L A
      calc c * n / Real.log n ^ A ≤ c * (2 * 2^j) / ((j : ℝ) * l2 / 2)^A := by
            apply div_le_div₀ (by positivity) (by gcongr) (by positivity) LA
        _ = c * 2^(A+1) * (2^j / ((j : ℝ) * l2)^A) := by
            rw [div_pow]; field_simp; ring
    have E1 := e_hi.trans (err _ (lo3.trans hle) hle le_rfl)
    have E0 := e_lo.trans (err _ lo3 le_rfl hle)
    have split : |count - total / (Nat.totient q)| ≤
        |(classCount q (2^(j+1) - 1) a : ℝ) - Nat.primeCounting (2^(j+1) - 1) / Nat.totient q| +
        |(classCount q (2^j - 1) a : ℝ) - Nat.primeCounting (2^j - 1) / Nat.totient q| := by
      rw [cnt, tot, sub_div]
      refine (abs_sub _ _).trans_eq' ?_
      congr 1; ring
    have pos : 0 ≤ 2^j / ((j : ℝ) * l2)^A := by positivity
    calc _ ≤ _ := split
      _ ≤ c * 2^(A+1) * (2^j / ((j : ℝ) * l2)^A) + c * 2^(A+1) * (2^j / ((j : ℝ) * l2)^A) :=
          add_le_add E1 E0
      _ = c * 2^(A+2) * (2^j / ((j : ℝ) * l2)^A) := by ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ pos
          have : 0 ≤ 2 * ((j0 : ℝ) * l2)^A := by positivity
          linarith
  · -- finitely many small `j`: both counts are at most `2^j`
    push Not at big
    have cb : count ≤ 2^j := by
      have := card_le_card (filter_subset (fun p => p.Prime ∧ p ≡ a [MOD q])
        (Ico (2^j) (2^(j+1))))
      rw [Nat.card_Ico, pow_succ] at this
      have : (Ico (2^j) (2^(j+1))).card = 2^j := by rw [Nat.card_Ico, pow_succ]; omega
      simp only [count]
      exact_mod_cast (card_le_card (filter_subset _ _)).trans this.le
    have tb : total ≤ 2^j := by
      have : (Ico (2^j) (2^(j+1))).card = 2^j := by rw [Nat.card_Ico, pow_succ]; omega
      simp only [total]
      exact_mod_cast (card_le_card (filter_subset _ _)).trans this.le
    have c0 : 0 ≤ count := by positivity
    have t0 : 0 ≤ total := by positivity
    have td : total / Nat.totient q ≤ 2^j := (div_le_self t0 tq).trans tb
    have lhs : |count - total / Nat.totient q| ≤ 2 * 2^j := by
      rw [abs_le]; constructor <;> nlinarith [div_nonneg t0 (by linarith : (0:ℝ) ≤ Nat.totient q)]
    have jj : ((j : ℝ) * l2)^A ≤ ((j0 : ℝ) * l2)^A :=
      pow_le_pow_left₀ jl.le (by gcongr) A
    have : 2 * 2^j ≤ 2 * ((j0 : ℝ) * l2)^A * (2^j / ((j : ℝ) * l2)^A) := by
      rw [mul_div_assoc', le_div_iff₀ jlA]
      have : (0:ℝ) ≤ 2^j := by positivity
      nlinarith
    have pos : 0 ≤ 2^j / ((j : ℝ) * l2)^A := by positivity
    have cpos : 0 ≤ c * 2^(A+2) * (2^j / ((j : ℝ) * l2)^A) := by positivity
    nlinarith

end Young.Analytic
