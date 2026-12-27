/- Source: claude-review-primes, Young/PrimesSum.lean.
   Generalized to count either valid triples or matrix widths. -/
import WithBV.PrimesBad

/-!
# Summing the blocks of bad pairs

Deterministic bound on `∑_p #bad(p)` from the estimates on each block.
WithBV.PrimesTransfer chooses the parameters and proves the limits.
-/

open Finset
namespace Young.PrimesReview
open scoped Classical
open Young.Results

theorem dyadic_disjoint (k : ℕ) (s : Finset ℕ) :
    (↑s : Set ℕ).PairwiseDisjoint fun j => dyadicPrimes j k := by
  intro i _ j _ hij
  rw [Function.onFun, disjoint_left]
  intro p hi hj
  simp only [dyadicPrimes, mem_filter, mem_Ico] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show i+1 ≤ j by omega)
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show j+1 ≤ i by omega)
    omega

theorem geom_tail (a b : ℕ) : ∑ i ∈ Ico a b, (1:ℝ)/2^(i+1) ≤ 1/2^a := by
  have tel : ∀ b, a ≤ b → ∑ i ∈ Ico a b, (1:ℝ)/2^(i+1) = 1/2^a - 1/2^b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih2 =>
      rw [sum_Ico_succ_top hb, ih2, pow_succ]; field_simp; ring
  by_cases h : a ≤ b
  · rw [tel b h]
    have : (0:ℝ) < 1/2^b := by positivity
    linarith
  · rw [Ico_eq_empty (by omega)]; simp

theorem sum_inv_pow_le (n : ℕ) : ∑ i ∈ range n, (1:ℝ)/2^(i+1) ≤ 1 := by
  have := geom_tail 0 n
  simpa using this

/-- Cofactors with a fixed large `2`-power: at most `x/(A r)` of them. -/
theorem hitSet_card_le {ok : Criterion} {x k J A r : ℕ} (hA : 0 < A) (hr : 0 < r) :
    ((hitSetFor ok x k J A r).card : ℝ) ≤ x / (A * r) := by
  have sub : hitSetFor ok x k J A r ⊆ Icc 1 (x / (A*r)) := by
    intro n hn
    obtain ⟨hb, hp⟩ := mem_filter.mp hn
    have n1 := (mem_Icc.mp (mem_filter.mp hb).1).1
    have := (mem_Icc.mp (mem_filter.mp hp).1).2
    exact mem_Icc.mpr ⟨n1, (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)⟩
  have := card_le_card sub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at this
  calc ((hitSetFor ok x k J A r).card : ℝ) ≤ ((x / (A*r) : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ x / (A * r) := by
      rw [show ((A:ℝ) * r) = ((A*r : ℕ) : ℝ) by push_cast; ring]
      exact Nat.cast_div_le

/-- Large cofactors of one block, rewritten as a sum of hit counts. -/
theorem hits_large {ok : Criterion} {x k J A j n₀ : ℕ} (hA : 0 < A) :
    ∑ r ∈ dyadicPrimes j k, (((hitSetFor ok x k J A r).filter (n₀ ≤ ·)).card : ℝ) ≤
      ∑ n ∈ (Icc n₀ (x / (A*2^j))).filter (· ∈ badSetFor ok x k J), hits (dyadicPrimes j k) A n := by
  have each : ∀ r ∈ dyadicPrimes j k, ((hitSetFor ok x k J A r).filter (n₀ ≤ ·)) ⊆
      ((Icc n₀ (x / (A*2^j))).filter (· ∈ badSetFor ok x k J)).filter fun n => (A*r*n+1).Prime := by
    intro r hr n hn
    simp only [dyadicPrimes, mem_filter, mem_Ico] at hr
    obtain ⟨hn, n0⟩ := mem_filter.mp hn
    obtain ⟨hb, hp⟩ := mem_filter.mp hn
    obtain ⟨hpx, pr⟩ := mem_filter.mp hp
    have px := (mem_Icc.mp hpx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨n0, ?_⟩, hb⟩, pr⟩
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    have : A*2^j*n ≤ A*r*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left A hr.1.1)
    have e : n*(A*2^j) = A*2^j*n := by ring
    omega
  calc ∑ r ∈ dyadicPrimes j k, (((hitSetFor ok x k J A r).filter (n₀ ≤ ·)).card : ℝ)
      ≤ ∑ r ∈ dyadicPrimes j k, ((((Icc n₀ (x / (A*2^j))).filter (· ∈ badSetFor ok x k J)).filter
          fun n => (A*r*n+1).Prime).card : ℝ) :=
        sum_le_sum fun r hr => by exact_mod_cast card_le_card (each r hr)
    _ = _ := by
        simp only [hits, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        exact sum_comm

/-- The auxiliary primes: dyadic blocks `j ∈ [J, J1)` of primes `≡ 1 (mod 2^(k+1))`. -/
noncomputable def auxP (k J J1 : ℕ) : Finset ℕ := (Ico J J1).biUnion fun j => dyadicPrimes j k

theorem auxP_mem {k J J1 r : ℕ} (hr : r ∈ auxP k J J1) :
    ∃ j ∈ Ico J J1, r ∈ dyadicPrimes j k := mem_biUnion.mp hr

theorem auxP_lower {k J J1 r : ℕ} (hr : r ∈ auxP k J J1) : 2^J ≤ r := by
  obtain ⟨j, hj, hr⟩ := auxP_mem hr
  simp only [dyadicPrimes, mem_filter, mem_Ico] at hr hj
  exact (Nat.pow_le_pow_right (by norm_num) hj.1).trans hr.1.1

theorem recip_auxP (k J J1 : ℕ) :
    recip (auxP k J J1) = ∑ j ∈ Ico J J1, recip (dyadicPrimes j k) := by
  unfold recip auxP; rw [sum_biUnion (dyadic_disjoint k _)]

/-- Deterministic bound on the bad pairs from the block estimates. -/
theorem bad_total {ok : Criterion} (mono : Increases ok) {C η c lam : ℝ}
    (l51 : ∀ M s a₁ b₁ a₂ b₂ : ℕ, 2 ≤ M → 0 < a₁ → 0 < a₂ →
      (a₁:ℤ)*b₂ - a₂*b₁ ≠ 0 →
      (((Ico s (s+M)).filter fun n =>
          (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
          (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂).card : ℝ)
        ≤ C * M / Real.log M ^ 2 * G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)))
    {x k J J1 n₀ i₀ : ℕ} (J2 : 2 ≤ J) (η0 : 0 ≤ η) (c0 : 0 ≤ c) (lam0 : 0 < lam)
    (i0x : i₀ ≤ x)
    (hβ : ∀ j ∈ Ico J J1, ((dyadicPrimes j k).card : ℝ) ≤ c*2^j/(2^(k+1)*j) ∧
      ∀ r ∈ dyadicPrimes j k, ∑ s ∈ (dyadicPrimes j k).filter (· ≠ r), G ((s:ℤ) - r) ≤
        c*2^j/(2^(k+1)*j))
    (hrec : ∀ j ∈ Ico J J1, 1/(4*(2:ℝ)^k*((j:ℝ)+1)) ≤ recip (dyadicPrimes j k))
    (hblk : ∀ i < i₀, ∀ j ∈ Ico J J1,
      2^(i+1)*2^j ≤ x ∧ 2 ≤ x/(2^(i+1)*2^j) + 1 - n₀ ∧
      ((x/(2^(i+1)*2^j) + 1 - n₀ : ℕ):ℝ)^(1/100:ℝ) < n₀ ∧
      lam ≤ Real.log (x/(2^(i+1)*2^j) + 1 - n₀ : ℕ) ∧
      (((Icc n₀ (x/(2^(i+1)*2^j))).filter (· ∈ badSetFor ok x k J)).card : ℝ) ≤
        η*((x/(2^(i+1)*2^j) : ℕ) + 1)) :
    ∑ p ∈ Results.primes x, ((badFor ok (auxP k J J1) k p).card : ℝ) ≤
      x * recip (auxP k J J1) / 2^i₀ + i₀ * n₀ * (auxP k J J1).card +
      2*√η*x*(((J1 - J : ℕ):ℝ) * √c / √((2:ℝ)^J) +
        4*c*√(108*|C|) * recip (auxP k J J1) / lam) := by
  set P := auxP k J J1
  set Tm : ℝ := ((J1 - J : ℕ):ℝ) * √c / √((2:ℝ)^J) + 4*c*√(108*|C|) * recip P / lam
  have red := bad_reduce (ok := ok) @mono (k := k) (x := x) (J := J) (P := P) (fun r hr => auxP_lower (k := k) (J := J) (J1 := J1) hr)
  refine red.trans ?_
  rw [← sum_range_add_sum_Ico _ i0x]
  have rP : ∀ r ∈ P, 0 < r := fun r hr => lt_of_lt_of_le (by positivity) (auxP_lower hr)
  -- large two-adic exponents
  have large : ∑ i ∈ Ico i₀ x, ∑ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) ≤
      x * recip P / 2^i₀ := by
    calc _ ≤ ∑ i ∈ Ico i₀ x, ∑ r ∈ P, (x:ℝ) / (2^(i+1) * r) := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro r hr
          have := hitSet_card_le (ok := ok) (x := x) (k := k) (J := J) (A := 2^(i+1)) (by positivity) (rP r hr)
          simpa using this
      _ = ∑ i ∈ Ico i₀ x, (1:ℝ)/2^(i+1) * (x * recip P) := by
          apply sum_congr rfl; intro i _
          unfold recip; rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro r hr
          have : (r:ℝ) ≠ 0 := by have := rP r hr; positivity
          field_simp
      _ = (∑ i ∈ Ico i₀ x, (1:ℝ)/2^(i+1)) * (x * recip P) := by rw [sum_mul]
      _ ≤ 1/2^i₀ * (x * recip P) := by
          gcongr
          · unfold recip; exact mul_nonneg (by positivity) (sum_nonneg fun r _ => by positivity)
          · exact geom_tail i₀ x
      _ = _ := by ring
  -- small exponents: per i
  have perI : ∀ i < i₀, ∑ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) ≤
      n₀ * P.card + 2*√η*x / 2^(i+1) * Tm := by
    intro i hi
    have split : ∀ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) ≤
        n₀ + (((hitSetFor ok x k J (2^(i+1)) r).filter (n₀ ≤ ·)).card : ℝ) := by
      intro r _
      have e := card_filter_add_card_filter_not (s := hitSetFor ok x k J (2^(i+1)) r)
        (fun n => n₀ ≤ n)
      have sm : ((hitSetFor ok x k J (2^(i+1)) r).filter fun n => ¬ n₀ ≤ n).card ≤ n₀ := by
        refine (card_le_card ?_).trans (card_range n₀).le
        intro n hn; exact mem_range.mpr (by have := (mem_filter.mp hn).2; omega)
      have : ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) =
          (((hitSetFor ok x k J (2^(i+1)) r).filter (n₀ ≤ ·)).card : ℝ) +
          (((hitSetFor ok x k J (2^(i+1)) r).filter fun n => ¬ n₀ ≤ n).card : ℝ) := by
        exact_mod_cast e.symm
      have sm' : (((hitSetFor ok x k J (2^(i+1)) r).filter fun n => ¬ n₀ ≤ n).card : ℝ) ≤ n₀ := by
        exact_mod_cast sm
      linarith
    refine (sum_le_sum split).trans ?_
    rw [sum_add_distrib]
    simp only [sum_const, nsmul_eq_mul]
    rw [mul_comm ((P.card:ℝ))]
    gcongr
    -- the large cofactors, block by block
    have bl : ∀ j ∈ Ico J J1,
        ∑ r ∈ dyadicPrimes j k, (((hitSetFor ok x k J (2^(i+1)) r).filter (n₀ ≤ ·)).card : ℝ) ≤
          2*√η*x / 2^(i+1) * ((1/2^j) * (√(c*2^j/(2^(k+1)*j)) +
            √(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam)) := by
      intro j hj
      obtain ⟨hx, M2, small, hlam, hbad⟩ := hblk i hi j hj
      have j1 : 1 ≤ j := by have := (mem_Ico.mp hj).1; omega
      have hP : ∀ r ∈ dyadicPrimes j k, r.Prime ∧ 4 ≤ r := by
        intro r hr
        simp only [dyadicPrimes, mem_filter, mem_Ico] at hr
        refine ⟨hr.2.1, le_trans ?_ hr.1.1⟩
        calc 4 = 2^2 := by norm_num
          _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (by have := (mem_Ico.mp hj).1; omega)
      have b := block_bound (B := badSetFor ok x k J) l51 (A := 2^(i+1)) (a := i+1) rfl hP M2 small
        lam0 hlam (hβ j hj).1 (hβ j hj).2 η0 hbad
      refine (hits_large (by positivity)).trans (b.trans ?_)
      set Z := x/(2^(i+1)*2^j)
      have Zle : (Z:ℝ) + 1 ≤ 2*x/(2^(i+1)*2^j) := by
        have d : (0:ℝ) < 2^(i+1)*2^j := by positivity
        have z1 : (Z:ℝ) ≤ x/(2^(i+1)*2^j) := by
          have := Nat.cast_div_le (α := ℝ) (m := x) (n := 2^(i+1)*2^j)
          simpa [Z] using this
        have o : (1:ℝ) ≤ x/(2^(i+1)*2^j) := by
          rw [le_div_iff₀ d]; simpa using (show ((2^(i+1)*2^j : ℕ):ℝ) ≤ x by exact_mod_cast hx)
        have : 2*(x:ℝ)/(2^(i+1)*2^j) = 2*(x/(2^(i+1)*2^j)) := by ring
        linarith
      have q0 : 0 ≤ √(c*2^j/(2^(k+1)*j)) + √(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam := by
        positivity
      calc √η * (Z+1) * (√(c*2^j/(2^(k+1)*j)) + √(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam)
          ≤ √η * (2*x/(2^(i+1)*2^j)) * (√(c*2^j/(2^(k+1)*j)) +
              √(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam) := by gcongr
        _ = _ := by field_simp
    rw [show P = auxP k J J1 from rfl, auxP, sum_biUnion (dyadic_disjoint k _)]
    refine (sum_le_sum bl).trans ?_
    rw [← mul_sum]
    gcongr
    -- the j sum
    have t1 : ∀ j ∈ Ico J J1, (1/(2:ℝ)^j) * √(c*2^j/(2^(k+1)*j)) ≤ √c / √((2:ℝ)^J) := by
      intro j hj
      have j1 : (1:ℝ) ≤ j := by
        have := (mem_Ico.mp hj).1; exact_mod_cast (show 1 ≤ j by omega)
      have den : (1:ℝ) ≤ 2^(k+1)*j := by
        nlinarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k+1)]
      have le1 : c*2^j/(2^(k+1)*j) ≤ c*2^j := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg c0 (by positivity : (0:ℝ) ≤ 2^j)]
      have Jj : (2:ℝ)^J ≤ 2^j := pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hj).1
      have s1 := Real.sqrt_le_sqrt le1
      rw [Real.sqrt_mul c0] at s1
      have p0 : 0 < √((2:ℝ)^j) := Real.sqrt_pos.mpr (by positivity)
      have pJ : 0 < √((2:ℝ)^J) := Real.sqrt_pos.mpr (by positivity)
      have sq := Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ 2^j)
      have sJ := Real.sqrt_le_sqrt Jj
      calc 1/(2:ℝ)^j * √(c*2^j/(2^(k+1)*j)) ≤ 1/(2:ℝ)^j * (√c * √(2^j)) := by gcongr
        _ = √c / √((2:ℝ)^j) := by
            rw [one_div_mul_eq_div, div_eq_div_iff (by positivity) p0.ne']
            calc √c * √((2:ℝ)^j) * √((2:ℝ)^j) = √c * (√((2:ℝ)^j) * √((2:ℝ)^j)) := by ring
              _ = √c * 2^j := by rw [sq]
        _ ≤ √c / √((2:ℝ)^J) := by gcongr
    have t2 : ∀ j ∈ Ico J J1, (1/(2:ℝ)^j) * (√(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam) ≤
        4*c*√(108*|C|) * recip (dyadicPrimes j k) / lam := by
      intro j hj
      have j1 : (1:ℝ) ≤ j := by
        have := (mem_Ico.mp hj).1; exact_mod_cast (show 1 ≤ j by omega)
      have r := hrec j hj
      have key : 1/((2:ℝ)^(k+1)*j) ≤ 4 * recip (dyadicPrimes j k) := by
        refine le_trans ?_ (by linarith : 4 * (1/(4*(2:ℝ)^k*((j:ℝ)+1))) ≤ _)
        rw [pow_succ]
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) k]
      have e : (1/(2:ℝ)^j) * (√(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam) =
          c*√(108*|C|)/lam * (1/((2:ℝ)^(k+1)*j)) := by
        field_simp
      rw [e]
      have : 0 ≤ c*√(108*|C|)/lam := by positivity
      calc c*√(108*|C|)/lam * (1/((2:ℝ)^(k+1)*j)) ≤ c*√(108*|C|)/lam * (4 * recip (dyadicPrimes j k)) := by
            gcongr
        _ = _ := by ring
    calc ∑ j ∈ Ico J J1, (1/2^j * (√(c*2^j/(2^(k+1)*j)) +
            √(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam))
        = ∑ j ∈ Ico J J1, (1/(2:ℝ)^j * √(c*2^j/(2^(k+1)*j))) +
          ∑ j ∈ Ico J J1, (1/(2:ℝ)^j * (√(108*|C|) * (c*2^j/(2^(k+1)*j)) / lam)) := by
          rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
      _ ≤ ∑ j ∈ Ico J J1, √c / √((2:ℝ)^J) +
          ∑ j ∈ Ico J J1, 4*c*√(108*|C|) * recip (dyadicPrimes j k) / lam :=
          add_le_add (sum_le_sum t1) (sum_le_sum t2)
      _ = Tm := by
          simp only [Tm, sum_const, Nat.card_Ico, nsmul_eq_mul, P]
          rw [recip_auxP, ← sum_div, ← mul_sum]
          ring
  calc ∑ i ∈ range i₀, ∑ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ) +
        ∑ i ∈ Ico i₀ x, ∑ r ∈ P, ((hitSetFor ok x k J (2^(i+1)) r).card : ℝ)
      ≤ ∑ i ∈ range i₀, ((n₀:ℝ) * P.card + 2*√η*x / 2^(i+1) * Tm) + x * recip P / 2^i₀ :=
        add_le_add (sum_le_sum fun i hi => perI i (mem_range.mp hi)) large
    _ = i₀ * n₀ * P.card + 2*√η*x*Tm * ∑ i ∈ range i₀, (1:ℝ)/2^(i+1) + x * recip P / 2^i₀ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
        congr 1; congr 1
        · ring
        · apply sum_congr rfl; intro i _; ring
    _ ≤ i₀ * n₀ * P.card + 2*√η*x*Tm * 1 + x * recip P / 2^i₀ := by
        have tm0 : 0 ≤ Tm := by
          have : 0 ≤ recip P := by unfold recip; exact sum_nonneg fun r _ => by positivity
          positivity
        gcongr
        exact sum_inv_pow_le i₀
    _ = _ := by ring

end Young.PrimesReview
