/- Source: claude-review-cutoff, ReviewSecond.lean. -/
import WithBV.Sharp.SieveTail

open Finset ReviewSieve ReviewB2
namespace ReviewSecond

/-- The (B2) bound for the `v` sum: `B = 2⌊Y⌋+2`, modulus `2h`, `K = 2u+1`. -/
noncomputable def betaL (lam Y : ℝ) (u h r : ℕ) (Eb : ℝ) : ℝ :=
  ((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * h : ℕ) : ℝ) * (80 / lam ^ 2) * (FK (2 * u + 1) * FK (2 * h)) ^ 2 *
    FK (2 * h) ^ r * Eb

lemma odd_mul_modEq {x h : ℤ} (hx : Odd x) (hh : h ∣ x) : x ≡ h [ZMOD 2 * h] := by
  obtain ⟨k, rfl⟩ := hh
  have hk : Odd k := Int.odd_mul.mp hx |>.2
  obtain ⟨t, rfl⟩ := hk
  rw [Int.modEq_iff_dvd]
  exact ⟨-t, by ring⟩

set_option maxHeartbeats 1000000 in
theorem Vsum (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (u h : ℕ) (hu : Odd u) (huY : (u : ℝ) ≤ 2 * Y) (hh : Odd h)
    (hhE : (h : ℝ) ≤ Real.exp (lam / 100)) (z : ℤ) (hz0 : 0 ≤ z) (hz8 : (z : ℝ) ≤ 8 * Y)
    (r : ℕ) (hr : r ≤ 6) (Eb : ℝ)
    (hEb : ∀ N : ℕ, ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ r - 1) * fp p ^ 2 / p) ≤ Eb) :
    ∑ v ∈ (Vset Y u h).filter (fun v => ((u + 2 * v : ℕ) : ℤ) ≠ z),
      FK (((u + 2 * v : ℕ) : ℤ) - z).natAbs ^ r ≤ betaL lam Y u h r Eb := by
  have hl := lam_facts lam hlam
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have hYbig : 10 ^ 20 ≤ Y := by
    rw [hY]; have := Real.add_one_le_exp lam; linarith
  set a : Fin 2 → ℤ := ![2, 1] with hadef
  set b : Fin 2 → ℤ := ![-1, -(u : ℤ) - 1] with hbdef
  set K := 2 * u + 1
  set B : ℕ := 2 * ⌊Y⌋₊ + 2
  set M0 : ℤ := (u : ℤ) + 2 * ⌈2 * Y⌉₊ - 1
  have hK0 : K ≠ 0 := by omega
  have hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ K →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)) := by
    intro p hp hp5 hpK
    have hp2 : ¬ (p : ℤ) ∣ 2 := by
      intro hd; have := Int.le_of_dvd (by norm_num) hd; omega
    have hp1 : ¬ (p : ℤ) ∣ 1 := by
      intro hd; have := Int.le_of_dvd (by norm_num) hd; omega
    have hpK' : ¬ (p : ℤ) ∣ (K : ℤ) := fun hd => hpK (Int.natCast_dvd_natCast.mp hd)
    refine ⟨fun i => ?_, fun i i' hii => ?_⟩
    · fin_cases i
      · simpa [hadef] using hp2
      · simpa [hadef] using hp1
    · fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · simp only [hadef, hbdef, K] at hpK' ⊢; push_cast at hpK'
        intro hd; apply hpK'
        have : (2 * (u : ℤ) + 1) = -(2 * (-(u : ℤ) - 1) - 1 * -1) := by ring
        rw [this, dvd_neg]; simpa using hd
      · simp only [hadef, hbdef, K] at hpK' ⊢; push_cast at hpK'
        intro hd; apply hpK'
        have : (2 * (u : ℤ) + 1) = (1 * -1 - 2 * (-(u : ℤ) - 1)) := by ring
        rw [this]; simpa using hd
      · exact absurd rfl hii
  have hm : 0 < 2 * h := by have := hh.pos; omega
  have hB1 : Y ≤ (B : ℝ) := by
    simp only [B]; push_cast; have := Nat.lt_floor_add_one Y; linarith
  have hB2 : (B : ℝ) ≤ 3 * Y := by
    simp only [B]; push_cast; have := Nat.floor_le hY0.le; linarith
  have hmE : ((2 * h : ℕ) : ℝ) ≤ 8 * lam * Real.exp (lam / 100) := by
    push_cast
    have : (1 : ℝ) ≤ Real.exp (lam / 100) := Real.one_le_exp (by positivity)
    nlinarith
  have hX : Real.sqrt (B + 1) ≤ Y := by
    rw [Real.sqrt_le_left hY0.le]; nlinarith
  have hW : ∀ x ∈ Sset a b M0 h z B (2 * h) Y, (((x - z).natAbs : ℕ) : ℝ) ≤ 10 * Y := by
    intro x hx
    simp only [Sset, mem_filter, mem_Ioc] at hx
    have h1 : (M0 : ℝ) < x := by exact_mod_cast hx.1.1
    have h2 : (x : ℝ) ≤ M0 + B := by exact_mod_cast hx.1.2
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * Y by linarith)
    simp only [M0, B] at h1 h2; push_cast at h1 h2
    have hfl := Nat.floor_le hY0.le
    have hc0 : (0 : ℝ) ≤ ⌈2 * Y⌉₊ := Nat.cast_nonneg _
    have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have hz0' : (0 : ℝ) ≤ z := by exact_mod_cast hz0
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
    rw [abs_le]; constructor <;> linarith
  have hB2c := B2c ls 2 (Or.inr rfl) K hK0 a b hgood M0 h z B (2 * h) hm Y r hr lam Y Eb hlam hY
    hB1 hB2 hmE hX hW hEb
  refine le_trans ?_ (hB2c.trans (le_of_eq rfl))
  -- the v sum injects into Sset
  rw [← Finset.sum_image (f := fun x : ℤ => FK (x - z).natAbs ^ r)
    (g := fun v : ℕ => ((u + 2 * v : ℕ) : ℤ)) (by intro v1 _ v2 _ he; simp only at he; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨hv1, hvz⟩ := mem_filter.mp hv
    obtain ⟨hvI, hvo, hvp, hLp, hhd⟩ := mem_filter.mp hv1
    rw [mem_Icc] at hvI
    have hv2Y : 2 * Y ≤ (v : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hvI.1)
    have hv3Y : (v : ℝ) ≤ 3 * Y := le_trans (by exact_mod_cast hvI.2) (Nat.floor_le (by linarith))
    simp only [Sset, mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_, hvz, ?_⟩
    · simp only [M0]; push_cast; omega
    · simp only [M0, B]; push_cast
      have : ⌊3 * Y⌋₊ ≤ ⌈2 * Y⌉₊ + ⌊Y⌋₊ := by
        have h1 := Nat.floor_le (show 0 ≤ 3 * Y by linarith)
        have h2 := Nat.le_ceil (2 * Y)
        have h3 := Nat.lt_floor_add_one Y
        have : (⌊3 * Y⌋₊ : ℝ) < ⌈2 * Y⌉₊ + ⌊Y⌋₊ + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have := hvI.2
      omega
    · rw [show ((2 * h : ℕ) : ℤ) = 2 * (h : ℤ) by push_cast; ring]
      apply odd_mul_modEq
      · have : Odd (u + 2 * v) := hu.add_even (even_two_mul _)
        exact_mod_cast this
      · exact_mod_cast hhd
    · intro i
      fin_cases i
      · simp only [hadef, hbdef, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        have hp : (2 * ((u + 2 * v : ℕ) : ℤ) + -1) = ((2 * (u + 2 * v) - 1 : ℕ) : ℤ) := by
          have : 1 ≤ 2 * (u + 2 * v) := by have := hu.pos; omega
          push_cast [this]; ring
        rw [hp]
        refine ⟨by exact_mod_cast hLp.pos, by simpa using hLp, ?_⟩
        have : 1 ≤ 2 * (u + 2 * v) := by have := hu.pos; omega
        push_cast [this]
        have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
        linarith
      · simp only [hadef, hbdef, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hp : (1 * ((u + 2 * v : ℕ) : ℤ) + (-(u : ℤ) - 1)) = ((2 * v - 1 : ℕ) : ℤ) := by
          have : 1 ≤ 2 * v := by have := hvo.pos; omega
          push_cast [this]; ring
        rw [hp]
        refine ⟨by exact_mod_cast hvp.pos, by simpa using hvp, ?_⟩
        have : 1 ≤ 2 * v := by have := hvo.pos; omega
        push_cast [this]
        linarith
  · intro x _ _; exact pow_nonneg (FK_pos _).le _


/-- Odd `u ∈ [Y, 2Y]` with `2u-1` prime. -/
noncomputable def Uset (Y : ℝ) : Finset ℕ :=
  (Icc ⌈Y⌉₊ ⌊2 * Y⌋₊).filter (fun u => Odd u ∧ (2 * u - 1).Prime)

noncomputable def gammaU (lam Y : ℝ) (k : ℕ) : ℝ :=
  ((2 * ⌊Y⌋₊ + 2 : ℕ) / (2 * k : ℕ) : ℝ) * (6.5 / lam ^ 1) * (FK 1 * FK (2 * k)) ^ 1 *
    FK (2 * k) ^ 2 * (131 / 100)

set_option maxHeartbeats 1000000 in
theorem Usum (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (k u0 : ℕ) (hk : 0 < k) (hkE : (k : ℝ) ≤ 4 * lam * Real.exp (lam / 100)) :
    ∑ u ∈ (Uset Y).filter (fun u : ℕ => (k : ℤ) ∣ (u : ℤ) - u0), FK (2 * u + 1) ^ 2 ≤ gammaU lam Y k := by
  have hl := lam_facts lam hlam
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have hYbig : 10 ^ 20 ≤ Y := by
    rw [hY]; have := Real.add_one_le_exp lam; linarith
  set a : Fin 1 → ℤ := ![1] with hadef
  set b : Fin 1 → ℤ := ![-2] with hbdef
  set B : ℕ := 2 * ⌊Y⌋₊ + 2
  set M0 : ℤ := 2 * ⌈Y⌉₊
  have hgood : ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p ∣ 1 →
      (∀ i, ¬ (p : ℤ) ∣ a i) ∧ (∀ i i', i ≠ i' → ¬ (p : ℤ) ∣ (a i * b i' - a i' * b i)) := by
    intro p hp hp5 _
    refine ⟨fun i => ?_, fun i i' hii => absurd (Subsingleton.elim i i') hii⟩
    fin_cases i
    simp only [hadef, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    intro hd; have := Int.le_of_dvd (by norm_num) hd; omega
  have hm : 0 < 2 * k := by omega
  have hB1 : Y ≤ (B : ℝ) := by
    simp only [B]; push_cast; have := Nat.lt_floor_add_one Y; linarith
  have hB2 : (B : ℝ) ≤ 3 * Y := by
    simp only [B]; push_cast; have := Nat.floor_le hY0.le; linarith
  have hmE : ((2 * k : ℕ) : ℝ) ≤ 8 * lam * Real.exp (lam / 100) := by push_cast; linarith
  have hX : Real.sqrt (B + 1) ≤ Y := by
    rw [Real.sqrt_le_left hY0.le]; nlinarith
  have hW : ∀ x ∈ Sset a b M0 (2 * u0 + 1) 0 B (2 * k) Y, (((x - 0).natAbs : ℕ) : ℝ) ≤ 10 * Y := by
    intro x hx
    simp only [Sset, mem_filter, mem_Ioc] at hx
    have h1 : (M0 : ℝ) < x := by exact_mod_cast hx.1.1
    have h2 : (x : ℝ) ≤ M0 + B := by exact_mod_cast hx.1.2
    have hc := Nat.ceil_lt_add_one hY0.le
    simp only [M0, B] at h1 h2; push_cast at h1 h2
    have hfl := Nat.floor_le hY0.le
    have hc0 : (0 : ℝ) ≤ ⌈Y⌉₊ := Nat.cast_nonneg _
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast
    rw [abs_le]; constructor <;> linarith
  have hEb : ∀ N : ℕ, ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ 2 - 1) * fp p ^ 1 / p) ≤ 131 / 100 :=
    Eb12
  have hB2c := B2c ls 1 (Or.inl rfl) 1 one_ne_zero a b hgood M0 (2 * u0 + 1) 0 B (2 * k) hm Y 2
    (by norm_num) lam Y (131 / 100) hlam hY hB1 hB2 hmE hX hW hEb
  refine le_trans ?_ (hB2c.trans (le_of_eq rfl))
  have hrw : ∑ u ∈ (Uset Y).filter (fun u : ℕ => (k : ℤ) ∣ (u : ℤ) - u0), FK (2 * u + 1) ^ 2 =
      ∑ u ∈ (Uset Y).filter (fun u : ℕ => (k : ℤ) ∣ (u : ℤ) - u0),
        (fun x : ℤ => FK (x - 0).natAbs ^ 2) (((2 * u + 1 : ℕ) : ℤ)) := by
    apply sum_congr rfl; intro u _; simp only [sub_zero, Int.natAbs_natCast]
  rw [hrw]
  rw [← Finset.sum_image (f := fun x : ℤ => FK (x - 0).natAbs ^ 2)
    (g := fun u : ℕ => ((2 * u + 1 : ℕ) : ℤ)) (by intro v1 _ v2 _ he; simp only at he; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hu1, hku⟩ := mem_filter.mp hu
    obtain ⟨huI, huo, hup⟩ := mem_filter.mp hu1
    rw [mem_Icc] at huI
    have huY : Y ≤ (u : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast huI.1)
    simp only [Sset, mem_filter, mem_Ioc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [M0]; push_cast; omega
    · simp only [M0, B]; push_cast
      have : ⌊2 * Y⌋₊ ≤ ⌈Y⌉₊ + ⌊Y⌋₊ := by
        have h1 := Nat.floor_le (show 0 ≤ 2 * Y by linarith)
        have h2 := Nat.le_ceil Y
        have h3 := Nat.lt_floor_add_one Y
        have : (⌊2 * Y⌋₊ : ℝ) < ⌈Y⌉₊ + ⌊Y⌋₊ + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have := huI.2
      omega
    · obtain ⟨t, ht⟩ := hku
      rw [Int.modEq_iff_dvd]
      exact ⟨-t, by push_cast; linear_combination (-2) * ht⟩
    · push_cast; omega
    · intro i
      fin_cases i
      simp only [hadef, hbdef, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hp : (1 * ((2 * u + 1 : ℕ) : ℤ) + -2) = ((2 * u - 1 : ℕ) : ℤ) := by
        have : 1 ≤ 2 * u := by have := huo.pos; omega
        push_cast [this]; ring
      rw [hp]
      refine ⟨by exact_mod_cast hup.pos, by simpa using hup, ?_⟩
      have : 1 ≤ 2 * u := by have := huo.pos; omega
      push_cast [this]
      linarith
  · intro x _ _; exact pow_nonneg (FK_pos _).le _


lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg (fun x _ => hf x)
    linarith


lemma amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * c ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc)
    (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]

/-- The weight of a quadruple. -/
noncomputable def Wq (z z' : ℕ × ℕ) : ℝ :=
  (FK (z.1 + 2 * z.2) * FK (z'.1 + 2 * z'.2) * FK ((z.2 : ℤ) - z'.2).natAbs) ^ 2

lemma Wq_nonneg (z z' : ℕ × ℕ) : 0 ≤ Wq z z' := sq_nonneg _

lemma Uset_mem {Y : ℝ} (hY : 0 ≤ Y) {u : ℕ} (hu : u ∈ Uset Y) :
    Odd u ∧ (u : ℝ) ≤ 2 * Y ∧ Y ≤ u := by
  simp only [Uset, mem_filter, mem_Icc] at hu
  exact ⟨hu.2.1, le_trans (by exact_mod_cast hu.1.2) (Nat.floor_le (by linarith)),
    (Nat.le_ceil Y).trans (by exact_mod_cast hu.1.1)⟩

lemma Vset_mem {Y : ℝ} (hY : 0 ≤ Y) {u h v : ℕ} (hv : v ∈ Vset Y u h) :
    2 * Y ≤ (v : ℝ) ∧ (v : ℝ) ≤ 3 * Y := by
  simp only [Vset, mem_filter, mem_Icc] at hv
  exact ⟨(Nat.le_ceil _).trans (by exact_mod_cast hv.1.1),
    le_trans (by exact_mod_cast hv.1.2) (Nat.floor_le (by linarith))⟩

/-- `Vsum` at `z = 0`, where no point is excluded. -/
lemma Vsum0 (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (u h : ℕ) (hu : Odd u) (huY : (u : ℝ) ≤ 2 * Y) (hh : Odd h)
    (hhE : (h : ℝ) ≤ Real.exp (lam / 100)) (r : ℕ) (hr : r ≤ 6) (Eb : ℝ)
    (hEb : ∀ N : ℕ, ∏ p ∈ (Icc 5 N).filter Nat.Prime, (1 + (fp p ^ r - 1) * fp p ^ 2 / p) ≤ Eb) :
    ∑ v ∈ Vset Y u h, FK (u + 2 * v) ^ r ≤ betaL lam Y u h r Eb := by
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have := Vsum ls lam Y hlam hY u h hu huY hh hhE 0 le_rfl (by simp; linarith) r hr Eb hEb
  refine le_trans (le_of_eq ?_) this
  rw [filter_true_of_mem (fun v _ => by have := hu.pos; omega)]
  apply sum_congr rfl; intro v _
  simp only [sub_zero, Int.natAbs_natCast]

/-- `Vsum` at `z = u + 2v'`, which weighs `v - v'`. -/
lemma Vsum_diff (ls : ArithLS) (lam Y : ℝ) (hlam : Real.exp (10 ^ 12) ≤ lam) (hY : Y = Real.exp lam)
    (u h v' : ℕ) (hu : Odd u) (huY : (u : ℝ) ≤ 2 * Y) (hv'Y : (v' : ℝ) ≤ 3 * Y) (hh : Odd h)
    (hhE : (h : ℝ) ≤ Real.exp (lam / 100)) :
    ∑ v ∈ (Vset Y u h).filter (fun v => v ≠ v'), FK ((v : ℤ) - v').natAbs ^ 6 ≤
      betaL lam Y u h 6 (16 / 5) := by
  have hY0 : 0 < Y := by rw [hY]; exact Real.exp_pos _
  have := Vsum ls lam Y hlam hY u h hu huY hh hhE ((u + 2 * v' : ℕ) : ℤ) (by positivity)
    (by push_cast; linarith) 6 (by norm_num) (16 / 5) Eb26
  refine le_trans ?_ this
  have hfe : (Vset Y u h).filter (fun v => v ≠ v') =
      (Vset Y u h).filter (fun v => ((u + 2 * v : ℕ) : ℤ) ≠ ((u + 2 * v' : ℕ) : ℤ)) := by
    apply filter_congr; intro v _; constructor <;> intro h1 h2 <;> apply h1 <;> push_cast at * <;> omega
  rw [hfe]
  apply sum_le_sum; intro v hv
  have hne : v ≠ v' := by
    have := (mem_filter.mp hv).2; intro e; apply this; rw [e]
  apply pow_le_pow_left₀ (FK_pos _).le
  have e : (((u + 2 * v : ℕ) : ℤ) - ((u + 2 * v' : ℕ) : ℤ)).natAbs = 2 * ((v : ℤ) - v').natAbs := by
    push_cast
    rw [show (u : ℤ) + 2 * v - (u + 2 * v') = 2 * ((v : ℤ) - v') by ring, Int.natAbs_mul]; rfl
  rw [e]
  apply FK_mono _ _ (by have : ((v : ℤ) - v').natAbs ≠ 0 := by omega
                        omega) (dvd_mul_left _ _)

lemma sum_filter_prod_ne {A B : Finset ℕ} (g : ℕ × ℕ → ℝ) :
    ∑ x ∈ (A ×ˢ B).filter (fun x => x.1 ≠ x.2), g x =
      ∑ b ∈ B, ∑ a ∈ A.filter (fun a => a ≠ b), g (a, b) := by
  rw [sum_filter, sum_product_right]
  apply sum_congr rfl; intro b _
  rw [sum_filter]

end ReviewSecond
