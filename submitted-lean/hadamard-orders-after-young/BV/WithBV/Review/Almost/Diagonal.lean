/- Source: claude-young-review, Review/Almost/Diagonal.lean. -/
import WithBV.Review.Almost.Sets

/-!
# Diagonal and off-diagonal split (almost.tex Section 3)

The mean square of `F_B - F_{B_z}` is at most the diagonal
`sum_L b(L)^2 (sum_q lambda(q)^2)(sum_v D_z(L,v)^2)` plus
`sum_{L, L'} sum_{h != 0} b(L) b(L') N(L, L', h) |S(L, L', h)|`.
The diagonal identification uses that the primes `q` exceed every `L`.
-/

open Finset Real

namespace Review.Almost

/-- The range of `h = v' - v`. -/
noncomputable def Hset (X : ℕ) : Finset ℤ := Icc (-(2 * X : ℤ)) (2 * X)

noncomputable def Nq (X L L' : ℕ) (h : ℤ) : ℝ := Expand.N (qset X) lam L L' h
noncomputable def Sv (z X L L' : ℕ) (h : ℤ) : ℝ := Expand.S (vset X) (Dz z) L L' h

theorem lt_of_qset {X q L : ℕ} (hY : 71 * Y X ^ 2 < X) (hq : q ∈ qset X)
    (hL : L ∈ Lset X) : L < q := by
  classical
  obtain ⟨-, q1, -, -⟩ := mem_filter.mp hq
  obtain ⟨-, -, L2, -⟩ := mem_filter.mp hL
  have Yp := Y_pos X
  have hQ : Q X / 10 = X / (10 * Y X) := by unfold Q; field_simp
  have : (L : ℝ) < q := by
    have : 7.1 * Y X < X / (10 * Y X) := by
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  exact_mod_cast this

theorem eq_of_prime_mul {q q' L L' : ℕ} (hq : q.Prime) (hq' : q'.Prime) (h1 : L' < q)
    (h2 : L < q') (hL : 0 < L) (hL' : 0 < L') (e : q * L = q' * L') : q = q' ∧ L = L' := by
  have d : q ∣ q' * L' := e ▸ dvd_mul_right q L
  rcases hq.dvd_mul.mp d with d | d
  · have qq := (Nat.prime_dvd_prime_iff_eq hq hq').mp d
    subst qq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq.pos e⟩
  · exact absurd (Nat.le_of_dvd hL' d) (not_le.mpr h1)

theorem Lset_pos {X L : ℕ} (hL : L ∈ Lset X) : 0 < L := by
  classical
  exact (mem_filter.mp hL).2.2.2.pos

theorem Nq_zero_ne {X L L' : ℕ} (hY : 71 * Y X ^ 2 < X) (hL : L ∈ Lset X) (hL' : L' ∈ Lset X)
    (ne : L ≠ L') : Nq X L L' 0 = 0 := by
  classical
  unfold Nq Expand.N
  refine sum_eq_zero fun q hq => sum_eq_zero fun q' hq' => ?_
  split_ifs with e
  · by_cases hp : lam q * lam q' = 0
    · exact hp
    · exfalso
      have pq := prime_of_lam_ne (left_ne_zero_of_mul hp)
      have pq' := prime_of_lam_ne (right_ne_zero_of_mul hp)
      have e' : q * L = q' * L' := by
        have : ((q * L : ℕ) : ℤ) = ((q' * L' : ℕ) : ℤ) := by push_cast; linarith
        exact_mod_cast this
      exact ne (eq_of_prime_mul pq pq' (lt_of_qset hY hq hL') (lt_of_qset hY hq' hL)
        (Lset_pos hL) (Lset_pos hL') e').2
  · rfl

theorem Nq_zero_self {X L : ℕ} (hL : L ∈ Lset X) :
    Nq X L L 0 = ∑ q ∈ qset X, lam q ^ 2 := by
  classical
  unfold Nq Expand.N
  refine sum_congr rfl fun q hq => ?_
  rw [sum_eq_single q]
  · simp [sq]
  · intro q' _ hne
    rw [if_neg]
    intro e
    apply hne
    have : (q : ℤ) * L = q' * L := by linarith
    have := mul_right_cancel₀ (by exact_mod_cast (Lset_pos hL).ne' : (L : ℤ) ≠ 0) this
    exact_mod_cast this.symm
  · intro h; exact absurd hq h

theorem Sv_zero_self (z X L : ℕ) : Sv z X L L 0 = ∑ v ∈ vset X L, Dz z L v ^ 2 := by
  classical
  unfold Sv Expand.S
  refine sum_congr rfl fun v hv => ?_
  rw [sum_eq_single v]
  · simp [sq]
  · intro v' _ hne
    rw [if_neg]
    intro e; apply hne; omega
  · intro h; exact absurd hv h

theorem lam_le {m : ℕ} : lam m ≤ log m := by
  unfold lam; split_ifs with h
  · rfl
  · exact log_natCast_nonneg m

theorem Nq_nonneg (X L L' : ℕ) (h : ℤ) : 0 ≤ Nq X L L' h := by
  classical
  unfold Nq Expand.N
  refine sum_nonneg fun q _ => sum_nonneg fun q' _ => ?_
  split_ifs
  · exact mul_nonneg (lam_nonneg _) (lam_nonneg _)
  · rfl

/-- The finite split. -/
theorem meanSquare_le (z X : ℕ) (hY : 71 * Y X ^ 2 < X) :
    ∑ n ∈ Icc X (2 * X), (F B X n - F (Bz z) X n) ^ 2 ≤
      ∑ L ∈ Lset X, bL L ^ 2 * (∑ q ∈ qset X, lam q ^ 2) * (∑ v ∈ vset X L, Dz z L v ^ 2) +
      ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ (Hset X).erase 0,
        bL L * bL L' * Nq X L L' h * |Sv z X L L' h| := by
  classical
  set R := range ((2 * X + 1) * (2 * X + 1) + 4 * X + 2)
  have sub : Icc X (2 * X) ⊆ R := by
    intro n hn
    have := (mem_Icc.mp hn).2
    apply mem_range.mpr
    nlinarith
  have step1 : ∑ n ∈ Icc X (2 * X), (F B X n - F (Bz z) X n) ^ 2 ≤
      ∑ n ∈ R, Expand.G (qset X) (Lset X) (vset X) lam bL (Dz z) n ^ 2 := by
    simp only [F_sub_eq]
    exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  have inR : ∀ q ∈ qset X, ∀ L ∈ Lset X, ∀ v ∈ vset X L, q * L + 2 * v ∈ R := by
    intro q hq L hL v hv
    have a := mem_range.mp (mem_filter.mp hq).1
    have b := mem_range.mp (mem_filter.mp hL).1
    have c := mem_range.mp (mem_filter.mp hv).1
    apply mem_range.mpr
    have : q * L ≤ (2 * X + 1) * (2 * X + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have inH : ∀ L ∈ Lset X, ∀ L' ∈ Lset X, ∀ v ∈ vset X L, ∀ v' ∈ vset X L',
      (v' : ℤ) - v ∈ Hset X := by
    intro L _ L' _ v hv v' hv'
    have c := mem_range.mp (mem_filter.mp hv).1
    have c' := mem_range.mp (mem_filter.mp hv').1
    apply mem_Icc.mpr; constructor <;> omega
  rw [Expand.sq_sum_eq _ _ _ _ _ _ R (Hset X) inR inH] at step1
  have split : ∑ L ∈ Lset X, ∑ L' ∈ Lset X, ∑ h ∈ Hset X,
      bL L * bL L' * Expand.N (qset X) lam L L' h * Expand.S (vset X) (Dz z) L L' h =
      ∑ L ∈ Lset X, ∑ L' ∈ Lset X,
      (bL L * bL L' * Nq X L L' 0 * Sv z X L L' 0 +
        ∑ h ∈ (Hset X).erase 0, bL L * bL L' * Nq X L L' h * Sv z X L L' h) := by
    refine sum_congr rfl fun L _ => sum_congr rfl fun L' _ => ?_
    exact (add_sum_erase (Hset X)
      (fun h => bL L * bL L' * Nq X L L' h * Sv z X L L' h)
      (by simp [Hset] : (0 : ℤ) ∈ Hset X)).symm
  rw [split] at step1
  refine step1.trans ?_
  simp only [sum_add_distrib]
  apply add_le_add
  · apply le_of_eq
    refine sum_congr rfl fun L hL => ?_
    rw [sum_eq_single L]
    · rw [Nq_zero_self hL, Sv_zero_self]; ring
    · intro L' hL' ne
      rw [Nq_zero_ne hY hL hL' (Ne.symm ne)]; ring
    · intro h; exact absurd hL h
  · refine sum_le_sum fun L hL => sum_le_sum fun L' hL' => sum_le_sum fun h _ => ?_
    have : 0 ≤ bL L * bL L' * Nq X L L' h :=
      mul_nonneg (mul_nonneg (lam_nonneg _) (lam_nonneg _)) (Nq_nonneg _ _ _ _)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) this

end Review.Almost
