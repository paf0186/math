import Mathlib.Combinatorics.Schnirelmann

/-! Schnirelmann's additive basis lemma, used by the packet criterion. -/

open Finset
open scoped Pointwise

namespace Young

/-- The number of elements of `S` in `[1, n]`. -/
private noncomputable def cnt (S : Set ℕ) (n : ℕ) : ℕ := by
  classical exact #{a ∈ Ioc 0 n | a ∈ S}

private noncomputable def dens (S : Set ℕ) : ℝ := by
  classical exact schnirelmannDensity S

private lemma cnt_succ_of_mem {S : Set ℕ} {n : ℕ} (h : n + 1 ∈ S) :
    cnt S (n + 1) = cnt S n + 1 := by
  classical
  unfold cnt
  have hI : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
    ext x
    simp only [mem_insert, mem_Ioc]
    omega
  rw [hI, filter_insert, if_pos h, card_insert_of_notMem (by simp)]

private lemma cnt_eq_of_gap {S : Set ℕ} {a n : ℕ} (han : a ≤ n)
    (h : ∀ x, a < x → x ≤ n → x ∉ S) : cnt S n = cnt S a := by
  classical
  unfold cnt
  congr 1
  ext x
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hx⟩, hS⟩
    exact ⟨⟨h0, not_lt.1 fun hax => h x hax hx hS⟩, hS⟩
  · rintro ⟨⟨h0, hx⟩, hS⟩
    exact ⟨⟨h0, hx.trans han⟩, hS⟩

/-- A translate of `B` starting at `a ∈ A` fills part of the gap `(a, n]`. -/
private lemma cnt_add_gap {A B : Set ℕ} {a n : ℕ} (ha : a ∈ A) (han : a ≤ n) :
    cnt (A + B) a + cnt B (n - a) ≤ cnt (A + B) n := by
  classical
  unfold cnt
  rw [← card_map (addLeftEmbedding a) (s := {x ∈ Ioc 0 (n - a) | x ∈ B}),
    ← card_union_of_disjoint]
  · apply card_le_card
    intro x hx
    simp only [mem_union, mem_map, mem_filter, mem_Ioc, addLeftEmbedding_apply] at hx ⊢
    rcases hx with ⟨⟨h0, h1⟩, h2⟩ | ⟨b, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
    · exact ⟨⟨h0, h1.trans han⟩, h2⟩
    · exact ⟨⟨by omega, by omega⟩, Set.add_mem_add ha h2⟩
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map, mem_filter, mem_Ioc, addLeftEmbedding_apply] at hx hx'
    obtain ⟨b, ⟨⟨h0, _⟩, _⟩, rfl⟩ := hx'
    omega

private lemma dens_mul_le (S : Set ℕ) (n : ℕ) : dens S * n ≤ cnt S n := by
  classical exact schnirelmannDensity_mul_le_card_filter

private lemma cnt_add_lower {A B : Set ℕ} (hA : 0 ∈ A) (hB : 0 ∈ B) (n : ℕ) :
    (cnt A n : ℝ) + dens B * (n - cnt A n) ≤ cnt (A + B) n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ∈ A
    · rcases n with _ | m
      · simp [cnt]
      · have h := ih m (Nat.lt_succ_self m)
        rw [cnt_succ_of_mem hn,
          cnt_succ_of_mem (S := A + B) (by simpa using Set.add_mem_add hn hB)]
        push_cast
        linarith
    · obtain ⟨a, haA, han, hmax⟩ : ∃ a ∈ A, a ≤ n ∧ ∀ x, a < x → x ≤ n → x ∉ A :=
        ⟨Nat.findGreatest (· ∈ A) n, Nat.findGreatest_spec (P := (· ∈ A)) (Nat.zero_le n) hA,
          Nat.findGreatest_le n, fun _ h h' => Nat.findGreatest_is_greatest h h'⟩
      have hlt : a < n := lt_of_le_of_ne han (by rintro rfl; exact hn haA)
      have h := ih a hlt
      have hg : (cnt (A + B) a : ℝ) + cnt B (n - a) ≤ cnt (A + B) n := by
        exact_mod_cast cnt_add_gap haA han
      have hd := dens_mul_le B (n - a)
      rw [Nat.cast_sub han] at hd
      rw [cnt_eq_of_gap han hmax]
      linarith

/-- Schnirelmann's gap inequality. -/
theorem one_sub_schnirelmannDensity_add_le {A B : Set ℕ} [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A + B)] (hA : 0 ∈ A) (hB : 0 ∈ B) :
    1 - schnirelmannDensity (A + B) ≤
      (1 - schnirelmannDensity A) * (1 - schnirelmannDensity B) := by
  suffices h : schnirelmannDensity A + schnirelmannDensity B * (1 - schnirelmannDensity A) ≤
      schnirelmannDensity (A + B) by linarith
  rw [le_schnirelmannDensity_iff]
  intro n hn
  rw [le_div_iff₀ (by exact_mod_cast hn)]
  have h : (#{a ∈ Ioc 0 n | a ∈ A} : ℝ) + schnirelmannDensity B *
      (n - #{a ∈ Ioc 0 n | a ∈ A}) ≤ #{a ∈ Ioc 0 n | a ∈ A + B} := by
    convert cnt_add_lower hA hB n <;> simp only [cnt, dens] <;> congr
  have hα := schnirelmannDensity_mul_le_card_filter (A := A) (n := n)
  have hβ := schnirelmannDensity_le_one (A := B)
  have := mul_le_mul_of_nonneg_left hα (sub_nonneg.2 hβ)
  linarith

private lemma zero_mem_nsmul {A : Set ℕ} (hA : 0 ∈ A) (m : ℕ) : 0 ∈ m • A := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul]; exact ⟨0, ih, 0, hA, rfl⟩

private lemma one_sub_dens_nsmul_le {A : Set ℕ} (hA : 0 ∈ A) (m : ℕ) :
    1 - dens (m • A) ≤ (1 - dens A) ^ m := by
  classical
  have h1 : dens A ≤ 1 := schnirelmannDensity_le_one
  induction m with
  | zero =>
    have : 0 ≤ dens (0 • A) := schnirelmannDensity_nonneg
    simpa using this
  | succ m ih =>
    rw [succ_nsmul, pow_succ]
    exact (one_sub_schnirelmannDensity_add_le (zero_mem_nsmul hA m) hA).trans
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.2 h1))

/-- A set containing `0` and `1` with positive lower density is an additive basis of finite
order. Here `h • A` is the `h`-fold sumset. -/
theorem additiveBasis (A : Set ℕ) [DecidablePred (· ∈ A)] (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    (hd : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * n ≤ ((Finset.Icc 1 n).filter (· ∈ A)).card) :
    ∃ h : ℕ, h • A = Set.univ := by
  obtain ⟨c, hc, n₀, hn₀⟩ := hd
  have hpos : 0 < schnirelmannDensity A := by
    refine lt_of_lt_of_le (lt_min hc (by positivity : (0 : ℝ) < 1 / (n₀ + 1))) ?_
    rw [le_schnirelmannDensity_iff]
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn']
    rcases le_total n₀ n with h | h
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le).trans (hn₀ n h)
    · have hcard : 1 ≤ #{a ∈ Ioc 0 n | a ∈ A} :=
        card_pos.2 ⟨1, by simp only [mem_filter, mem_Ioc]; exact ⟨⟨one_pos, hn⟩, h1⟩⟩
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le).trans
        (le_trans ?_ (by exact_mod_cast hcard : (1 : ℝ) ≤ _))
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      have : (n : ℝ) ≤ n₀ := by exact_mod_cast h
      linarith
  have hdens : dens A = schnirelmannDensity A := by unfold dens; congr
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 2 by norm_num)
    (show 1 - dens A < 1 by rw [hdens]; linarith)
  have hm' := (one_sub_dens_nsmul_le h0 m).trans hm.le
  refine ⟨m + m, ?_⟩
  classical
  rw [add_nsmul]
  apply add_eq_univ_of_one_le_schirelmannDensity_add_schnirelmannDensity
    (zero_mem_nsmul h0 m) (zero_mem_nsmul h0 m)
  simp only [dens] at hm'
  linarith

end Young
