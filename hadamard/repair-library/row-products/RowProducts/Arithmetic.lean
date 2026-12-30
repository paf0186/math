import RowProducts.Integer

/-! Sizes of the integer sums for ternary data, including partial sums. -/
open Finset MeasureTheory
noncomputable section
namespace RowProducts

section Bounds
variable {I : Type*} [Fintype I] [DecidableEq I]

def Ternary (Z : I → I → ℤ) : Prop := ∀ i j, |Z i j| ≤ 1

def data (H : Matrix I I ℚ) (ω : Sample I) (i j : I) : ℤ :=
  if ω j i = 0 then 0 else if ω j i = 1 then (if H i j = 1 then 1 else -1)
    else (if H i j = 1 then -1 else 1)

omit [Fintype I] [DecidableEq I] in
theorem data_ternary (H : Matrix I I ℚ) (ω : Sample I) : Ternary (data H ω) := by
  intro i j
  unfold data
  split_ifs <;> norm_num

theorem readings_data {H : Matrix I I ℚ} (hh : ButsonTowers.IsHadamard H) (ω : Sample I) :
    readings (data H ω) = observed H ω := by
  funext i j
  rcases hh.2.1 i j with h|h <;> norm_num [readings,data,observed,cellValue,realEntry,h]

omit [Fintype I] [DecidableEq I] in
theorem partial_sum_bound {J : Type*} (S : Finset J) (f : J → ℤ) {B : ℤ}
    (h : ∀ k ∈ S, |f k| ≤ B) : |∑ k ∈ S, f k| ≤ S.card * B := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum h

variable {Z : I → I → ℤ}

omit [Fintype I] [DecidableEq I] in
theorem term_bound (hz : Ternary Z) (i a b k l : I) : |term Z i a b k l| ≤ 1 := by
  simp only [term,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hz k l)).trans <|
    (mul_le_of_le_one_right (by positivity) (hz b l)).trans <|
      (mul_le_of_le_one_right (by positivity) (hz a l)).trans (hz i l)

omit [DecidableEq I] in
theorem terms_bound (hz : Ternary Z) (i a b k : I) (S : Finset I) :
    |∑ l ∈ S, term Z i a b k l| ≤ (Fintype.card I:ℤ) := by
  refine (partial_sum_bound S _ (fun l _ => term_bound hz i a b k l)).trans ?_
  rw [mul_one]
  exact_mod_cast card_le_univ S

theorem numerator_bound (hz : Ternary Z) (i a b k j : I) :
    |numerator Z i a b k j| ≤ (Fintype.card I:ℤ) := by
  rw [numerator_sum]
  split
  · simp
  · exact terms_bound hz i a b k _

theorem comparison_bound (q : Fractions) (s : ℕ) (hz : Ternary Z) (i a b k j : I) :
    (Fintype.card I:ℤ)*q.a^4*q.d^4 ≤ (Fintype.card I:ℤ)*q.b^4*q.e^4 ∧
    8*(s:ℤ)*|numerator Z i a b k j| *q.b^4*q.e^4 ≤
      8*(s:ℤ)*Fintype.card I*q.b^4*q.e^4 := by
  have ha := q.hab
  have hd := q.hde
  have hn := numerator_bound hz i a b k j
  constructor <;> gcongr

end Bounds

section Vote
variable {I : Type*} [Fintype I] [LinearOrder I] {Z : I → I → ℤ}

theorem score_sum_bound (hz : Ternary Z) (i j a b : I) (S : Finset I) :
    |∑ k ∈ S, raw Z i j a b k * Z k j| ≤ (Fintype.card I:ℤ)^2 := by
  have h (k : I) (_ : k ∈ S) : |raw Z i j a b k * Z k j| ≤ (Fintype.card I:ℤ) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hz k j)).trans (numerator_bound hz i a b k j)
  refine (partial_sum_bound _ _ h).trans ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ S) (by positivity)

theorem int_score_bound (q : Fractions) (s : ℕ) (hz : Ternary Z) (i j a b : I) :
    |intScore q s (raw Z i j) (fun k => Z k j) a b| ≤ (Fintype.card I:ℤ)^2 := by
  rw [intScore,abs_mul,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hz b j)).trans (hz a j))).trans ?_
  exact score_sum_bound hz i j a b _

attribute [local instance] pairOrder

theorem block_sum_bound (q : Fractions) (s : ℕ) (hz : Ternary Z) (i j : I)
    (G : Finset (I × I)) (m : ℕ) (b : Fin (G.card / m)) (S : Finset (Fin m)) :
    let u := G.orderEmbOfFin rfl
    |∑ k ∈ S, let e := u (blockIndex G.card m b k);
               intScore q s (raw Z i j) (fun l => Z l j) e.1 e.2| ≤ (Fintype.card I:ℤ)^4 := by
  intro u
  have hm : m ≤ G.card := by
    have h := Nat.div_mul_le_self G.card m
    exact le_trans (le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_le_of_lt ((Nat.zero_le b.val).trans_lt b.isLt))) h
  have hS : S.card ≤ (Fintype.card I)^2 := by
    have hg := card_le_univ G
    rw [Fintype.card_prod,← sq] at hg
    exact (card_le_univ S).trans (by rw [Fintype.card_fin]; exact hm.trans hg)
  refine (partial_sum_bound S _ (fun k _ => int_score_bound q s hz i j
    (u (blockIndex G.card m b k)).1 (u (blockIndex G.card m b k)).2)).trans ?_
  rw [show (Fintype.card I:ℤ)^4 = (Fintype.card I:ℤ)^2 * (Fintype.card I:ℤ)^2 by ring]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

theorem integer_recovery_bound (q : Fractions) {H : Matrix I I ℚ}
    (hh : ButsonTowers.IsHadamard H) (hn : 4 ≤ Fintype.card I)
    (s : ℕ) (hs : 0 < s) (ht : sparse H s)
    (hrate : 65536 * (s:ℝ)^2 * Real.log (Fintype.card I) ≤
      (Fintype.card I:ℝ) * q.channel.p^4 * q.channel.ρ^8) :
    1 - 3 / (Fintype.card I:ℝ)^2 ≤
      (sampleLaw q.channel).real {ω : Sample I | ∀ i j,
        (integerDecode q s (data H ω) i j : ℝ) = realEntry H i j} := by
  simp_rw [integer_decode_eq q hs,readings_data hh]
  exact recovery_success_bound q.channel hh hn s hs ht hrate

end Vote
end RowProducts
