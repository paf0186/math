import ButsonTowers.ShortIntervalExact
import ButsonTowers.ShortIntervalInsertion
import ButsonTowers.ShortIntervalProductClosure
import ButsonTowers.ShortIntervalPrimeFactors

/-! Young, hexagon 2612.08633v1, Appendix A: the recursion (A.1),
F(t) ≤ 11 F(B) + 12, from five friable squares (Drappeau and Shao,
Theorem 1.1 with k = 2), for any packet predicate obeying the two
operations.  The digit matching of "Reducing the excess" and
"Recovering the exact length" is Kolpakov's, as `exact_step`. -/

namespace Young.AppendixA
open ButsonTowers.ShortIntervalLengths ButsonTowers.ShortIntervalBound

variable {P : ℕ → ℕ → Prop}

def Friable (y a : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ a → p ≤ y

/-- n is a sum of one to five squares of positive y-friable integers. -/
def FiveSquares (y n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs ≠ [] ∧ xs.length ≤ 5 ∧ (xs.map (·^2)).sum = n ∧
    ∀ x ∈ xs, 0 < x ∧ Friable y x

/-- Drappeau and Shao, Theorem 1.1 with k = 2 and s(2) = 5. -/
def FiveLogSmooth (κ n₀ : ℕ) : Prop := ∀ n, n₀ ≤ n →
  ∃ xs : List ℕ, xs ≠ [] ∧ xs.length ≤ 5 ∧ (xs.map (·^2)).sum = n ∧
    ∀ x ∈ xs, 0 < x ∧ ∀ p : ℕ, p.Prime → p ∣ x → (p:ℝ) ≤ (Real.log n)^κ

theorem divisor_between {y m : ℕ} (hy : 2 ≤ y) (hm : 1 ≤ m) :
    ∀ n, Friable y n → m ≤ n → ∃ d, d ∣ n ∧ m ≤ d ∧ d < m*y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro fr mn
  by_cases n1 : n = 1
  · subst n1
    have : m = 1 := by omega
    subst this
    exact ⟨1, dvd_rfl, le_rfl, by omega⟩
  obtain ⟨p, pp, k, hk⟩ := Nat.exists_prime_and_dvd n1
  have p2 := pp.two_le
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have klt : k < n := by nlinarith
  by_cases mk : m ≤ k
  · have frk : Friable y k := fun q hq hd => fr q hq (hk ▸ Dvd.dvd.mul_left hd p)
    obtain ⟨d, dd, md, dl⟩ := ih k klt frk mk
    exact ⟨d, hk ▸ Dvd.dvd.mul_left dd p, md, dl⟩
  · refine ⟨n, dvd_rfl, mn, ?_⟩
    have py := fr p pp ⟨k, hk⟩
    have km : k < m := by omega
    calc n = p*k := hk
      _ ≤ y*k := Nat.mul_le_mul_right k py
      _ < y*m := Nat.mul_lt_mul_of_pos_left km (by omega)
      _ = m*y := Nat.mul_comm _ _

/-- The grouping in "Allowing excess length": close a group once its
product reaches 2^64. -/
theorem groups {y : ℕ} (hy : 2 ≤ y) : ∀ n, 0 < n → Friable y n →
    ∃ l : List ℕ, l ≠ [] ∧ l.prod = n ∧ (∀ v ∈ l, 0 < v ∧ v < 2^64*y) ∧
      2^(64*(l.length-1)) ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro npos fr
  by_cases small : n < 2^64*y
  · refine ⟨[n], by simp, by simp, ?_, by simp; omega⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    exact ⟨npos, small⟩
  push Not at small
  have big : 2^64 ≤ n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) small
  obtain ⟨d, ⟨k, hk⟩, dlo, dhi⟩ :=
    divisor_between hy (Nat.one_le_two_pow) n fr big
  have d2 : 2 ≤ d := le_trans (by norm_num) dlo
  have kpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; omega
    · exact h
  have klt : k < n := by nlinarith
  have frk : Friable y k := fun q hq hd => fr q hq (hk ▸ Dvd.dvd.mul_left hd d)
  obtain ⟨l, lne, lprod, lb, lpow⟩ := ih k klt kpos frk
  have len : 1 ≤ l.length := by
    cases l with
    | nil => exact absurd rfl lne
    | cons _ _ => simp
  refine ⟨d :: l, by simp, by simp [lprod, hk], ?_, ?_⟩
  · intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨by omega, dhi⟩
    · exact lb v hv
  · simp only [List.length_cons, Nat.add_sub_cancel]
    have e : 64 * l.length = 64 + 64*(l.length-1) := by omega
    rw [e, pow_add, hk]
    exact Nat.mul_le_mul dlo lpow

/-- "At cost f take the packet product of the g exact lengths." -/
theorem packet_of_list (r : Rules P) {f B : ℕ} (old : ExactThrough P f B) :
    ∀ l : List ℕ, l ≠ [] → (∀ v ∈ l, 0 < v ∧ v < 2^B) →
      P f (2^(l.length-1) * l.prod)
  | [], h, _ => absurd rfl h
  | [v], _, hv => by
    simpa using old v (hv v (by simp)).1 (hv v (by simp)).2
  | v :: w :: l, _, hv => by
    have ih := packet_of_list r old (w :: l) (by simp)
      (fun u hu => hv u (List.mem_cons_of_mem v hu))
    have pv := old v (hv v (by simp)).1 (hv v (by simp)).2
    have := r.product pv ih
    have e : (v :: w :: l).length - 1 = (w :: l).length - 1 + 1 := by simp
    rw [e, pow_succ, List.prod_cons]
    convert this using 1
    ring

/-- "Insert the others in turn as the a in 2a+b." -/
theorem assemble (r : Rules P) {f E : ℕ} (hf : 1 ≤ f) (hE : 1 ≤ E) :
    ∀ xs : List ℕ, xs ≠ [] → (∀ x ∈ xs, ∃ e, e + 1 ≤ E ∧ P f (2^e * x^2)) →
      P (xs.length * f + (xs.length - 1)) (2^E * (xs.map (·^2)).sum)
  | [], h, _ => absurd rfl h
  | [x], _, hx => by
    obtain ⟨e, he, p⟩ := hx x (by simp)
    simpa using raise_excess r hf (by omega : e ≤ E) p
  | x :: y :: xs, _, hx => by
    have ih := assemble r hf hE (y :: xs) (by simp)
      (fun u hu => hx u (List.mem_cons_of_mem x hu))
    obtain ⟨e, he, p⟩ := hx x (by simp)
    have pa := raise_excess r hf (by omega : e ≤ E - 1) p
    have ins := r.insert pa ih
    have pw : 2^E = 2*2^(E-1) := by
      rw [← pow_succ']; congr 1; omega
    have wid : (x :: y :: xs).length * f + ((x :: y :: xs).length - 1)
        = f + ((y :: xs).length * f + ((y :: xs).length - 1)) + 1 := by
      simp only [List.length_cons, Nat.add_sub_cancel]
      ring
    have len : 2^E * ((x :: y :: xs).map (·^2)).sum
        = 2 * (2^(E-1) * x^2) + 2^E * ((y :: xs).map (·^2)).sum := by
      simp only [List.map_cons, List.sum_cons]
      rw [pw]
      ring
    rw [wid, len]
    exact ins

/-- The first step of the appendix: every length below 2^T is attained
with excess at most excess n at width 5f+4. -/
theorem weak_of_fiveSquares (r : Rules P) {f B T y : ℕ} (hf : 1 ≤ f)
    (hB : 64 ≤ B) (hy : 2 ≤ y) (fri : 2^64 * y ≤ 2^B)
    (old : ExactThrough P f B)
    (five : ∀ n, 2^B ≤ n → n < 2^T → FiveSquares y n) :
    WeakThrough P (5*f+4) T := by
  intro n npos nT
  by_cases small : n < 2^B
  · exact ⟨0, Nat.zero_le _, by simpa using r.widen (by omega) (old n npos small)⟩
  push Not at small
  obtain ⟨xs, ne, len, sum, hx⟩ := five n small nT
  have hL : B ≤ n.log2 := (Nat.le_log2 npos.ne').mpr small
  have bound : n < 2^(n.log2+1) := (Nat.log2_lt npos.ne').mp (Nat.lt_succ_self _)
  refine ⟨1 + n.log2/64, ?_, ?_⟩
  · unfold excess; omega
  have each : ∀ x ∈ xs, ∃ e, e + 1 ≤ 1 + n.log2/64 ∧ P f (2^e * x^2) := by
    intro x hxm
    obtain ⟨xpos, xfr⟩ := hx x hxm
    have x2fr : Friable y (x^2) := fun p hp hd => xfr p hp (hp.dvd_of_dvd_pow hd)
    obtain ⟨l, lne, lprod, lb, lpow⟩ := groups hy (x^2) (by positivity) x2fr
    refine ⟨l.length - 1, ?_, ?_⟩
    · have xn : x^2 ≤ n := sum ▸ List.le_sum_of_mem (List.mem_map.mpr ⟨x, hxm, rfl⟩)
      have lt : 64*(l.length-1) < n.log2+1 := by
        by_contra h
        push Not at h
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h
        omega
      omega
    · rw [← lprod]
      exact packet_of_list r old l lne
        (fun v hv => ⟨(lb v hv).1, lt_of_lt_of_le (lb v hv).2 fri⟩)
  have p := assemble r hf (by omega) xs ne each
  rw [sum] at p
  apply r.widen _ p
  have := Nat.mul_le_mul_right f len
  omega

/-- Young (A.1): F(t) ≤ 11 F(B) + 12, given five y-friable squares for the
lengths between 2^B and 2^(8t). -/
theorem step (r : Rules P) {f B t y : ℕ} (hf : 1 ≤ f) (hB : 64 ≤ B)
    (room : 1 + t.log2 ≤ B) (hy : 2 ≤ y) (fri : 2^64 * y ≤ 2^B)
    (old : ExactThrough P f B)
    (five : ∀ n, 2^B ≤ n → n < 2^(8*t) → FiveSquares y n) :
    ExactThrough P (11*f+12) t := by
  have w := weak_of_fiveSquares r hf hB hy fri old five
  have e : 11*f+12 = 2*(5*f+4)+f+4 := by ring
  rw [e]
  exact exact_step r (by omega) room w old

/-- The same step from the Drappeau-Shao form, with friability bound
(8t)^κ on the lengths below 2^(8t). -/
theorem step_of_log {κ n₀ : ℕ} (five : FiveLogSmooth κ n₀) (r : Rules P)
    {f B t : ℕ} (hf : 1 ≤ f) (hB : 64 ≤ B) (room : 1 + t.log2 ≤ B)
    (hy : 2 ≤ (8*t)^κ) (fri : 2^64 * (8*t)^κ ≤ 2^B) (start : n₀ ≤ 2^B)
    (old : ExactThrough P f B) :
    ExactThrough P (11*f+12) t := by
  apply step r hf hB room hy fri old
  intro n nB nt
  obtain ⟨xs, ne, len, sum, hx⟩ := five n (start.trans nB)
  have np : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos B) nB
  have logBound : Real.log n ≤ ((8*t : ℕ) : ℝ) := by
    have nr : (n:ℝ) ≤ (2:ℝ)^(8*t) := by exact_mod_cast nt.le
    have log2 : Real.log 2 ≤ 1 := by
      simpa only [show (2:ℝ)-1=1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have lt := Real.log_le_log (by exact_mod_cast np) nr
    rw [Real.log_pow] at lt
    have nonneg : (0:ℝ) ≤ ((8*t : ℕ) : ℝ) := by positivity
    exact lt.trans (by simpa using mul_le_mul_of_nonneg_left log2 nonneg)
  refine ⟨xs, ne, len, sum, fun x hxm => ⟨(hx x hxm).1, ?_⟩⟩
  intro p hp hd
  have low : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast np)
  exact_mod_cast ((hx x hxm).2 p hp hd).trans (pow_le_pow_left₀ low logBound κ)

end Young.AppendixA

namespace Young.AppendixA
open ButsonTowers.ShortIntervalLengths ButsonTowers.ShortIntervalBound

/-- (A.1) for actual packets: real Hadamard certificates of width 2^w. -/
theorem packet_step {κ n₀ : ℕ} (five : FiveLogSmooth κ n₀)
    {f B t : ℕ} (hf : 1 ≤ f) (hB : 64 ≤ B) (room : 1 + t.log2 ≤ B)
    (hy : 2 ≤ (8*t)^κ) (fri : 2^64 * (8*t)^κ ≤ 2^B) (start : n₀ ≤ 2^B)
    (old : ExactThrough ButsonTowers.ShortIntervalBound.PacketAt f B) :
    ExactThrough ButsonTowers.ShortIntervalBound.PacketAt (11*f+12) t :=
  step_of_log five ⟨packetAt_unit, packetAt_widen, packetAt_product, packetAt_insert⟩
    hf hB room hy fri start old

end Young.AppendixA
