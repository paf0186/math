/- Source: claude-review-primes, Young/PrimesAssembly.lean.
   Generalized to count either valid triples or matrix widths. -/
import WithBV.PrimesSum
import Mathlib.NumberTheory.Chebyshev

/-!
# Assembly: `ShiftedCounts` from the external inputs

`Young.Results.ShiftedCounts` (the analytic input of `prime_targets` and
`primes_one_mod_64`) follows from Young's Lemmas 5.1 and 5.2,
Bombieri-Vinogradov, Siegel-Walfisz, the Drappeau-Shao input
`ThreeLogSmooth`, and the intermediate width statement of almost.tex.
-/

open Finset Filter
namespace Young.PrimesReview
open scoped Classical
open Young.Results

theorem shift_iff {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (ro : Odd r) :
    Shift p r ↔ r ∣ p - 1 := by
  constructor
  · rintro ⟨j, n, _, eq⟩
    rw [eq]; exact Dvd.dvd.mul_left (dvd_mul_right r n) _
  · rintro ⟨t, ht⟩
    have p2 := hp.two_le
    have pne : p ≠ 2 := by
      rintro rfl
      have : r ∣ 1 := ⟨t, by simpa using ht⟩
      exact hr.one_lt.ne' (Nat.dvd_one.mp this)
    have po : Odd p := hp.odd_of_ne_two pne
    have ev : 2 ∣ r*t := by
      rw [← ht]; exact (Nat.Odd.sub_odd po odd_one).two_dvd
    have te : 2 ∣ t := (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_two_left.mpr ro) ev)
    have t0 : t ≠ 0 := by
      rintro rfl; simp at ht; omega
    obtain ⟨a, n, on, rfl⟩ := Nat.exists_eq_two_pow_mul_odd t0
    have a1 : a ≠ 0 := by
      rintro rfl
      simp at te
      exact (Nat.not_even_iff_odd.mpr on) (even_iff_two_dvd.mpr te)
    refine ⟨a-1, n, on, ?_⟩
    rw [ht, show a-1+1 = a by omega]; ring

theorem divisors_card {P : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hP : ∀ r ∈ P, r.Prime ∧ Odd r) :
    ((divisors P p).card : ℝ) = W P p := by
  unfold divisors W
  congr 2
  apply filter_congr
  intro r hr
  exact shift_iff hp (hP r hr).1 (hP r hr).2

theorem recip_le_recipPhi {P : Finset ℕ} (hP : ∀ r ∈ P, r.Prime) : recip P ≤ recipPhi P := by
  unfold recip recipPhi
  apply sum_le_sum
  intro r hr
  have : (1:ℝ) < r := by exact_mod_cast (hP r hr).one_lt
  apply one_div_le_one_div_of_le (by linarith); linarith

theorem primes_eq (x : ℕ) : Results.primes x = primesTo x := rfl

/-- LowCount at one `x` from the Bombieri-Vinogradov bound and the size of `P`. -/
theorem low_at {x m : ℕ} {P : Finset ℕ} {B E T ε : ℝ}
    (hP : ∀ r ∈ P, r.Prime ∧ Odd r ∧ r < 2^m)
    (hQ : (2:ℝ)^(2*m) ≤ √(x:ℝ) / Real.log x ^ B)
    (bv : ∑ q ∈ Icc 1 ⌊√(x:ℝ) / Real.log x ^ B⌋₊,
        |(piAP x q 1 : ℝ) - Li x / (Nat.totient q : ℝ)| ≤ E)
    (lx : 0 < Real.log x) (Li0 : 0 ≤ Li x) (Li3 : Li x ≤ 3 * (x / Real.log x))
    (hT : T ≤ recip P) (T48 : 48/ε ≤ T) (T1 : 1 ≤ T) (ep : 0 < ε)
    (hE : 24 * E ≤ ε/4 * (x / Real.log x)) :
    LowCount x P (recipPhi P / 2) ε := by
  have hPr : ∀ r ∈ P, r.Prime := fun r hr => (hP r hr).1
  have S1 : T ≤ recipPhi P := hT.trans (recip_le_recipPhi hPr)
  set Q := ⌊√(x:ℝ) / Real.log x ^ B⌋₊
  have lt : ∀ r ∈ P, ((r:ℕ):ℝ) < 2^m := fun r hr => by exact_mod_cast (hP r hr).2.2
  have hQ' : ∀ r ∈ P, ∀ s ∈ P, r*s ≤ Q := by
    intro r hr s hs
    apply Nat.le_floor
    have := mul_lt_mul'' (lt r hr) (lt s hs) (by positivity) (by positivity)
    push_cast
    rw [← pow_add, show m+m = 2*m by ring] at this
    linarith
  have Q1 : 1 ≤ Q := by
    apply Nat.le_floor
    have : (1:ℝ) ≤ 2^(2*m) := one_le_pow₀ (by norm_num)
    push_cast; linarith
  have hPQ : ∀ r ∈ P, r ≤ Q := fun r hr =>
    (Nat.le_mul_of_pos_right r (hPr r hr).pos).trans (hQ' r hr r hr)
  have lc := low_count hPr hQ' Q1 hPQ Li0 bv (by linarith)
  unfold LowCount
  rw [primes_eq]
  have eq : ((primesTo x).filter fun p => ((divisors P p).card:ℝ) < recipPhi P / 2) =
      (primesTo x).filter fun p => W P p < recipPhi P / 2 := by
    apply filter_congr
    intro p hp
    rw [divisors_card (mem_filter.mp hp).2 (fun r hr => ⟨(hP r hr).1, (hP r hr).2.1⟩)]
  rw [eq]
  refine lc.trans ?_
  have S0 : 0 < recipPhi P := by linarith
  have a : 4 * Li x / recipPhi P ≤ ε/4 * (x / Real.log x) := by
    rw [div_le_iff₀ S0]
    have xl : 0 ≤ x / Real.log x := by positivity
    have : 12 * (x / Real.log x) ≤ ε/4 * (x / Real.log x) * recipPhi P := by
      have : 48 ≤ ε * recipPhi P := by
        have := (div_le_iff₀ ep).mp (T48.trans S1); linarith
      nlinarith
    linarith
  linarith

theorem primesTo_card (x : ℕ) : (primesTo x).card = Nat.primeCounting x := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  congr 1
  ext p
  simp only [primesTo, Nat.primesLE, Nat.primesBelow, mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, pr⟩; exact ⟨by omega, pr⟩
  · rintro ⟨h, pr⟩; exact ⟨⟨pr.one_lt.le, by omega⟩, pr⟩

/-- LowCount at one `x` from Bombieri-Vinogradov at level `x^(1/4)`, main term
`π(x)/φ(q)`. -/
theorem low_at_pi {x m : ℕ} {P : Finset ℕ} {E T ε : ℝ}
    (hP : ∀ r ∈ P, r.Prime ∧ Odd r ∧ r < 2^m)
    (hQ : (2:ℝ)^(2*m) ≤ (x:ℝ)^(1/4:ℝ))
    (bv : ∑ q ∈ Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊,
        |(piAP x q 1 : ℝ) - (((Icc 1 x).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| ≤ E)
    (lx : 0 < Real.log x) (Pi3 : (((Icc 1 x).filter Nat.Prime).card : ℝ) ≤ 3 * (x / Real.log x))
    (hT : T ≤ recip P) (T48 : 48/ε ≤ T) (T1 : 1 ≤ T) (ep : 0 < ε)
    (hE : 24 * E ≤ ε/4 * (x / Real.log x)) :
    LowCount x P (recipPhi P / 2) ε := by
  have hPr : ∀ r ∈ P, r.Prime := fun r hr => (hP r hr).1
  have S1 : T ≤ recipPhi P := hT.trans (recip_le_recipPhi hPr)
  set Q := ⌊(x:ℝ)^(1/4:ℝ)⌋₊
  have lt : ∀ r ∈ P, ((r:ℕ):ℝ) < 2^m := fun r hr => by exact_mod_cast (hP r hr).2.2
  have hQ' : ∀ r ∈ P, ∀ s ∈ P, r*s ≤ Q := by
    intro r hr s hs
    apply Nat.le_floor
    have := mul_lt_mul'' (lt r hr) (lt s hs) (by positivity) (by positivity)
    push_cast
    rw [← pow_add, show m+m = 2*m by ring] at this
    linarith
  have Q1 : 1 ≤ Q := by
    apply Nat.le_floor
    have : (1:ℝ) ≤ 2^(2*m) := one_le_pow₀ (by norm_num)
    push_cast; linarith
  have hPQ : ∀ r ∈ P, r ≤ Q := fun r hr =>
    (Nat.le_mul_of_pos_right r (hPr r hr).pos).trans (hQ' r hr r hr)
  have lc := low_count (L := (((Icc 1 x).filter Nat.Prime).card : ℝ)) hPr hQ' Q1 hPQ
    (by positivity) bv (by linarith)
  unfold LowCount
  rw [primes_eq]
  have eq : ((primesTo x).filter fun p => ((divisors P p).card:ℝ) < recipPhi P / 2) =
      (primesTo x).filter fun p => W P p < recipPhi P / 2 := by
    apply filter_congr
    intro p hp
    rw [divisors_card (mem_filter.mp hp).2 (fun r hr => ⟨(hP r hr).1, (hP r hr).2.1⟩)]
  rw [eq]
  refine lc.trans ?_
  have S0 : 0 < recipPhi P := by linarith
  have a : 4 * (((Icc 1 x).filter Nat.Prime).card : ℝ) / recipPhi P ≤ ε/4 * (x / Real.log x) := by
    rw [div_le_iff₀ S0]
    have xl : 0 ≤ x / Real.log x := by positivity
    have : 12 * (x / Real.log x) ≤ ε/4 * (x / Real.log x) * recipPhi P := by
      have : 48 ≤ ε * recipPhi P := by
        have := (div_le_iff₀ ep).mp (T48.trans S1); linarith
      nlinarith
    linarith
  linarith

theorem rpow_fifth_ge {j k : ℕ} (h : 5*(k+1) ≤ j) :
    ((2^(k+1) : ℕ):ℝ) ≤ ((2:ℝ)^j)^(1/5:ℝ) := by
  rw [← Real.rpow_natCast (2:ℝ) j, ← Real.rpow_mul (by norm_num)]
  push_cast
  rw [← Real.rpow_natCast (2:ℝ) (k+1)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : ((5*(k+1) : ℕ):ℝ) ≤ j := by exact_mod_cast h
  push_cast at this ⊢
  linarith

theorem rpow_hundredth_lt {M m : ℕ} (hM : M ≤ 2^(10*m+10)) (hm : 1 ≤ m) :
    (M:ℝ)^(1/100:ℝ) < ((2^(5*m) : ℕ):ℝ) := by
  have h1 : (M:ℝ)^(1/100:ℝ) ≤ ((2:ℝ)^(10*m+10))^(1/100:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hM) (by norm_num)
  rw [← Real.rpow_natCast (2:ℝ) (10*m+10), ← Real.rpow_mul (by norm_num)] at h1
  refine h1.trans_lt ?_
  push_cast
  rw [← Real.rpow_natCast (2:ℝ) (5*m)]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have : (1:ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  linarith

set_option maxHeartbeats 1000000 in
/-- BadCount at one `x`, from the block estimates and the numerical conditions. -/
theorem bad_at {ok : Criterion} (mono : Increases ok) {C K Ksw Y₀ η ε : ℝ} {e : ℕ}
    (l51 : ∀ M s a₁ b₁ a₂ b₂ : ℕ, 2 ≤ M → 0 < a₁ → 0 < a₂ →
      (a₁:ℤ)*b₂ - a₂*b₁ ≠ 0 →
      (((Ico s (s+M)).filter fun n =>
          (a₁*n+b₁).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₁*n+b₁ ∧
          (a₂*n+b₂).Prime ∧ (M:ℝ)^(1/100:ℝ) < a₂*n+b₂).card : ℝ)
        ≤ C * M / Real.log M ^ 2 * G ((a₁:ℤ)*a₂*((a₁:ℤ)*b₂ - a₂*b₁)))
    (hK : ∀ (Y : ℝ) (m c a b z : ℕ), Y₀ ≤ Y → 0 < m → (m:ℝ) ≤ Y^(1/5:ℝ) → 0 < a →
      (z:ℝ) ≤ 2*Y →
      (∑ x ∈ ((Icc 0 ⌊2*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            1*Y ≤ a*x+b ∧ x ≠ z), G ((x:ℤ) - z))
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e ∧
      ((((Icc 0 ⌊2*Y⌋₊).filter fun x => x ≡ c [MOD m] ∧ (a*x+b).Prime ∧
            1*Y ≤ a*x+b).card : ℝ)
        ≤ K * Y / (m * Real.log Y) * G a * G m ^ e))
    (hsw : ∀ j m a : ℕ, a.Coprime (2^m) → (2:ℝ)^m ≤ Real.log ((2:ℝ)^j) ^ 3 →
      |(((Ico (2^j) (2^(j+1))).filter fun p => p.Prime ∧ p ≡ a [MOD 2^m]).card : ℝ) -
        (∫ t in (2:ℝ)^j..(2:ℝ)^(j+1), 1 / Real.log t) / (Nat.totient (2^m) : ℝ)|
      ≤ Ksw * (2:ℝ)^j / Real.log ((2:ℝ)^j) ^ 3)
    {x m k J J1 X₀ : ℕ}
    (hm : 10 ≤ m) (hlo : 2^(10*m) ≤ x) (hhi : x < 2^(10*m+10))
    (J2 : 2 ≤ J) (J1m : J1 ≤ m) (hs16 : 16*(|Ksw|+1)*(2:ℝ)^k ≤ J) (h5 : 5*(k+1) ≤ J)
    (hY : Y₀ ≤ (2:ℝ)^J)
    (badseg : ∀ X, X₀ ≤ X → X ≤ x →
      (((Icc X (2*X)).filter (· ∈ badSetFor ok x k J)).card : ℝ) ≤ η/4 * X)
    (hX0 : (X₀:ℝ) ≤ η/2 * 2^(8*m))
    (η0 : 0 < η) (ep : 0 < ε)
    (hη : 16 * (|K| * 3^e / Real.log 2) * √(108*|C|) * √η ≤ ε/16)
    (n1 : 16 * Real.log x ≤ ε * 2^m)
    (n2 : 16 * m * 2^(6*m) * Real.log x ≤ ε * x)
    (n3 : 32 * √η * m * √(|K| * 3^e / Real.log 2) * Real.log x ≤ ε * √((2:ℝ)^J))
    (hrec1 : 1 ≤ recip (auxP k J J1)) :
    BadCountFor ok x k (auxP k J J1) (recipPhi (auxP k J J1) / 2) ε := by
  set c : ℝ := |K| * 3^e / Real.log 2
  set P := auxP k J J1
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have c0 : 0 ≤ c := by positivity
  have x0 : (0:ℝ) < x := by
    have : 0 < x := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast this
  have x1 : (1:ℝ) < x := by
    have : 2 ≤ x := le_trans (by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(10*m) := Nat.pow_le_pow_right (by norm_num) (by omega)) hlo
    exact_mod_cast (show 1 < x by omega)
  have lx : 0 < Real.log x := Real.log_pos x1
  set lam := Real.log x / 2
  have lam0 : 0 < lam := by positivity
  -- Lemma 5.2 on each block
  have hβ : ∀ j ∈ Ico J J1, ((dyadicPrimes j k).card : ℝ) ≤ c*2^j/(2^(k+1)*j) ∧
      ∀ r ∈ dyadicPrimes j k, ∑ s ∈ (dyadicPrimes j k).filter (· ≠ r), G ((s:ℤ) - r) ≤
        c*2^j/(2^(k+1)*j) := by
    intro j hj
    have jJ := (mem_Ico.mp hj).1
    have b := block_l52 hK (j := j) (k := k) (by omega)
      (hY.trans (pow_le_pow_right₀ (by norm_num) jJ)) (rpow_fifth_ge (by omega))
    have e : |K| * 3^e * 2^j / (2^(k+1) * Real.log (2^j)) = c*2^j/(2^(k+1)*j) := by
      rw [Real.log_pow]; simp only [c]; field_simp
    rw [e] at b
    exact b
  have hrec : ∀ j ∈ Ico J J1, 1/(4*(2:ℝ)^k*((j:ℝ)+1)) ≤ recip (dyadicPrimes j k) := by
    intro j hj
    apply dyadicPrimes_recip hsw
    have : (J:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    linarith
  -- exceptional counts on initial segments
  have cum := cumulative (B := badSetFor ok x k J) (x := x) (X₀ := X₀) (by positivity) badseg
  -- the blocks
  have p7 : 2^(7*m)*2 ≤ 2^(8*m) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have p5 : 2^(5*m) ≤ 2^(7*m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have p7' : 2 ≤ 2^(7*m) := le_trans (by norm_num : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hblk : ∀ i < m, ∀ j ∈ Ico J J1,
      2^(i+1)*2^j ≤ x ∧ 2 ≤ x/(2^(i+1)*2^j) + 1 - 2^(5*m) ∧
      ((x/(2^(i+1)*2^j) + 1 - 2^(5*m) : ℕ):ℝ)^(1/100:ℝ) < ((2^(5*m) : ℕ):ℝ) ∧
      lam ≤ Real.log (x/(2^(i+1)*2^j) + 1 - 2^(5*m) : ℕ) ∧
      (((Icc (2^(5*m)) (x/(2^(i+1)*2^j))).filter (· ∈ badSetFor ok x k J)).card : ℝ) ≤
        η*((x/(2^(i+1)*2^j) : ℕ) + 1) := by
    intro i hi j hj
    have jm : j < m := lt_of_lt_of_le (mem_Ico.mp hj).2 J1m
    have D2 : 2^(i+1)*2^j ≤ 2^(2*m) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have D10 : 2^(i+1)*2^j * 2^(8*m) ≤ x := by
      refine le_trans ?_ hlo
      calc 2^(i+1)*2^j * 2^(8*m) ≤ 2^(2*m) * 2^(8*m) := Nat.mul_le_mul_right _ D2
        _ = 2^(10*m) := by rw [← pow_add]; ring_nf
    have Dpos : 0 < 2^(i+1)*2^j := by positivity
    have Z8 : 2^(8*m) ≤ x/(2^(i+1)*2^j) :=
      (Nat.le_div_iff_mul_le Dpos).mpr (by rw [mul_comm]; exact D10)
    have Zx : x/(2^(i+1)*2^j) ≤ x := Nat.div_le_self _ _
    set Z := x/(2^(i+1)*2^j)
    have M7 : 2^(7*m) ≤ Z + 1 - 2^(5*m) := by omega
    refine ⟨le_trans (by
        calc 2^(i+1)*2^j = 2^(i+1)*2^j * 1 := by ring
          _ ≤ 2^(i+1)*2^j * 2^(8*m) := Nat.mul_le_mul_left _ Nat.one_le_two_pow) D10,
      by omega, ?_, ?_, ?_⟩
    · have Mle : Z + 1 - 2^(5*m) ≤ 2^(10*m+10) :=
        (Nat.sub_le _ _).trans ((Nat.add_le_add_right Zx 1).trans hhi)
      exact rpow_hundredth_lt Mle (by omega)
    · have Mr : ((2:ℝ)^(7*m)) ≤ ((Z + 1 - 2^(5*m) : ℕ):ℝ) := by exact_mod_cast M7
      have lM := Real.log_le_log (by positivity) Mr
      rw [Real.log_pow] at lM
      have lxx : Real.log x < (10*m+10 : ℕ) * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_lt_log x0 (by exact_mod_cast hhi)
      have : ((10*m+10 : ℕ):ℝ) ≤ 2*((7*m : ℕ):ℝ) := by push_cast; norm_cast; omega
      simp only [lam]
      nlinarith
    · have c1 := cum Z Zx
      have sub : (Icc (2^(5*m)) Z).filter (· ∈ badSetFor ok x k J) ⊆ (Icc 1 Z).filter (· ∈ badSetFor ok x k J) := by
        intro n hn
        obtain ⟨hn, hb⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans Nat.one_le_two_pow (mem_Icc.mp hn).1,
          (mem_Icc.mp hn).2⟩, hb⟩
      have c2 : (((Icc (2^(5*m)) Z).filter (· ∈ badSetFor ok x k J)).card : ℝ) ≤
          (((Icc 1 Z).filter (· ∈ badSetFor ok x k J)).card : ℝ) := by
        exact_mod_cast card_le_card sub
      have Zr : (2:ℝ)^(8*m) ≤ Z := by exact_mod_cast Z8
      nlinarith
  have bt := bad_total (ok := ok) @mono (η := η) (c := c) (lam := lam) l51 (x := x) (k := k) (J := J) (J1 := J1)
    (n₀ := 2^(5*m)) (i₀ := m) J2 η0.le c0 lam0 (by
      have : m ≤ 2^(10*m) := le_trans (Nat.lt_two_pow_self).le
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega) hβ hrec hblk
  -- the size of P
  have Pcard : (P.card : ℝ) ≤ 2^m := by
    have sub : P ⊆ range (2^m) := by
      intro r hr
      obtain ⟨j, hj, hr⟩ := auxP_mem hr
      simp only [dyadicPrimes, mem_filter, mem_Ico] at hr
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (show j+1 ≤ m by have := (mem_Ico.mp hj).2; omega)
      exact mem_range.mpr (by omega)
    have := card_le_card sub
    simp only [card_range] at this
    exact_mod_cast this
  have JJ : (((J1 - J : ℕ)):ℝ) ≤ m := by exact_mod_cast (show J1 - J ≤ m by omega)
  have Pr : ∀ r ∈ P, r.Prime := by
    intro r hr
    obtain ⟨j, _, hr⟩ := auxP_mem hr
    simp only [dyadicPrimes, mem_filter] at hr
    exact hr.2.1
  have rφ := recip_le_recipPhi Pr
  unfold BadCountFor
  refine bt.trans ?_
  set ρ := recip P
  have xl : 0 < x / Real.log x := by positivity
  -- four terms
  have up : ∀ t : ℝ, t ≤ ε/16 * (x / Real.log x) → t ≤ ε/16 * ρ * (x / Real.log x) := by
    intro t ht
    refine ht.trans ?_
    calc ε/16 * (x / Real.log x) = ε/16 * (x / Real.log x) * 1 := by ring
      _ ≤ ε/16 * (x / Real.log x) * ρ := by gcongr
      _ = _ := by ring
  have a1 : x * ρ / 2^m ≤ ε/16 * ρ * (x / Real.log x) := by
    have h : (x:ℝ)/2^m ≤ ε/16*(x/Real.log x) := by
      rw [div_le_iff₀ (by positivity)]
      calc (x:ℝ) = x/Real.log x * Real.log x := by field_simp
        _ ≤ x/Real.log x * (ε*2^m/16) := by gcongr; linarith
        _ = _ := by ring
    calc x*ρ/2^m = ρ*(x/2^m) := by ring
      _ ≤ ρ*(ε/16*(x/Real.log x)) := by gcongr
      _ = _ := by ring
  have a2 : (m:ℝ) * ((2^(5*m) : ℕ):ℝ) * P.card ≤ ε/16 * ρ * (x / Real.log x) := by
    apply up
    have e6 : (m:ℝ) * ((2^(5*m) : ℕ):ℝ) * P.card ≤ m * 2^(6*m) := by
      push_cast
      calc (m:ℝ) * 2^(5*m) * P.card ≤ m * 2^(5*m) * 2^m := by gcongr
        _ = m * 2^(6*m) := by rw [mul_assoc, ← pow_add]; ring_nf
    refine e6.trans ?_
    have h : (m:ℝ) * 2^(6*m) ≤ ε * x / (16 * Real.log x) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have e : ε * x / (16 * Real.log x) = ε/16 * (x/Real.log x) := by ring
    linarith
  have a3 : 2*√η*x*(((J1 - J : ℕ):ℝ) * √c / √((2:ℝ)^J)) ≤ ε/16 * ρ * (x / Real.log x) := by
    have pJ : 0 < √((2:ℝ)^J) := Real.sqrt_pos.mpr (by positivity)
    have step : 2*√η*x*(((J1 - J : ℕ):ℝ) * √c / √((2:ℝ)^J)) ≤ 2*√η*x*(m * √c / √((2:ℝ)^J)) := by
      gcongr
    refine step.trans ?_
    have : 2*√η*x*(m * √c / √((2:ℝ)^J)) ≤ ε/16 * (x / Real.log x) := by
      rw [show 2*√η*x*(m * √c / √((2:ℝ)^J)) = x * (2*√η*m*√c) / √((2:ℝ)^J) by ring,
        show ε/16 * (x / Real.log x) = x * ε / (16 * Real.log x) by field_simp,
        div_le_div_iff₀ pJ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left n3 x0.le]
    exact up _ this
  have a4 : 2*√η*x*(4*c*√(108*|C|) * ρ / lam) ≤ ε/16 * ρ * (x / Real.log x) := by
    have e : 2*√η*x*(4*c*√(108*|C|) * ρ / lam) = (16 * c * √(108*|C|) * √η) * ρ * (x / Real.log x) := by
      simp only [lam]; field_simp; ring
    rw [e]
    have hρ : 0 ≤ ρ := by linarith
    gcongr
  have tot : x * ρ / 2^m + m * ((2^(5*m) : ℕ):ℝ) * P.card +
      2*√η*x*(((J1 - J : ℕ):ℝ) * √c / √((2:ℝ)^J) + 4*c*√(108*|C|) * ρ / lam) ≤
        ε/4 * ρ * (x / Real.log x) := by
    rw [mul_add]; linarith
  calc _ ≤ ε/4 * ρ * (x / Real.log x) := by simpa [P, ρ] using tot
    _ ≤ recipPhi P / 2 * (ε / 2 * (x / Real.log x)) := by
        have : ε/4 * ρ * (x / Real.log x) = recipPhi P / 2 * (ε / 2 * (x / Real.log x)) -
            (recipPhi P - ρ) / 4 * ε * (x / Real.log x) := by ring
        rw [this]
        have : 0 ≤ (recipPhi P - ρ) / 4 * ε * (x / Real.log x) := by
          have : 0 ≤ recipPhi P - ρ := by linarith
          positivity
        linarith

end Young.PrimesReview
