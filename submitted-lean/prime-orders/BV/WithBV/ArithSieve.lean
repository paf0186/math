/- Source: claude-lean-analytic, Young/Analytic/ArithSieve.lean. -/
/-
The local inequality behind the arithmetic large sieve:
`|T(β)|² ≤ (#residues of A mod p / p) ∑_{a < p} |T(a/p + β)|²`.
-/
import WithBV.Circle.VinogradovMajorArc
import Mathlib.Algebra.Order.Chebyshev
import BombieriVinogradov.Proof.LargeSieve.SmoothMajorant

open Real Complex Finset
open RHDirect.Vinogradov

namespace Young.Sieve2

noncomputable section

local notation "ee" => RHDirect.Vinogradov.e

/-- `T(β) = ∑_{n ∈ A} c n e(n β)`. -/
def T (A : Finset ℤ) (c : ℤ → ℂ) (β : ℝ) : ℂ := ∑ n ∈ A, c n * ee ((n : ℝ) * β)

theorem e_int_add (x : ℝ) (k : ℤ) : ee (x + k) = ee x := by
  rw [e_add, e_intCast, mul_one]

/-- Orthogonality on `ℤ/p`. -/
theorem sum_e_mod (p : ℕ) (hp : 1 ≤ p) (k : ℤ) :
    ∑ a ∈ range p, ee ((a : ℝ) * k / p) = if (p : ℤ) ∣ k then (p : ℂ) else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have pow : ∀ a : ℕ, ee ((a : ℝ) * k / p) = ee ((k : ℝ) / p) ^ a := by
    intro a; rw [← e_natCast_mul]; congr 1; ring
  simp_rw [pow]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    have : ee ((p : ℝ) * t / p) = 1 := by
      rw [show ((p : ℝ) * t / p) = ((t : ℤ) : ℝ) by field_simp, e_intCast]
    push_cast
    simp [this]
  · have hz : ee ((k : ℝ) / p) ^ p = 1 := by
      rw [← e_natCast_mul, show (p : ℝ) * ((k : ℝ) / p) = ((k : ℤ) : ℝ) by field_simp, e_intCast]
    have hne : ee ((k : ℝ) / p) ≠ 1 := by
      intro h1
      rw [e_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      apply h
      refine ⟨t, ?_⟩
      have : (k : ℝ) = p * t := by field_simp at ht; linarith
      exact_mod_cast this
    rw [geom_sum_eq hne, hz, sub_self, zero_div]

/-- The fibre sums `Z r = ∑_{n ∈ A, n ≡ r} c n e(n β)`. -/
def Z (A : Finset ℤ) (c : ℤ → ℂ) (p : ℕ) (β : ℝ) (r : ℤ) : ℂ :=
  ∑ n ∈ A.filter (fun n => n % (p : ℤ) = r), c n * ee ((n : ℝ) * β)

theorem T_eq_sum_Z (A : Finset ℤ) (c : ℤ → ℂ) (p : ℕ) (β : ℝ) :
    T A c β = ∑ r ∈ A.image (fun n => n % (p : ℤ)), Z A c p β r := by
  unfold T Z
  rw [sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem _ hn)]

theorem T_shift_eq (A : Finset ℤ) (c : ℤ → ℂ) {p : ℕ} (hp : 1 ≤ p) (β : ℝ) (a : ℕ) :
    T A c ((a : ℝ) / p + β) =
      ∑ r ∈ A.image (fun n => n % (p : ℤ)), ee ((a : ℝ) * r / p) * Z A c p β r := by
  unfold T Z
  rw [← sum_fiberwise_of_maps_to (g := fun n => n % (p : ℤ)) (fun n hn => mem_image_of_mem _ hn)]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hr : n % (p : ℤ) = r := (mem_filter.mp hn).2
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have : (n : ℝ) * ((a : ℝ) / p + β) = (a : ℝ) * r / p + (n : ℝ) * β + ((a * (n / p) : ℤ) : ℝ) := by
    have hd : n = n % p + p * (n / p) := by have := Int.mul_ediv_add_emod n (p : ℤ); linarith
    rw [hr] at hd
    have hd' : (n : ℝ) = r + p * ((n / p : ℤ) : ℝ) := by exact_mod_cast hd
    push_cast
    rw [hd']
    field_simp
    ring
  rw [this, e_int_add, e_add]; ring

/-- `∑_{a<p} |T(a/p + β)|² = p ∑_r |Z r|²`. -/
theorem sum_sq_T_shift (A : Finset ℤ) (c : ℤ → ℂ) {p : ℕ} (hp : 1 ≤ p) (β : ℝ) :
    ∑ a ∈ range p, ‖T A c ((a : ℝ) / p + β)‖ ^ 2 =
      p * ∑ r ∈ A.image (fun n => n % (p : ℤ)), ‖Z A c p β r‖ ^ 2 := by
  set R := A.image (fun n => n % (p : ℤ))
  have hR : ∀ r ∈ R, 0 ≤ r ∧ r < p := by
    intro r hr
    obtain ⟨n, _, rfl⟩ := mem_image.mp hr
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have sq : ∀ z : ℂ, (‖z‖ ^ 2 : ℝ) = (z * star z).re := by
    intro z; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have expand : ∀ a : ℕ, (T A c ((a : ℝ) / p + β)) * star (T A c ((a : ℝ) / p + β)) =
      ∑ r ∈ R, ∑ r' ∈ R, ee ((a : ℝ) * (r - r' : ℤ) / p) * (Z A c p β r * star (Z A c p β r')) := by
    intro a
    rw [T_shift_eq A c hp β a, star_sum, sum_mul_sum]
    refine sum_congr rfl fun r _ => sum_congr rfl fun r' _ => ?_
    rw [star_mul, e_star, show ee ((a : ℝ) * ((r - r' : ℤ) : ℝ) / p) =
      ee ((a : ℝ) * r / p) * ee (-((a : ℝ) * r' / p)) by rw [← e_add]; congr 1; push_cast; ring]
    ring
  have total : ∑ a ∈ range p, (T A c ((a : ℝ) / p + β)) * star (T A c ((a : ℝ) / p + β)) =
      (p : ℂ) * ∑ r ∈ R, Z A c p β r * star (Z A c p β r) := by
    simp_rw [expand]
    rw [sum_comm]
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [sum_comm]
    simp_rw [← sum_mul, sum_e_mod p hp]
    rw [sum_eq_single r]
    · simp
    · intro r' hr' hne
      rw [if_neg]; · simp
      intro hd
      obtain ⟨a1, a2⟩ := hR r hr
      obtain ⟨b1, b2⟩ := hR r' hr'
      obtain ⟨t, ht⟩ := hd
      have : t = 0 := by nlinarith
      subst this; omega
    · intro h; exact absurd hr h
  have := congrArg Complex.re total
  rw [Complex.re_sum] at this
  simp_rw [sq]
  rw [this, show ((p : ℂ)) = ((p : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.re_sum]

theorem norm_sum_sq_le_card (R : Finset ℤ) (z : ℤ → ℂ) :
    ‖∑ r ∈ R, z r‖ ^ 2 ≤ R.card * ∑ r ∈ R, ‖z r‖ ^ 2 := by
  calc ‖∑ r ∈ R, z r‖ ^ 2 ≤ (∑ r ∈ R, ‖z r‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := sq_sum_le_card_mul_sum_sq

/-- The local inequality: `p |T(β)|² ≤ #(A mod p) · ∑_{a<p} |T(a/p + β)|²`. -/
theorem local_ineq (A : Finset ℤ) (c : ℤ → ℂ) {p : ℕ} (hp : 1 ≤ p) (β : ℝ) :
    p * ‖T A c β‖ ^ 2 ≤
      ((A.image fun n => n % (p : ℤ)).card : ℝ) * ∑ a ∈ range p, ‖T A c ((a : ℝ) / p + β)‖ ^ 2 := by
  rw [sum_sq_T_shift A c hp β, T_eq_sum_Z A c p β]
  have := norm_sum_sq_le_card (A.image fun n => n % (p : ℤ)) (Z A c p β)
  have p0 : (0 : ℝ) ≤ p := by positivity
  calc (p : ℝ) * ‖∑ r ∈ A.image (fun n => n % (p : ℤ)), Z A c p β r‖ ^ 2
      ≤ p * (((A.image fun n => n % (p : ℤ)).card : ℝ) *
          ∑ r ∈ A.image (fun n => n % (p : ℤ)), ‖Z A c p β r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this p0
    _ = _ := by ring

/-- Montgomery's lemma at one modulus: if `A` meets at most `p - ω` classes mod `p`,
then `ω/(p - ω) |T(β)|² ≤ ∑_{0<a<p} |T(a/p + β)|²`. -/
theorem montgomery_one (A : Finset ℤ) (c : ℤ → ℂ) {p ω : ℕ} (hp : 1 ≤ p) (hω : ω < p)
    (hR : (A.image fun n => n % (p : ℤ)).card ≤ p - ω) (β : ℝ) :
    (ω : ℝ) / (p - ω) * ‖T A c β‖ ^ 2 ≤
      ∑ a ∈ (range p).erase 0, ‖T A c ((a : ℝ) / p + β)‖ ^ 2 := by
  have loc := local_ineq A c hp β
  have split := add_sum_erase (range p) (fun a : ℕ => ‖T A c ((a : ℝ) / p + β)‖ ^ 2)
    (mem_range.mpr (by omega : 0 < p))
  simp only [Nat.cast_zero, zero_div, zero_add] at split
  rw [← split] at loc
  have pw : (0 : ℝ) < (p : ℝ) - ω := by
    have : (ω : ℝ) < p := by exact_mod_cast hω
    linarith
  have hR' : ((A.image fun n => n % (p : ℤ)).card : ℝ) ≤ (p : ℝ) - ω := by
    have := Nat.cast_le (α := ℝ) |>.mpr hR
    rwa [Nat.cast_sub hω.le] at this
  have t0 : 0 ≤ ‖T A c β‖ ^ 2 := by positivity
  have r0 : 0 ≤ ∑ a ∈ (range p).erase 0, ‖T A c ((a : ℝ) / p + β)‖ ^ 2 :=
    sum_nonneg fun _ _ => by positivity
  have key : (p : ℝ) * ‖T A c β‖ ^ 2 ≤ ((p : ℝ) - ω) *
      (‖T A c β‖ ^ 2 + ∑ a ∈ (range p).erase 0, ‖T A c ((a : ℝ) / p + β)‖ ^ 2) :=
    le_trans loc (mul_le_mul_of_nonneg_right hR' (add_nonneg t0 r0))
  rw [div_mul_eq_mul_div, div_le_iff₀ pw]
  have : (p : ℝ) * ‖T A c β‖ ^ 2 = ((p : ℝ) - ω) * ‖T A c β‖ ^ 2 + (ω : ℝ) * ‖T A c β‖ ^ 2 := by ring
  rw [this, mul_add] at key
  linarith

/-- Reindexing reduced fractions modulo `mn` by pairs, for a 1-periodic function. -/
theorem crt_sum {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (cop : Nat.Coprime m n) (f : ℝ → ℝ)
    (per : ∀ x : ℝ, ∀ k : ℕ, f (x + k) = f x) :
    ∑ a ∈ (range (m * n)).filter (fun a => Nat.Coprime a (m * n)), f ((a : ℝ) / (m * n : ℕ)) =
      ∑ a1 ∈ (range m).filter (fun a => Nat.Coprime a m),
        ∑ a2 ∈ (range n).filter (fun a => Nat.Coprime a n), f ((a1 : ℝ) / m + (a2 : ℝ) / n) := by
  set P := ((range m).filter (fun a => Nat.Coprime a m)) ×ˢ ((range n).filter (fun a => Nat.Coprime a n))
  set g : ℕ × ℕ → ℕ := fun z => (z.1 * n + z.2 * m) % (m * n)
  have mn0 : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  have val : ∀ z ∈ P, f ((g z : ℝ) / (m * n : ℕ)) = f ((z.1 : ℝ) / m + (z.2 : ℝ) / n) := by
    intro z _
    have hd := Nat.mod_add_div (z.1 * n + z.2 * m) (m * n)
    have : (z.1 : ℝ) / m + (z.2 : ℝ) / n =
        (g z : ℝ) / (m * n : ℕ) + (((z.1 * n + z.2 * m) / (m * n) : ℕ) : ℝ) := by
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hd' : ((z.1 * n + z.2 * m : ℕ) : ℝ) =
          (g z : ℝ) + (m * n : ℕ) * (((z.1 * n + z.2 * m) / (m * n) : ℕ) : ℝ) := by
        exact_mod_cast hd.symm
      push_cast at hd' ⊢
      field_simp
      linarith
    rw [this, per]
  have inj : ∀ z ∈ P, ∀ w ∈ P, g z = g w → z = w := by
    intro z hz w hw h
    simp only [P, mem_product, mem_filter, mem_range] at hz hw
    have hmod_m : (z.1 * n) % m = (w.1 * n) % m := by
      have := congrArg (· % m) h
      simp only [g, Nat.mod_mod_of_dvd _ (dvd_mul_right m n), Nat.add_mul_mod_self_right] at this
      exact this
    have hmod_n : (z.2 * m) % n = (w.2 * m) % n := by
      have := congrArg (· % n) h
      simp only [g, Nat.mod_mod_of_dvd _ (dvd_mul_left n m), Nat.mul_comm z.1 n,
        Nat.mul_comm w.1 n, Nat.mul_add_mod] at this
      exact this
    have c1 : z.1 ≡ w.1 [MOD m] := Nat.ModEq.cancel_right_of_coprime cop hmod_m
    have c2 : z.2 ≡ w.2 [MOD n] := Nat.ModEq.cancel_right_of_coprime cop.symm hmod_n
    have e1 : z.1 = w.1 := by
      have := c1; unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hz.1.1, Nat.mod_eq_of_lt hw.1.1] at this
    have e2 : z.2 = w.2 := by
      have := c2; unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hz.2.1, Nat.mod_eq_of_lt hw.2.1] at this
    exact Prod.ext e1 e2
  have sub : P.image g ⊆ (range (m * n)).filter (fun a => Nat.Coprime a (m * n)) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    simp only [P, mem_product, mem_filter, mem_range] at hz
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ mn0), ?_⟩
    simp only [g]
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime]
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_mul_right_left]
      exact Nat.coprime_mul_iff_left.mpr ⟨hz.1.2, cop.symm⟩
    · rw [add_comm, Nat.coprime_add_mul_right_left]
      exact Nat.coprime_mul_iff_left.mpr ⟨hz.2.2, cop⟩
  have tot : ∀ k : ℕ, ((range k).filter (fun a => Nat.Coprime a k)).card = k.totient := by
    intro k; rw [Nat.totient]; congr 1; ext a; simp [Nat.coprime_comm]
  have card_eq : ((range (m * n)).filter (fun a => Nat.Coprime a (m * n))).card ≤ (P.image g).card := by
    rw [card_image_of_injOn inj, card_product, tot, tot, tot, Nat.totient_mul cop]
  have hT : P.image g = (range (m * n)).filter (fun a => Nat.Coprime a (m * n)) :=
    eq_of_subset_of_card_le sub card_eq
  rw [← hT, sum_image inj, sum_congr rfl val, sum_product]

/-- `h(q) = ∏_{p ∣ q} ω(p)/(p - ω(p))`. -/
def hfac (ω : ℕ → ℕ) (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, (ω p : ℝ) / ((p : ℝ) - ω p)

theorem T_periodic (A : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) (k : ℕ) : T A c (x + k) = T A c x := by
  unfold T
  refine sum_congr rfl fun n _ => ?_
  rw [show (n : ℝ) * (x + k) = (n : ℝ) * x + ((n * k : ℤ) : ℝ) by push_cast; ring, e_int_add]

set_option maxHeartbeats 600000 in
/-- Montgomery's inequality for squarefree `q`. -/
theorem montgomery (A : Finset ℤ) (c : ℤ → ℂ) (ω : ℕ → ℕ) :
    ∀ q : ℕ, Squarefree q →
      (∀ p ∈ q.primeFactors, ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p) →
      ∀ β : ℝ, hfac ω q * ‖T A c β‖ ^ 2 ≤
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q + β)‖ ^ 2 := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro sq hyp β
  rcases Nat.lt_or_ge q 2 with hq | hq
  · interval_cases q
    · exact absurd sq (by simp)
    · simp [hfac]
  obtain ⟨p, pp, pq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  obtain ⟨q', rfl⟩ := pq
  have q'0 : q' ≠ 0 := by rintro rfl; simp at hq
  have npq : ¬ p ∣ q' := by
    intro h
    have := sq p (by obtain ⟨t, rfl⟩ := h; exact ⟨t, by ring⟩)
    exact pp.not_isUnit (Nat.isUnit_iff.mpr (Nat.isUnit_iff.mp this))
  have cop : Nat.Coprime p q' := (Nat.Prime.coprime_iff_not_dvd pp).mpr npq
  have sq' : Squarefree q' := Squarefree.of_mul_right sq
  have lt : q' < p * q' := by
    have := pp.two_le; nlinarith [Nat.pos_of_ne_zero q'0]
  have hyp' : ∀ r ∈ q'.primeFactors, ω r < r ∧ (A.image fun n => n % (r : ℤ)).card ≤ r - ω r :=
    fun r hr => hyp r (Nat.primeFactors_mono (dvd_mul_left q' p) (by positivity) hr)
  obtain ⟨hωp, hRp⟩ := hyp p (Nat.mem_primeFactors.mpr ⟨pp, dvd_mul_right p q', by positivity⟩)
  have hfac_mul : hfac ω (p * q') = (ω p : ℝ) / ((p : ℝ) - ω p) * hfac ω q' := by
    unfold hfac
    rw [Nat.primeFactors_mul pp.ne_zero q'0, pp.primeFactors, singleton_union,
      prod_insert (fun h => npq (Nat.dvd_of_mem_primeFactors h))]
  have pw : 0 ≤ (ω p : ℝ) / ((p : ℝ) - ω p) := by
    have : (ω p : ℝ) < p := by exact_mod_cast hωp
    exact div_nonneg (by positivity) (by linarith)
  -- reindex
  have reidx := crt_sum (m := p) (n := q') pp.one_lt.le (Nat.one_le_iff_ne_zero.mpr q'0) cop
    (fun x => ‖T A c (x + β)‖ ^ 2) (fun x k => by
      rw [show x + k + β = x + β + k by ring, T_periodic])
  rw [reidx, sum_comm]
  have erase : (range p).filter (fun a => Nat.Coprime a p) = (range p).erase 0 := by
    ext a
    simp only [mem_filter, mem_range, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h1⟩
      rintro rfl
      exact pp.one_lt.ne' (Nat.coprime_zero_left _ |>.mp h2)
    · rintro ⟨h1, h2⟩
      exact ⟨h2, (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd pp).mpr
        (fun h => h1 (Nat.eq_zero_of_dvd_of_lt h h2))))⟩
  rw [erase]
  calc hfac ω (p * q') * ‖T A c β‖ ^ 2
      = (ω p : ℝ) / ((p : ℝ) - ω p) * (hfac ω q' * ‖T A c β‖ ^ 2) := by rw [hfac_mul]; ring
    _ ≤ (ω p : ℝ) / ((p : ℝ) - ω p) *
        ∑ a2 ∈ (range q').filter (fun a => Nat.Coprime a q'), ‖T A c ((a2 : ℝ) / q' + β)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (ih q' lt sq' hyp' β) pw
    _ = ∑ a2 ∈ (range q').filter (fun a => Nat.Coprime a q'),
          (ω p : ℝ) / ((p : ℝ) - ω p) * ‖T A c ((a2 : ℝ) / q' + β)‖ ^ 2 := by rw [mul_sum]
    _ ≤ ∑ a2 ∈ (range q').filter (fun a => Nat.Coprime a q'),
          ∑ a1 ∈ (range p).erase 0, ‖T A c ((a1 : ℝ) / p + (a2 : ℝ) / q' + β)‖ ^ 2 := by
      refine Finset.sum_le_sum fun a2 _ => ?_
      simpa only [add_assoc] using
        montgomery_one A c pp.one_lt.le hωp hRp ((a2 : ℝ) / q' + β)

theorem additivePhase_eq (x : ℝ) : BombieriVinogradov.LargeSieve.additivePhase x = ee x := by
  unfold BombieriVinogradov.LargeSieve.additivePhase RHDirect.Vinogradov.e
  simp [circleMap]

/-- Sums over units of `ZMod q` as sums over reduced residues. -/
theorem sum_units_eq {q : ℕ} (hq : 1 ≤ q) (g : ℕ → ℝ) :
    (letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _; ∑ u : (ZMod q)ˣ, g (u : ZMod q).val) =
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), g a := by
  haveI : NeZero q := ⟨by omega⟩
  letI : Fintype (ZMod q)ˣ := Fintype.ofFinite _
  refine sum_nbij' (fun u => (u : ZMod q).val) (fun a => if h : Nat.Coprime a q then ZMod.unitOfCoprime a h else 1)
    ?_ ?_ ?_ ?_ ?_
  · intro u _
    simp only [mem_coe, mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  · intro a _; simp
  · intro u _
    rw [dif_pos (ZMod.val_coe_unit_coprime u)]
    ext; simp
  · intro a ha
    simp only [mem_coe, mem_filter, mem_range] at ha
    simp only [dif_pos ha.2, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt ha.1]
  · intro u _; rfl

/-- The additive large sieve over reduced fractions, for a set of integers in `(M, M+N]`. -/
theorem additive_bridge (A : Finset ℤ) (M : ℤ) {N Q : ℕ} (hA : ∀ n ∈ A, M < n ∧ n ≤ M + N)
    (hQ : 0 < Q) (hN : 0 < N) (c : ℤ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ A, ‖c n‖ ^ 2 := by
  set a' : ℕ → ℂ := fun k => if (M + 1 + k : ℤ) ∈ A then c (M + 1 + k) else 0
  have shift : ∀ x : ℝ, T A c x = ee (((M + 1 : ℤ) : ℝ) * x) * ∑ k ∈ range N, a' k * ee ((k : ℝ) * x) := by
    intro x
    unfold T
    rw [mul_sum]
    symm
    rw [← sum_filter_add_sum_filter_not (range N) (fun k : ℕ => (M + 1 + k : ℤ) ∈ A)]
    rw [sum_eq_zero (s := (range N).filter fun k : ℕ => ¬ (M + 1 + k : ℤ) ∈ A)
      (fun k hk => by simp [a', (mem_filter.mp hk).2]), add_zero]
    refine sum_nbij' (fun k => M + 1 + k) (fun n => (n - M - 1).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter] at hk ⊢; exact hk.2
    · intro n hn
      obtain ⟨h1, h2⟩ := hA n hn
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [show M + 1 + ((n - M - 1).toNat : ℤ) = n by omega]; exact hn
    · intro k _; show (M + 1 + (k : ℤ) - M - 1).toNat = k; omega
    · intro n hn; have := (hA n hn).1; show M + 1 + ((n - M - 1).toNat : ℤ) = n; omega
    · intro k hk
      simp only [mem_coe, mem_filter] at hk
      simp only [a', if_pos hk.2]
      rw [mul_left_comm, ← e_add]
      congr 2; push_cast; ring
  have mass : ∑ n ∈ A, ‖c n‖ ^ 2 = ∑ k ∈ range N, ‖a' k‖ ^ 2 := by
    rw [← sum_filter_add_sum_filter_not (range N) (fun k : ℕ => (M + 1 + k : ℤ) ∈ A)]
    rw [sum_eq_zero (s := (range N).filter fun k : ℕ => ¬ (M + 1 + k : ℤ) ∈ A)
      (fun k hk => by simp [a', (mem_filter.mp hk).2]), add_zero]
    symm
    refine sum_nbij' (fun k => M + 1 + k) (fun n => (n - M - 1).toNat) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_coe, mem_filter] at hk ⊢; exact hk.2
    · intro n hn
      obtain ⟨h1, h2⟩ := hA n hn
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [show M + 1 + ((n - M - 1).toNat : ℤ) = n by omega]; exact hn
    · intro k _; show (M + 1 + (k : ℤ) - M - 1).toNat = k; omega
    · intro n hn; have := (hA n hn).1; show M + 1 + ((n - M - 1).toNat : ℤ) = n; omega
    · intro k hk
      simp only [mem_coe, mem_filter] at hk
      simp only [a', if_pos hk.2]
  have ls := BombieriVinogradov.LargeSieve.additiveLargeSieve hQ hN a'
  rw [← mass] at ls
  refine le_trans (le_of_eq ?_) ls
  rw [BombieriVinogradov.LargeSieve.fareyIndices, sum_sigma, ← sum_attach (Icc 1 Q)]
  refine sum_congr rfl fun q _ => ?_
  have hq : 1 ≤ q.1 := (mem_Icc.mp q.2).1
  rw [← sum_units_eq hq (fun a => ‖T A c ((a : ℝ) / q.1)‖ ^ 2)]
  refine sum_congr rfl fun u _ => ?_
  rw [shift, norm_mul, norm_e, one_mul]
  unfold BombieriVinogradov.LargeSieve.fareyAdditiveSample
  congr 2
  refine sum_congr rfl fun k _ => ?_
  rw [additivePhase_eq]
  congr 2
  simp [BombieriVinogradov.LargeSieve.fareyValue, BombieriVinogradov.LargeSieve.unitFraction]

/-- The arithmetic large sieve (constant 36 from the additive large sieve):
if `A ⊆ (M, M+N]` meets at most `p - ω(p)` classes modulo each prime `p ≤ Q`, then
`|A| · ∑_{q ≤ Q squarefree} ∏_{p ∣ q} ω(p)/(p - ω(p)) ≤ 36 (N + Q²)`. -/
theorem arith_large_sieve (A : Finset ℤ) (M : ℤ) {N Q : ℕ} (hA : ∀ n ∈ A, M < n ∧ n ≤ M + N)
    (hQ : 0 < Q) (hN : 0 < N) (ω : ℕ → ℕ)
    (hω : ∀ p : ℕ, p.Prime → p ≤ Q →
      ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p) :
    (A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  set c : ℤ → ℂ := fun _ => 1
  have T0 : ‖T A c 0‖ ^ 2 = (A.card : ℝ) ^ 2 := by
    simp [T, c]
  have each : ∀ q ∈ (Icc 1 Q).filter Squarefree,
      hfac ω q * (A.card : ℝ) ^ 2 ≤
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 := by
    intro q hq
    obtain ⟨hq1, sq⟩ := mem_filter.mp hq
    have hyp : ∀ p ∈ q.primeFactors, ω p < p ∧ (A.image fun n => n % (p : ℤ)).card ≤ p - ω p := by
      intro p hp
      have := Nat.mem_primeFactors.mp hp
      exact hω p this.1 ((Nat.le_of_dvd (by have := (mem_Icc.mp hq1).1; omega) this.2.1).trans
        (mem_Icc.mp hq1).2)
    have := montgomery A c ω q sq hyp 0
    rw [T0] at this
    simpa using this
  have bridge := additive_bridge A M hA hQ hN c
  have mass : ∑ n ∈ A, ‖c n‖ ^ 2 = (A.card : ℝ) := by simp [c]
  rw [mass] at bridge
  have total : (A.card : ℝ) ^ 2 * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) * (A.card : ℝ) := by
    calc (A.card : ℝ) ^ 2 * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q
        = ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q * (A.card : ℝ) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
      _ ≤ ∑ q ∈ (Icc 1 Q).filter Squarefree,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 :=
          sum_le_sum each
      _ ≤ ∑ q ∈ Icc 1 Q,
            ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖T A c ((a : ℝ) / q)‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
      _ ≤ _ := bridge
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp; positivity
  · have cpos : (0 : ℝ) < A.card := by exact_mod_cast hpos
    have : (A.card : ℝ) * ((A.card : ℝ) * ∑ q ∈ (Icc 1 Q).filter Squarefree, hfac ω q) ≤
        (A.card : ℝ) * (36 * ((N : ℝ) + (Q : ℝ) ^ 2)) := by
      nlinarith [total]
    exact le_of_mul_le_mul_left this cpos

end

end Young.Sieve2
