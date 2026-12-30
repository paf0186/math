import Young.Construction
import Young.Cutoff

open Finset
namespace Young.Explicit

/-- Numerical inputs from the prime and sieve estimates at a single scale.
The finite set T holds distinct triples, not distinct output orders. -/
def PrimeData (y : ℝ) (k p : ℕ) : Prop :=
    ∃ (l : ℕ) (T : Finset Triple) (A : ℝ), k ≤ l ∧ 0 < A ∧
      2.15*A ≤ T.card ∧
      ((T.card : ℝ) + (collisions T).card) * (y/(1088*p)) ≤ 34000000*A^2 ∧
      ∀ t ∈ T, t.Valid (2^l) ∧ 5*y/17 ≤ 64*((p*t.value:ℕ):ℝ) ∧
        64*((p*t.value:ℕ):ℝ) ≤ y ∧ t.width*2^k ≤ 8*p

def AtPrime (y : ℝ) (k p : ℕ) : Prop :=
  p.Prime ∧ Odd p ∧ p ≤ ⌊y⌋₊ ∧ 2*2^k ∣ p-1 ∧ PrimeData y k p

def ScaleEstimates (y : ℝ) : Prop :=
  ∃ (k : ℕ) (P : Finset ℕ), WidthsThrough ⌊y⌋₊ k ∧ 10^26 ≤ recip P ∧
    (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y ∧ ∀ p ∈ P, AtPrime y k p

theorem orders_of_predecessor {y : ℝ} {k p : ℕ} (widths : WidthsThrough ⌊y⌋₊ k)
    (prime : p.Prime) (odd : Odd p) (pred : H (p-1)) (h : PrimeData y k p) :
    ∃ V : Finset ℕ, mainTerm*y*(1/(p:ℝ)) ≤ V.card ∧
      ∀ m ∈ V, p ∣ m ∧ Good y m := by
  obtain ⟨l,T,A,kl,ap,lo,hi,ok⟩ := h
  have pp := prime.pos
  have hh := eightPrime prime odd pred
  have size : 0 < T.card := by exact_mod_cast (show (0:ℝ) < T.card by linarith)
  refine ⟨(T.image Triple.value).image (p * ·),?_,?_⟩
  · rw [card_image_of_injective _ (fun _ _ e => Nat.eq_of_mul_eq_mul_left pp e)]
    apply distinctValues (Δ := 2^l) (fun t ht => (ok t ht).1) size
    have scale : mainTerm*y*(1/(p:ℝ))*((T.card:ℝ) + (collisions T).card) =
        (2.15^2/34000000)*(((T.card:ℝ) + (collisions T).card)*(y/(1088*p))) := by
      unfold mainTerm; ring
    rw [scale]
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2.15^2/34000000)).trans
      (by linarith only [pow_le_pow_left₀ (by positivity) lo 2])
  · intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨v,low,up,fit⟩ := ok t ht
    refine ⟨dvd_mul_right _ _,odd.mul v.odd,?_,low,up⟩
    have bound : 64*(p*t.value) ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast up)
    have le := Nat.le_mul_of_pos_left t.value pp
    have pos := v.odd.pos
    have side : 0 < t.side := by
      have hL := Nat.le_mul_of_pos_left t.L v.pq.pos
      have hv := v.ov.pos
      unfold Triple.side Triple.value
      unfold Triple.L at *
      omega
    have ha := widths.hadamard side (by have := v.sideEq; omega)
      ((Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 2 kl)).trans v.residue)
    obtain ⟨j,hj,wd⟩ := widths (4*t.value) (by omega) (by omega)
    rw [show 2*(4*t.value) = 8*t.value by ring] at wd
    exact order64 (pairConstruction t _ v ha) wd (gcd_width v.widthVal)
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans fit) hh

theorem atPrimeOrders {y : ℝ} {k p : ℕ} (widths : WidthsThrough ⌊y⌋₊ k)
    (h : AtPrime y k p) :
    ∃ V : Finset ℕ, mainTerm*y*(1/(p:ℝ)) ≤ V.card ∧
      ∀ m ∈ V, p ∣ m ∧ Good y m := by
  obtain ⟨prime,odd,px,pdiv,data⟩ := h
  have hp := prime.two_le
  exact orders_of_predecessor widths prime odd
    (widths.hadamard (v := p-1) (by omega) (by omega) pdiv) data

theorem scaleEvidenceFor {D y : ℝ} {k : ℕ} {P : Finset ℕ} (widths : WidthsThrough ⌊y⌋₊ k)
    (large : D^2 ≤ recip P) (size : (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y)
    (good : ∀ p ∈ P, p.Prime ∧ Odd p ∧ H (p-1) ∧ PrimeData y k p) : EvidenceAt D y := by
  classical
  choose! V count valid using fun p hp => orders_of_predecessor widths (good p hp).1
    (good p hp).2.1 (good p hp).2.2.1 (good p hp).2.2.2
  let A (m : ℕ) : ℝ := ∑ p ∈ P, if m ∈ V p then 1 else 0
  refine evidence_of_primes_at (fun p hp => (good p hp).1) large size A ?_ ?_
  · unfold A recip
    rw [sum_comm, mul_sum]
    apply sum_le_sum
    intro p hp
    have sub : V p ⊆ Icc 1 ⌊y/64⌋₊ := by
      intro m hm
      have h := (valid p hp m hm).2
      exact mem_Icc.mpr ⟨h.1.pos, Nat.le_floor (by linarith [h.2.2.2])⟩
    rw [sum_boole, show (Icc 1 ⌊y/64⌋₊).filter (· ∈ V p) = V p by
      ext m; simp only [mem_filter, and_iff_right_iff_imp]; exact fun h => sub h]
    exact count p hp
  · intro m _
    constructor
    · apply sum_le_sum
      intro p hp
      by_cases h : m ∈ V p
      · simp [h,(valid p hp m h).1]
      · simp [h]; split <;> norm_num
    · intro pos
      by_contra no
      have hz : A m = 0 := sum_eq_zero fun p hp => if_neg fun h => no (valid p hp m h).2
      exact pos.ne' hz

theorem scaleEvidenceAt {y : ℝ} {k : ℕ} {P : Finset ℕ} (widths : WidthsThrough ⌊y⌋₊ k)
    (large : 10^26 ≤ recip P) (size : (⌊y/64⌋₊:ℝ) + 2*P.card ≤ y)
    (good : ∀ p ∈ P, p.Prime ∧ Odd p ∧ H (p-1) ∧ PrimeData y k p) : Evidence y := by
  obtain ⟨S,A,W,hS,rest⟩ := scaleEvidenceFor (D := 10^13) widths
    (by norm_num at large ⊢; exact large) size good
  exact ⟨S,A,W,by norm_num at hS ⊢; exact hS,rest⟩

theorem scaleEvidence {y : ℝ} (est : ScaleEstimates y) : Evidence y := by
  obtain ⟨k,P,widths,large,size,good⟩ := est
  apply scaleEvidenceAt widths large size
  intro p hp
  obtain ⟨prime,odd,px,pdiv,data⟩ := good p hp
  have pp := prime.two_le
  exact ⟨prime,odd,widths.hadamard (by omega) (by omega) pdiv,data⟩

theorem cutoff_pos_of_estimates (x : ℝ) (hx : 0 < x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → ScaleEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  cutoff_pos x hx fun y lo hi => scaleEvidence (est y lo hi)

theorem cutoff_of_estimates (x : ℝ) (hx : (E 8 : ℝ) ≤ x)
    (est : ∀ y : ℝ, x/2000 ≤ y → y ≤ x → ScaleEstimates y) :
    x/3264000000 < (orders ⌊x⌋₊).card :=
  cutoff x hx fun y lo hi => scaleEvidence (est y lo hi)

end Young.Explicit
