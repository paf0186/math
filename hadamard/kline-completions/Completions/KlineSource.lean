import Completions.GapSource
import Completions.Orders
import PartialHad.Tensor

namespace Completions

open Filter Matrix PartialHad
open ButsonTowers.ShortIntervalBound

noncomputable def commonExponent (C n : ℕ) : ℕ := C * 3 ^ logStar (n : ℝ)
noncomputable def commonWidth (C n : ℕ) : ℕ := 2 ^ commonExponent C n

/-- Kolpakov 2612.00445v3, equation (2), with a common exact width
for all positive lengths through the cutoff. -/
theorem common_packets :
    ∃ C : ℕ, 3 ≤ C ∧
      ∀ n a : ℕ, 0 < a → a ≤ n → PacketAt (commonExponent C n) a := by
  open ButsonTowers.ShortIntervalLengths in
  obtain ⟨C, hC⟩ := packet_widths_from_smooth packetAt_product packetAt_insert
    (threeSmooth_of_primeSmooth (primeSmooth_of_logSmooth Young.threeLogSmooth))
  refine ⟨C + 3, by omega, ?_⟩
  intro n a ha han
  obtain ⟨i, q, hq, he⟩ := Nat.exists_eq_two_pow_mul_odd ha.ne'
  have hqn : q ≤ n := by
    rw [he] at han
    exact (by simpa using Nat.mul_le_mul_right q (Nat.one_le_two_pow (n := i)) :
      q ≤ 2 ^ i * q).trans han
  obtain ⟨e, hec, hpacket⟩ := hC (n : ℝ) (by positivity) q
    (by simpa using hqn.trans (Nat.le_succ n)) hq
  have hw : 1 ≤ commonExponent (C + 3) n := by
    unfold commonExponent
    have : 0 < (3 : ℕ) ^ logStar (n : ℝ) := by positivity
    nlinarith
  have hqe : PacketAt (commonExponent (C + 3) n) q :=
    packetAt_widen (hec.trans (Nat.mul_le_mul_right _ (by omega))) hpacket
  rw [he]
  clear he
  induction i with
  | zero => simpa using hqe
  | succ i ih =>
    have formal := packetAt_product (packetAt_widen hw packetAt_unit) ih
    simpa [pow_succ, Nat.mul_comm (2 ^ i) 2, Nat.mul_assoc] using formal

/-- Kolpakov 2612.00445v3, Lemma 5, on the common width in equation (2). -/
theorem hadamard_of_common_width {C n a : ℕ}
    (hpacket : ∀ a : ℕ, 0 < a → a ≤ n → PacketAt (commonExponent C n) a)
    (ha : 0 < a) (han : a ≤ n) (hd : commonWidth C n ∣ a) : Young.H a := by
  obtain ⟨q, rfl⟩ := hd
  have hW : 1 ≤ commonWidth C n := Nat.one_le_two_pow
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hqn : q ≤ n := (by simpa using Nat.mul_le_mul_right q hW :
    q ≤ commonWidth C n * q).trans han
  exact real_hadamard_of_rational (packetAt_order (hpacket q hq hqn))

noncomputable def firstPrimeScale (n : ℕ) (ε : ℝ) : ℝ :=
  (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n ^ (-ε)

noncomputable def centerWidth (w t : ℕ) : ℝ := (w : ℝ) / ((t : ℝ) + 2)
noncomputable def widthWindow (w t : ℕ) : ℝ := (w : ℝ) / (t : ℝ) ^ 2

noncomputable def listPower (W n : ℕ) : ℕ :=
  2 ^ ⌈Real.sqrt ((W : ℝ) * Real.log (Real.log n))⌉₊

/-- The finite two-block data supplied by Kline 2612.07897v1, Sections
4 and 5. The block count is recorded in Kline 2612.07927v1, Section 2. -/
structure KlineArray (w t s₀ s₁ K : ℕ) where
  h : ℕ
  B : Blocks h t s₀ s₁
  count : ∃ q : ℕ, h = 2 * q * K
  width : w = t * h + (s₀ + s₁)
  lambda₀ : 4 * B.mu + (t : ℤ) * s₀ = w
  lambda₁ : 4 * B.nu + (t : ℤ) * s₁ = w
  nonsingular : B.S.det ≠ 0
  comm₀ :
    B.S * (1 : Matrix (Fin h) (Fin h) ℤ).kronecker (vecMulVec B.v B.v) =
      (1 : Matrix (Fin h) (Fin h) ℤ).kronecker (vecMulVec B.v B.v) * B.S
  comm₁ :
    B.S * (1 : Matrix (Fin h) (Fin h) ℤ).kronecker (vecMulVec B.v' B.v') =
      (1 : Matrix (Fin h) (Fin h) ℤ).kronecker (vecMulVec B.v' B.v') * B.S

  /-- The column Gram formula in Kline 2612.07927v1, Section 2. -/
  columnGram :
    B.S.transpose * B.S = (w : Int) • (1 : Matrix (Core h t) (Core h t) Int) -
      (1 : Matrix (Fin h) (Fin h) Int).kronecker
        ((s₀ : Int) • vecMulVec B.v B.v + (s₁ : Int) • vecMulVec B.v' B.v')

/-- The first and second prime and the free second-width coset in Kline
2612.07897v1, Sections 3 and 4, for the small power of two branch.
The bound on the step uses the source's eventual 4 t K = o(Delta). -/
structure KlineWidths (n w W : ℕ) (ε : ℝ) where
  P : ℕ
  p : ℕ
  primeP : P.Prime
  primep : p.Prime
  residueP : P % 4 = 1
  residuep : p % 4 = 3
  firstRange :
    (firstPrimeScale n ε ≤ (P : ℝ) ∧ (P : ℝ) ≤ (11 / 10) * firstPrimeScale n ε) ∨
      ((19 / 10) * firstPrimeScale n ε ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2 * firstPrimeScale n ε)
  secondRange :
    centerWidth w (4 * P) < (p : ℝ) ∧
      (p : ℝ) ≤ centerWidth w (4 * P) + widthWindow w (4 * P) / 8
  firstWidth : (p : ℝ) + 1 ≤ centerWidth w (4 * P) + widthWindow w (4 * P) / 4
  residue : ℕ
  spacing : ((4 * (4 * P) * listPower W n ^ 2 : ℕ) : ℝ) ≤ widthWindow w (4 * P) / 8
  arrays :
    ∀ s₁ : ℕ, centerWidth w (4 * P) ≤ (s₁ : ℝ) →
      (s₁ : ℝ) ≤ centerWidth w (4 * P) + widthWindow w (4 * P) / 4 →
      s₁ % (4 * (4 * P) * listPower W n ^ 2) = residue % (4 * (4 * P) * listPower W n ^ 2) →
      listPower W n ∣ s₁ ∧ Nonempty (KlineArray w (4 * P) (p + 1) s₁ (listPower W n ^ 2))

/-- The small power of two construction of Kline 2612.07897v1, Sections
3 to 5, using Kolpakov's common packet width. This is the external input
for the supplied arrays and their full coset of second widths. -/
def KlineSmallBranch : Prop :=
  ∀ C : ℕ, (∀ n a : ℕ, 0 < a → a ≤ n → PacketAt (commonExponent C n) a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ v m : ℕ,
      Odd m → n = 2 ^ v * (4 * m) → 2 ^ v < 8 * commonWidth C n →
        Nonempty (KlineWidths n (4 * m) (commonWidth C n) ε)

/-- Kline 2612.07897v1, Section 7.1, in the case D >= 8 W. -/
theorem large_power_of_two_order {C n v m : ℕ}
    (hpacket : ∀ a : ℕ, 0 < a → a ≤ n → PacketAt (commonExponent C n) a)
    (hm : 0 < m) (hn : n = 2 ^ v * (4 * m)) (hlarge : 8 * commonWidth C n ≤ 2 ^ v) :
    Young.H n := by
  have he : commonExponent C n + 3 ≤ v := by
    apply (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).1
    simpa [commonWidth, pow_add, Nat.mul_comm] using hlarge
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le he
  let a := commonWidth C n * (2 ^ j * m)
  have ha : 0 < a := by
    dsimp [a, commonWidth]
    positivity
  have horder : n = 2 ^ 5 * a := by
    rw [hn, hj]
    simp only [a, commonWidth, pow_add]
    ring
  have han : a ≤ n := by omega
  rw [horder]
  exact hadamard_mul (walsh_order 5) (hadamard_of_common_width hpacket ha han ⟨_, rfl⟩)

end Completions
