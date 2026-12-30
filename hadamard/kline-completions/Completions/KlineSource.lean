import Completions.GapSource
import Completions.Orders
import PartialHad.Tensor
import Completions.Ascii

namespace Completions

open scoped Completions.Ascii

open Filter Matrix PartialHad
open ButsonTowers.ShortIntervalBound

noncomputable def commonExponent (C n : Nat) : Nat := C * 3 ^ logStar (n : Real)
noncomputable def commonWidth (C n : Nat) : Nat := 2 ^ commonExponent C n

/-- Kolpakov 2612.00445v3, equation (2), with a common exact width
for all positive lengths through the cutoff. -/
theorem common_packets :
    Exists fun C : Nat => 3 <= C /\
      forall n a : Nat, 0 < a -> a <= n -> PacketAt (commonExponent C n) a := by
  open ButsonTowers.ShortIntervalLengths in
  cases packet_widths_from_smooth packetAt_product packetAt_insert
    (threeSmooth_of_primeSmooth (primeSmooth_of_logSmooth Young.threeLogSmooth))
  rename_i C hC
  refine ctor[C + 3, by omega, ?_]
  intro n a ha han
  cases Nat.exists_eq_two_pow_mul_odd ha.ne'
  rename_i i rest
  cases rest
  rename_i q rest
  cases rest
  rename_i hq he
  have hqn : q <= n := by
    rw [he] at han
    exact (by simpa using Nat.mul_le_mul_right q (Nat.one_le_two_pow (n := i)) :
      q <= 2 ^ i * q).trans han
  cases hC (n : Real) (by positivity) q
    (by simpa using hqn.trans (Nat.le_succ n)) hq
  rename_i e rest
  cases rest
  rename_i hec hpacket
  have hw : 1 <= commonExponent (C + 3) n := by
    unfold commonExponent
    have : 0 < (3 : Nat) ^ logStar (n : Real) := by positivity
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
theorem hadamard_of_common_width {C n a : Nat}
    (hpacket : forall a : Nat, 0 < a -> a <= n -> PacketAt (commonExponent C n) a)
    (ha : 0 < a) (han : a <= n) (hd : commonWidth C n divides a) : Young.H a := by
  cases hd
  rename_i q hqeq
  subst a
  have hW : 1 <= commonWidth C n := Nat.one_le_two_pow
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at ha)
  have hqn : q <= n := (by simpa using Nat.mul_le_mul_right q hW :
    q <= commonWidth C n * q).trans han
  exact real_hadamard_of_rational (packetAt_order (hpacket q hq hqn))

noncomputable def firstPrimeScale (n : Nat) (eps : Real) : Real :=
  (n : Real) ^ ((1 : Real) / 3) * Real.log n ^ (-eps)

noncomputable def centerWidth (w t : Nat) : Real := (w : Real) / ((t : Real) + 2)
noncomputable def widthWindow (w t : Nat) : Real := (w : Real) / (t : Real) ^ 2

noncomputable def listPower (W n : Nat) : Nat :=
  2 ^ (Nat.ceil (Real.sqrt ((W : Real) * Real.log (Real.log n))))

/-- The finite two-block data supplied by Kline 2612.07897v1, Sections
4 and 5. The block count is recorded in Kline 2612.07927v1, Section 2. -/
structure KlineArray (w t s0 s1 K : Nat) where
  h : Nat
  B : Blocks h t s0 s1
  count : Exists fun q : Nat => h = 2 * q * K
  width : w = t * h + (s0 + s1)
  lambda0 : 4 * B.mu + (t : Int) * s0 = w
  lambda1 : 4 * B.nu + (t : Int) * s1 = w
  nonsingular : B.S.det <> 0
  comm0 :
    B.S * (1 : Matrix (Fin h) (Fin h) Int).kronecker (vecMulVec B.v B.v) =
      (1 : Matrix (Fin h) (Fin h) Int).kronecker (vecMulVec B.v B.v) * B.S
  comm1 :
    B.S * (1 : Matrix (Fin h) (Fin h) Int).kronecker (vecMulVec B.v' B.v') =
      (1 : Matrix (Fin h) (Fin h) Int).kronecker (vecMulVec B.v' B.v') * B.S

  /-- The column Gram formula in Kline 2612.07927v1, Section 2. -/
  columnGram :
    B.S.transpose * B.S = (w : Int) *s (1 : Matrix (Core h t) (Core h t) Int) -
      (1 : Matrix (Fin h) (Fin h) Int).kronecker
        ((s0 : Int) *s vecMulVec B.v B.v + (s1 : Int) *s vecMulVec B.v' B.v')

/-- Kline 2612.07897v1, Sections 3 and 4. With t = 4 P, g the list
power and K = g^2, the source writes rho0 = -(t-4)d-tB0 and
rho1 = -tB1. Moving negative terms to the other side gives these
natural number equations. The quotient is (p+1-rho0)/(16K). -/
structure KlineResidues (w g P p residue : Nat) where
  d : Nat
  B0 : Nat
  B1 : Nat
  M : Nat
  quotient : Nat
  x0 : Nat
  x1 : Nat
  length : w = 4 * (32 * g^2 * M + d)
  multiple : g divides B1
  secondPrime : p + 1 + (4 * P - 4) * d + 4 * P * B0 = 16 * g^2 * quotient
  firstCount : Nat.ModEq P (2 * x0) quotient
  totalCount : Nat.ModEq P (x0 + x1) (4 * M)
  coset : Nat.ModEq (4 * (4 * P) * g^2) (residue + 4 * P * B1) (32 * g^2 * x1)

namespace KlineResidues
variable {w g P p residue : Nat}

theorem prime_mod_four (R : KlineResidues w g P p residue) : p % 4 = 3 := by
  have e := R.secondPrime
  rw [show 4 * P - 4 = 4 * (P - 1) by omega,
    mul_assoc 4 (P - 1), mul_assoc 4 P, mul_assoc 16] at e
  omega

theorem width_multiple (R : KlineResidues w g P p residue) {s : Nat}
    (hs : Nat.ModEq (4 * (4 * P) * g^2) s residue) : g divides s := by
  have hd : g divides 4 * (4 * P) * g^2 := by
    rw [sq]
    exact dvd_mul_of_dvd_right (dvd_mul_right g g) _
  have he := (hs.add_right (4 * P * R.B1)).trans R.coset
  have hmod := he.of_dvd hd
  have hsum : g divides s + 4 * P * R.B1 := by
    have h : g divides 32 * g^2 * R.x1 := by
      rw [sq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right g g) _) _
    exact Nat.dvd_iff_mod_eq_zero.mpr (Eq.trans hmod (Nat.dvd_iff_mod_eq_zero.mp h))
  exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right R.multiple (4 * P))).mpr hsum

end KlineResidues

/-- The first and second prime and the free second-width coset in Kline
2612.07897v1, Sections 3 and 4, for the small power of two branch.
The bound on the step uses the source's eventual 4 t K = o(Delta). -/
structure KlineWidths (n w W : Nat) (eps : Real) where
  P : Nat
  p : Nat
  primeP : P.Prime
  primep : p.Prime
  residueP : P % 4 = 1
  firstRange :
    (firstPrimeScale n eps <= (P : Real) /\ (P : Real) <= (11 / 10) * firstPrimeScale n eps) \/
      ((19 / 10) * firstPrimeScale n eps <= (P : Real) /\ (P : Real) <= 2 * firstPrimeScale n eps)
  secondRange :
    centerWidth w (4 * P) < (p : Real) /\
      (p : Real) <= centerWidth w (4 * P) + widthWindow w (4 * P) / 8
  residue : Nat
  arithmetic : KlineResidues w (listPower W n) P p residue
  spacing : ((4 * (4 * P) * listPower W n ^ 2 : Nat) : Real) <= widthWindow w (4 * P) / 8
  arrays :
    forall s1 : Nat, centerWidth w (4 * P) <= (s1 : Real) ->
      (s1 : Real) <= centerWidth w (4 * P) + widthWindow w (4 * P) / 4 ->
      s1 % (4 * (4 * P) * listPower W n ^ 2) = residue % (4 * (4 * P) * listPower W n ^ 2) ->
      Nonempty (KlineArray w (4 * P) (p + 1) s1 (listPower W n ^ 2))

namespace KlineWidths
variable {n w W : Nat} {eps : Real}

theorem firstWidth (F : KlineWidths n w W eps) :
    (F.p : Real) + 1 <= centerWidth w (4 * F.P) + widthWindow w (4 * F.P) / 4 := by
  have hp : 1 <= (4 * (4 * F.P) * listPower W n ^ 2 : Nat) := by
    have := F.primeP.pos
    unfold listPower
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h : (1 : Real) <= ((4 * (4 * F.P) * listPower W n ^ 2 : Nat) : Real) :=
    by exact_mod_cast hp
  linarith [F.spacing, F.secondRange.2]

end KlineWidths

/-- The small power of two construction of Kline 2612.07897v1, Sections
3 to 5, using Kolpakov's common packet width. This is the external input
for the supplied arrays and their full coset of second widths.
The final two quantifiers request a successful P in each range. -/
def KlineSmallBranch : Prop :=
  forall C : Nat, (forall n a : Nat, 0 < a -> a <= n -> PacketAt (commonExponent C n) a) ->
    forall eps : Real, 0 < eps -> Filter.Eventually (fun n : Nat => forall v m : Nat,
      Odd m -> n = 2 ^ v * (4 * m) -> 2 ^ v < 8 * commonWidth C n ->
        forall upper : Bool, Exists fun F : KlineWidths n (4 * m) (commonWidth C n) eps =>
          if upper then (19 / 10) * firstPrimeScale n eps <= (F.P : Real)
          else (F.P : Real) <= (11 / 10) * firstPrimeScale n eps) atTop

/-- Kline 2612.07897v1, Section 7.1, in the case D >= 8 W. -/
theorem large_power_of_two_order {C n v m : Nat}
    (hpacket : forall a : Nat, 0 < a -> a <= n -> PacketAt (commonExponent C n) a)
    (hm : 0 < m) (hn : n = 2 ^ v * (4 * m)) (hlarge : 8 * commonWidth C n <= 2 ^ v) :
    Young.H n := by
  have he : commonExponent C n + 3 <= v := by
    apply (subscriptZero[pow_le_pow_iff_right] (by decide : (1 : Nat) < 2)).1
    simpa [commonWidth, pow_add, Nat.mul_comm] using hlarge
  cases Nat.exists_eq_add_of_le he
  rename_i j hj
  let a := commonWidth C n * (2 ^ j * m)
  have ha : 0 < a := by
    dsimp [a, commonWidth]
    positivity
  have horder : n = 2 ^ 5 * a := by
    rw [hn, hj]
    simp only [a, commonWidth, pow_add]
    ring
  have han : a <= n := by omega
  rw [horder]
  exact hadamard_mul (walsh_order 5) (hadamard_of_common_width hpacket ha han ctor[_, rfl])

end Completions
