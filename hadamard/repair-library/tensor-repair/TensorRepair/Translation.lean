import TensorRepair.Ascii
import TensorRepair.Witness
import Mathlib.Data.ZMod.Basic

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

/-- A sign character that is multiplicative in each additive argument. -/
structure BilinearSignCharacter [AddCommGroup P] (chi : P -> P -> Rat) : Prop where
  sign : forall p q, chi p q = 1 \/ chi p q = -1
  add_left : forall p s q, chi (p + s) q = chi p q * chi s q
  add_right : forall s p q, chi s (p + q) = chi s p * chi s q

theorem bilinear_translated_lift [AddCommGroup P] (A : P -> Matrix I I Rat)
    {chi : P -> P -> Rat} (hchi : BilinearSignCharacter chi)
    (hP : 0 < Fintype.card P) (hI : 0 < Fintype.card I)
    (hA : forall z, ButsonTowers.IsSignMatrix (A z))
    (hrow : sum z, A z * (A z)^T = order (P >< I) #* (1 : Matrix I I Rat))
    (hmixed : forall s, s <> 0 -> sum z, chi s z #* (A z * (A (z + s))^T) = 0) :
    ButsonTowers.IsHadamard (assemble chi (fun p q => A (p + q))) := by
  apply translated_lift chi A hP hI hchi.sign hA chi _ hrow hmixed
  intro p s q
  rw [hchi.add_left, hchi.add_right, <- mul_assoc, <- pow_two, sign_sq (hchi.sign p q),
    <- mul_assoc, <- pow_two, sign_sq (hchi.sign s p), one_mul]

theorem bilinear_paired_translation [AddCommGroup P] (A : P -> Matrix I I Rat)
    {chi : P -> P -> Rat} (hchi : BilinearSignCharacter chi) (s : P) (hs : chi s s = -1)
    (hprod : forall z, A (z + s) * (A (z + s + s))^T = A z * (A (z + s))^T) :
    sum z, chi s z #* (A z * (A (z + s))^T) = 0 := by
  apply paired_translation A chi s _ hprod
  intro z
  rw [hchi.add_right, hs, mul_neg_one]

def binaryDot {D : Type*} [Fintype D] (p q : D -> ZMod 2) : ZMod 2 := sum i, p i * q i

private def binaryPhase (x : ZMod 2) : Rat := if x = 0 then 1 else -1

private theorem binaryPhase_add (x y : ZMod 2) :
    binaryPhase (x + y) = binaryPhase x * binaryPhase y := by
  exact (by decide +kernel : forall x y : ZMod 2,
    binaryPhase (x + y) = binaryPhase x * binaryPhase y) x y

/-- The binary dot product character, with arithmetic in the exponent modulo two. -/
def binaryCharacter {D : Type*} [Fintype D] (p q : D -> ZMod 2) : Rat :=
  binaryPhase (binaryDot p q)

theorem binaryCharacter_bilinear {D : Type*} [Fintype D] :
    BilinearSignCharacter (binaryCharacter (D := D)) := by
  constructor
  next =>
    intro p q
    unfold binaryCharacter binaryPhase
    split <;> simp
  next =>
    intro p s q
    simp [binaryCharacter, binaryDot, add_mul, Finset.sum_add_distrib, binaryPhase_add]
  next =>
    intro s p q
    simp [binaryCharacter, binaryDot, mul_add, Finset.sum_add_distrib, binaryPhase_add]

theorem binaryCharacter_paired_translation {D : Type*} [Fintype D] [DecidableEq D]
    (A : (D -> ZMod 2) -> Matrix I I Rat) (s : D -> ZMod 2) (hs : binaryDot s s = 1)
    (hprod : forall z, A (z + s) * (A z)^T = A z * (A (z + s))^T) :
    sum z, binaryCharacter s z #* (A z * (A (z + s))^T) = 0 := by
  apply bilinear_paired_translation A binaryCharacter_bilinear s
  next =>
    simp [binaryCharacter, hs, binaryPhase]
  next =>
    intro z
    have h : z + s + s = z := by
      funext i
      exact (by decide +kernel : forall a b : ZMod 2, a + b + b = a) (z i) (s i)
    rw [h]
    exact hprod z

private theorem distance_sign_nat {I : Type*} [Fintype I] {X Y : Matrix I I Rat}
    (hX : ButsonTowers.IsSignMatrix X) (hY : ButsonTowers.IsSignMatrix Y) :
    exists d : Nat, distance X Y = d := by
  classical
  refine ctor[sum i, sum j, if X i j <> Y i j then 1 else 0, ?_]
  rw [distance_eq hX hY]
  push_cast
  rfl

theorem J8_dyadic_no_attainment {k : Nat}
    {B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) Rat}
    {H : Matrix (Fin (2 ^ k) >< Fin 8) (Fin (2 ^ k) >< Fin 8) Rat}
    (hB : ButsonTowers.IsSignMatrix B) (hH : ButsonTowers.IsSignMatrix H) :
    distance (tensor B J8) H / order (Fin (2 ^ k)) ^ 2 <> 64 / 3 := by
  intro he
  have parts := distance_sign_nat (X := tensor B J8) (Y := H)
    (fun i j => sign_mul (hB i.1 j.1) (Or.inl rfl)) hH
  cases parts
  rename_i d hd
  rw [hd] at he
  simp only [order, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at he
  have hq : 3 * (d : Rat) = 64 * ((2 : Rat) ^ k) ^ 2 := by
    have hp : ((2 : Rat) ^ k) ^ 2 <> 0 := by positivity
    have h := (div_eq_iff hp).mp he
    linarith
  have hn : 3 * d = 64 * ((2 : Nat) ^ k) ^ 2 := by exact_mod_cast hq
  have hz := congrArg (fun n : Nat => (n : ZMod 3)) hn
  push_cast at hz
  have hunit : (64 : ZMod 3) <> 0 := by decide
  have htwo : (2 : ZMod 3) <> 0 := by decide
  have hnonzero : (64 : ZMod 3) * ((2 : ZMod 3) ^ k) ^ 2 <> 0 :=
    mul_ne_zero hunit (pow_ne_zero _ (pow_ne_zero _ htwo))
  have hz3 : (3 : ZMod 3) = 0 := by decide
  rw [hz3, zero_mul] at hz
  exact hnonzero hz.symm

end TensorRepair
