import TeraPrimes.Scales

/-! Interfaces to the quantitative nilsequence theory.
The proof is parametric in the classes of nilsequences. It needs
no choice of coordinates on a nilmanifold. See primes-inputs.md. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

/-- The indices are k, exact step, and a bound B for complexity and
Lipschitz norm. The dimension bound is log B, the degree bound k-1.
The vertical class also bounds the frequency by B. -/
structure NilData where
  seq : Nat -> Nat -> Real -> Weight -> Prop
  vert : Nat -> Nat -> Real -> Weight -> Prop
  fact : Nat -> Nat -> Finset Int -> Real -> Weight -> Prop

def UnitWeight (F : Weight) := forall n, Norm.norm (F n) <= 1

structure Test (S : NilData) (k s : Nat) (B : Real) (F : Weight) : Prop where
  unit : UnitWeight F
  zero : s = 0 -> exists c : Complex, forall n, F n = c
  seq : exists R : Real, R <= B /\ exists m : Int, S.seq k s R (shift m F)

structure Vertical (S : NilData) (k s : Nat) (B : Real) (F : Weight) : Prop where
  unit : UnitWeight F
  vert : exists R : Real, R <= B /\ S.vert k s R F

def Big (I P : Finset Int) (f F : Weight) (B : Real) :=
  (I.card : Real) <= B * Norm.norm (corr P f F)

def Detect (S : NilData) (k s : Nat) (I : Finset Int) (X R : Real) : Prop :=
  exists P : Finset Int, exists r : Nat, Progression I P r /\
  exists F : Weight, Test S k s R F /\ Big I P (errorWeight X) F R

def Quiet (S : NilData) (k s : Nat) (e X R : Real) : Prop :=
  forall I, Window e X I -> forall j, j <= s -> Not (Detect S k j I X R)

def Uniform (S : NilData) (k s : Nat) (e : Real) : Prop :=
  exists b : Real, Small b /\ large X, Quiet S k s e X (scale X b)

variable {S : NilData} {k s : Nat} {I P : Finset Int} {f F : Weight} {R B X : Real}

theorem Big.mono (h : Big I P f F R) (hr : R <= B) : Big I P f F B :=
  le_trans h (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

theorem Test.mono (h : Test S k s R F) (hr : R <= B) : Test S k s B F := by
  cases h.seq with | intro r hr' =>
  exact Test.mk h.unit h.zero (Exists.intro r (And.intro (hr'.1.trans hr) hr'.2))

theorem Vertical.mono (h : Vertical S k s R F) (hr : R <= B) : Vertical S k s B F := by
  cases h.vert with | intro r hr' =>
  exact Vertical.mk h.unit (Exists.intro r (And.intro (hr'.1.trans hr) hr'.2))

theorem Test.translate (h : Test S k s R F) (x : Int) : Test S k s R (shift x F) := by
  refine Test.mk (fun n => h.unit _) ?_ ?_
  next =>
    intro hs
    cases h.zero hs with | intro c hc =>
    exact Exists.intro c (fun n => hc _)
  next =>
    cases h.seq with | intro r hr =>
    cases hr.2 with | intro m hm =>
    refine Exists.intro r (And.intro hr.1 (Exists.intro (m-x) ?_))
    have eq : shift (m-x) (shift x F) = shift m F := by
      funext n
      unfold shift
      congr 1
      omega
    rwa [eq]

theorem Detect.mono (h : Detect S k s I X R) (hr : R <= B) : Detect S k s I X B := by
  cases h with | intro P h =>
  cases h with | intro r hp =>
  cases hp.2 with | intro F hf =>
  exact Exists.intro P (Exists.intro r (And.intro hp.1
    (Exists.intro F (And.intro (hf.1.mono hr) (hf.2.mono hr)))))

theorem corr_bound (P : Finset Int) (f : Weight) (hF : UnitWeight F) :
    Norm.norm (corr P f F) <= P.sum fun n => Norm.norm (f n) := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [_root_.norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hF n)

theorem Big.card_le (hb : Big I P f F R) (hr : 0 < R) (hf : bounded P f R)
    (hF : UnitWeight F) : (I.card : Real) <= (P.card : Real) * R ^ 2 := by
  have h := (corr_bound P f hF).trans (sum_le_sum (g := fun _ => R) hf)
  rw [sum_const, nsmul_eq_mul] at h
  exact le_trans (le_trans hb (mul_le_mul_of_nonneg_left h hr.le)) (by ring_nf; exact le_rfl)

theorem Big.modulus_le {r : Nat} (hb : Big I P f F R) (hp : Progression I P r)
    (hr : 0 < R) (hf : bounded I f R) (hF : UnitWeight F)
    (hn : 2 * R ^ 2 <= (I.card : Real)) : (r : Real) <= 2 * R ^ 2 := by
  have h := hb.card_le hr (fun n h => hf n (hp.subset n h)) hF
  have h' := h.trans (mul_le_mul_of_nonneg_right hp.card_le (sq_nonneg R))
  have rp : 0 < (r : Real) := by exact_mod_cast hp.1
  have hI : 0 < (I.card : Real) := by nlinarith
  have step : (I.card : Real) / 2 <= ((I.card : Real) / r) * R ^ 2 := by linarith
  field_simp at step
  linarith

/-- T Lemma 3.10, with the weight supported on P and divided by R.
Its normalized correlation is at least R^(-2). -/
def VerticalReduction (S : NilData) (k : Nat) : Prop :=
  Efficient fun _ R B => forall (s : Nat) (I P : Finset Int) (r : Nat) (f F : Weight),
    1 <= s -> s < k -> (exists y z, I = interval y z) -> Progression I P r ->
    bounded I f R -> Test S k s R F -> Big I P f F R ->
      (exists j, j < s /\ exists G, Test S k j B G /\ Big I P f G B) \/
      (exists G, Vertical S k s B G /\ Big I P f G B)

end TeraPrimes
