import TeraPrimes.Types

/-! The Heath-Brown components in T (6.27). -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

inductive Atom
  | one
  | log
  | mu
  deriving DecidableEq

def block (a : Atom) (L U : Real) : Arith := fun n =>
  if L < (n : Real) /\ (n : Real) <= U then
    match a with
    | .one => 1
    | .log => (Real.log n : Complex)
    | .mu => (ArithmeticFunction.moebius n : Complex)
  else 0

def Balanced (X : Real) (I : Finset Int) (f : Weight) : Prop :=
  exists m : Nat, 1 <= m /\ m <= 20 /\
  exists (a : Fin m -> Atom) (L U : Fin m -> Real) (p : Fin m -> Fin 3),
    (forall i, 1 <= L i /\ L i < U i /\ U i <= 2 * L i) /\
    (forall i, a i = Atom.mu -> L i <= (3*X) ^ (1/10 : Real)) /\
    (univ.filter (fun i => a i = Atom.log)).card <= 1 /\
    agrees I f ((List.ofFn (fun i => block (a i) (L i) (U i))).foldr convolution
      (fun n => if n = 1 then 1 else 0)) /\
    let Y := univ.prod L
    let d := fun j => (univ.filter (fun i => p i = j)).sum (fun i => log (L i) / log Y)
    X / 2^20 <= Y /\ Y <= 3*X /\ 1/4 <= d 0 /\ d 0 <= 1/2 /\ |d 1 - d 2| <= 1/4

def Component (X : Real) (I : Finset Int) (R : Real) (f : Weight) :=
  TypeI I X R f \/ TypeI2 I X R f \/
    (TypeII I X R f /\ Balanced X I f /\
      I.sum (fun n => Norm.norm (f n) ^ 2) <= I.card * R)

def mangoldt : Weight := fun n => (ArithmeticFunction.vonMangoldt n.toNat : Complex)

def Expansion (X : Real) (I : Finset Int) (R : Real) : Prop :=
  exists m : Nat, (m : Real) <= R /\ exists (c : Fin m -> Complex) (f : Fin m -> Weight),
    univ.sum (fun i => Norm.norm (c i)) <= R /\
    (forall n, n IN I -> mangoldt n = univ.sum (fun i => c i * f i n)) /\
    forall i, Component X I R (f i)

/-- Matomaki, Shao, Tao and Teravainen, arXiv:2204.03754v4,
Lemma 4.3(i) to (iii) and its proof with L = 10, Lemmas 2.16,
2.17 and 2.20. See T (6.27) and the partition before (6.28). -/
def HeathBrown (e : Real) : Prop :=
  exists C : Nat, large X, forall R, log X ^ C <= R ->
    forall I, Window e X I -> Expansion X I R

def Decomposed (X : Real) (I : Finset Int) (R : Real) : Prop :=
  exists m : Nat, (m : Real) <= R /\ exists (c : Option (Fin m) -> Complex)
    (f : Option (Fin m) -> Weight) (E : Weight),
    univ.sum (fun i => Norm.norm (c i)) <= R + 1 /\
    (forall n, n IN I -> errorWeight X n = univ.sum (fun i => c i * f i n) + E n) /\
    I.sum (fun n => Norm.norm (E n)) <= (I.card : Real) / cutoff X ^ 2 /\
    forall i, Component X I R (f i)

theorem decompose {a e : Real} (he : 0 < e) (ha : 0 < a) (h : HeathBrown e) :
    large X, forall I, Window e X I -> Decomposed X I (scale X a) := by
  cases h with | intro C h =>
  filter_upwards [h, log_pow_scale ha C, brun_type he ha, room_large,
    eventually_ge_atTop 6] with X hb hl ht hr hx
  intro I hi
  cases hb _ hl I hi with | intro m hm =>
  cases hm.2 with | intro c hc =>
  cases hc with | intro f hf =>
  let w := cutoff X
  let A := complexify (trunc w)
  let E := complexify (fun n => trunc w n - model w n)
  refine Exists.intro m (And.intro hm.1 (Exists.intro (fun i => Option.elim i (-1) c)
    (Exists.intro (fun i => Option.elim i A f) (Exists.intro E
      (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))
  next =>
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, norm_neg, norm_one]
    linarith [hf.1]
  next =>
    intro n hn
    rw [Fintype.sum_option, <- show mangoldt n = univ.sum
      (fun i => Option.elim (some i) (-1) c * Option.elim (some i) A f n) from hf.2.1 n hn]
    simp [E, A, w, errorWeight, delta, complexify, mangoldt]
    ring
  next =>
    cases hi.shape with | intro y hy =>
    cases hy with | intro z hz =>
    subst I
    have H := trunc_bound (y := y) (z := z) (hr _ (hi.long he (by linarith)))
    simpa only [E, complexify, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, w] using H
  next =>
    intro i
    cases i with
    | none => exact Or.inl (ht I hi)
    | some i => exact hf.2.2 i

theorem select_component {X R : Real} {I P : Finset Int} {F : Weight} {r : Nat}
    (h : Decomposed X I R) (hr : 4 <= R) (hw : R ^ 3 <= cutoff X)
    (hi : 0 < (I.card : Real)) (hp : Progression I P r) (hu : UnitWeight F)
    (hb : Big I P (errorWeight X) F R) :
    exists f, Component X I R f /\ Big I P f F (R ^ 3) := by
  cases h with | intro m hm =>
  cases hm.2 with | intro c hc =>
  cases hc with | intro f hf =>
  cases hf with | intro E he =>
  by_contra! hn
  have rp : 0 < R := by linarith
  let N : Real := I.card
  have hsmall (i : Option (Fin m)) : Norm.norm (corr P (f i) F) <= N / R ^ 3 := by
    have h := hn (f i) (he.2.2.2 i)
    unfold Big at h
    unfold N
    field_simp
    linarith
  have hs : Norm.norm (univ.sum (fun i => c i * corr P (f i) F)) <= (R+1) * (N/R^3) := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he.1 (by unfold N; positivity : 0 <= N/R^3))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [_root_.norm_mul]
    exact mul_le_mul_of_nonneg_left (hsmall i) (norm_nonneg _)
  have hE : Norm.norm (corr P E F) <= N / R ^ 3 := by
    have hsub : P SUB I := fun {_} h => hp.subset _ h
    refine (corr_bound _ _ hu).trans ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => norm_nonneg _)).trans (he.2.2.1.trans ?_))
    have h1 : 1 <= R ^ 3 := by nlinarith [mul_nonneg (show 0 <= R-1 by linarith) (sq_nonneg R)]
    exact div_le_div_of_nonneg_left hi.le (by positivity)
      (hw.trans (by nlinarith [h1.trans hw]))
  have eq : corr P (errorWeight X) F = univ.sum (fun i => c i * corr P (f i) F) + corr P E F := by
    unfold corr
    simp_rw [mul_sum, <- mul_assoc]
    rw [sum_comm (s := univ), <- sum_add_distrib]
    refine sum_congr rfl fun n hh => ?_
    rw [he.2.1 n (hp.subset _ hh), add_mul, sum_mul]
  unfold Big at hb
  rw [eq] at hb
  have h := hb.trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hs hE)) rp.le)
  unfold N at h
  field_simp at h
  nlinarith

end TeraPrimes
