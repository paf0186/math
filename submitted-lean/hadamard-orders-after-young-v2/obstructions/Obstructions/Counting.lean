import Obstructions.CountingClaims
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Choose

/-! Finite covers for Farrell, 2612.09452v1, Theorem 7.2. -/

namespace Obstructions

open Finset

private theorem sparse_finite {D : Set Real} (hD : D.Finite) : Sparse D := by
  intro e he
  refine Exists.intro (max 1 (hD.toFinset.card : Real)) (And.intro (le_max_left ..) ?_)
  intro X hX
  refine Exists.intro hD.toFinset (And.intro ?_ (fun _ hx _ => hD.mem_toFinset.mpr hx))
  exact (le_max_right ..).trans (le_mul_of_one_le_right
    (zero_le_one.trans (le_max_left ..)) (Real.one_le_rpow hX he.le))

private theorem sparse_mono {A B : Set Real} (hB : Sparse B)
    (h : forall x, Membership.mem A x -> Membership.mem B x) : Sparse A := by
  intro e he
  cases hB e he with | intro C hC =>
  refine Exists.intro C (And.intro hC.1 ?_)
  intro X hX
  cases hC.2 X hX with | intro F hF =>
  exact Exists.intro F (And.intro hF.1 (fun x hx => hF.2 x (h x hx)))

private theorem sparse_family {I : Type} [Fintype I] (A : I -> Set Real)
    (hA : forall i, Sparse (A i)) : Sparse {x | exists i, Membership.mem (A i) x} := by
  classical
  intro e he
  choose C _ cover using fun i => hA i e he
  refine Exists.intro (max 1 (univ.sum C)) (And.intro (le_max_left ..) ?_)
  intro X hX
  choose F hF mem using fun i => cover i X hX
  refine Exists.intro (univ.biUnion F) (And.intro ?_ ?_)
  . calc
      _ <= (univ.sum fun i => ((F i).card : Real)) := by
        rw [<- Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ <= univ.sum (fun i => C i * X ^ e) := sum_le_sum fun i _ => hF i
      _ = univ.sum C * X ^ e := (sum_mul ..).symm
      _ <= _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  . intro x hx hxX
    cases hx with | intro i hi =>
    exact mem_biUnion.mpr (Exists.intro i (And.intro (mem_univ i) (mem i x hi hxX)))

private theorem sparse_union {A B : Set Real} (hA : Sparse A) (hB : Sparse B) :
    Sparse {x | Or (Membership.mem A x) (Membership.mem B x)} := by
  let D : Bool -> Set Real := fun i => if i then A else B
  have hD : forall i, Sparse (D i) := by
    intro i
    cases i
    . exact hB
    . exact hA
  apply sparse_mono (sparse_family D hD)
  intro x hx
  cases hx with
  | inl ha => exact Exists.intro true ha
  | inr hb => exact Exists.intro false hb

/-- A fixed dilation of the cutoff can be absorbed into the constant. -/
private theorem scaled_cover {D : Set Real} (hD : Sparse D) {L e : Real}
    (hL : 1 <= L) (he : 0 < e) :
    exists C : Real, 1 <= C /\ forall X : Real, 1 <= X -> exists F : Finset Real,
      (F.card : Real) <= C * X ^ e /\
      forall x, Membership.mem D x -> x <= L * X -> Membership.mem F x := by
  cases hD e he with | intro C hC =>
  refine Exists.intro (C * L ^ e) (And.intro
    (one_le_mul_of_one_le_of_one_le hC.1 (Real.one_le_rpow hL he.le)) ?_)
  intro X hX
  cases hC.2 (L * X) (one_le_mul_of_one_le_of_one_le hL hX) with | intro F hF =>
  refine Exists.intro F (And.intro ?_ hF.2)
  rw [mul_assoc, <- Real.mul_rpow (zero_le_one.trans hL) (zero_le_one.trans hX)]
  exact hF.1

private theorem sparse_image {k : Nat} (D : Fin k -> Set Real) (E : Set Real)
    (f : (Fin k -> Real) -> Real) (K : Fin k -> Real)
    (hD : forall i, Sparse (D i)) (hK : forall i, 1 <= K i)
    (hE : forall y, Membership.mem E y ->
      exists x, f x = y /\ forall i, Membership.mem (D i) (x i) /\ x i <= K i * (1 + y)) :
    Sparse E := by
  classical
  intro e he
  -- The extra one in the denominator also permits the empty tuple.
  let d := e / ((k : Real) + 1)
  have hk : 0 < (k : Real) + 1 := by positivity
  have hd : 0 < d := by unfold d; positivity
  have hde : d * k <= e := by
    calc
      _ <= d * ((k : Real) + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = e := div_mul_cancel_of_imp (fun h => (hk.ne' h).elim)
  choose C _ cover using fun i => scaled_cover (hD i)
    (one_le_mul_of_one_le_of_one_le (hK i) (by norm_num : (1 : Real) <= 2)) hd
  refine Exists.intro (max 1 (univ.prod C)) (And.intro (le_max_left ..) ?_)
  intro X hX
  choose F hF mem using fun i => cover i X hX
  refine Exists.intro ((Fintype.piFinset F).image f) (And.intro ?_ ?_)
  . calc
      _ <= ((Fintype.piFinset F).card : Real) := Nat.cast_le.mpr card_image_le
      _ = univ.prod (fun i => ((F i).card : Real)) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
      _ <= univ.prod (fun i => C i * X ^ d) := by
        gcongr with i
        exact hF i
      _ = univ.prod C * X ^ (d * k) := by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
          Real.rpow_mul_natCast (zero_le_one.trans hX)]
      _ <= _ := mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le hX hde)
        (by positivity) (zero_le_one.trans (le_max_left ..))
  . intro y hy hyX
    cases hE y hy with | intro x hx =>
    refine mem_image.mpr (Exists.intro x (And.intro (Fintype.mem_piFinset.mpr ?_) hx.1))
    intro i
    apply mem i _ (hx.2 i).1
    rw [mul_assoc]
    exact (hx.2 i).2.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (hK i)))

private theorem sparse_linear (D : Set Real) (a b : Real) (hD : Sparse D) (ha : 0 < a) :
    Sparse (Set.image (fun x => a * x + b) D) := by
  intro e he
  let L := max 1 ((1 + |b|) / a)
  have hL : 1 <= L := le_max_left ..
  cases scaled_cover hD hL he with | intro C hC =>
  refine Exists.intro C (And.intro hC.1 ?_)
  intro X hX
  cases hC.2 X hX with | intro F hF =>
  refine Exists.intro (F.image (fun x => a * x + b))
    (And.intro ((Nat.cast_le.mpr card_image_le).trans hF.1) ?_)
  intro y hy hyX
  cases hy with | intro x hx =>
  refine mem_image.mpr (Exists.intro x (And.intro (hF.2 x hx.1 ?_) hx.2))
  have hax : a * x + b <= X := hx.2.le.trans hyX
  have hLa : 1 + |b| <= a * L := by
    calc
      _ = a * ((1 + |b|) / a) := (mul_div_cancel_of_imp' (fun h => (ha.ne' h).elim)).symm
      _ <= _ := mul_le_mul_of_nonneg_left (le_max_right ..) ha.le
  apply le_of_mul_le_mul_left _ ha
  rw [<- mul_assoc]
  calc
    a * x <= (1 + |b|) * X := by
      linarith [neg_le_abs b, le_mul_of_one_le_right (abs_nonneg b) hX]
    _ <= _ := mul_le_mul_of_nonneg_right hLa (zero_le_one.trans hX)

/-- At X = N^2 the cover has at most C*N points. For N > C + M
the integers in [M, N^2) cannot all be in the cover. -/
private theorem sparse_gap {D : Set Real} (hD : Sparse D) (M : Nat) :
    exists n : Nat, M <= n /\ Not (Membership.mem D (n : Real)) := by
  cases hD (1 / 2) (by norm_num) with | intro C hC =>
  cases exists_nat_gt (C + M) with | intro N hN =>
  have h1 : 1 <= (N : Real) := hC.1.trans ((le_add_of_nonneg_right (Nat.cast_nonneg M)).trans hN.le)
  have hsq : 1 <= (N : Real) ^ 2 := by
    rw [sq]
    exact one_le_mul_of_one_le_of_one_le h1 h1
  cases hC.2 _ hsq with | intro F hF =>
  have hcard : (F.card : Real) <= C * N := by
    simpa only [<- Real.sqrt_eq_rpow, Real.sqrt_sq (Nat.cast_nonneg N)] using hF.1
  by_contra! hall
  have hlow : (Ico M (N ^ 2)).card <= F.card := by
    refine card_le_card_of_injOn (Nat.cast : Nat -> Real) ?_ Nat.cast_injective.injOn
    intro n hn
    have h := mem_Ico.mp hn
    exact hF.2 n (hall n h.1) (by exact_mod_cast h.2.le)
  rw [Nat.card_Ico] at hlow
  have hcount : N ^ 2 <= F.card + M := by omega
  have hreal : (N : Real) ^ 2 <= (F.card : Real) + M := by exact_mod_cast hcount
  have hlarge := mul_lt_mul_of_pos_right hN (zero_lt_one.trans_le h1)
  linarith [le_mul_of_one_le_right (Nat.cast_nonneg M : 0 <= (M : Real)) h1]

private theorem sparse_no_basis (D : Set Real) (hD : Sparse D)
    (hn : forall x, Membership.mem D x -> 0 <= x) (k M : Nat) :
    exists n : Nat, M <= n /\
      forall j : Nat, j <= k -> forall v : Fin j -> Real, (forall i, Membership.mem D (v i)) ->
        Ne (univ.sum v) (n : Real) := by
  let S (j : Nat) : Set Real :=
    {y | exists v : Fin j -> Real, univ.sum v = y /\ forall i, Membership.mem D (v i)}
  have hS (j : Nat) : Sparse (S j) := by
    refine sparse_image (fun _ : Fin j => D) _ (fun v => univ.sum v) (fun _ => 1)
      (fun _ => hD) (fun _ => le_rfl) ?_
    intro y hy
    cases hy with | intro v hv =>
    refine Exists.intro v (And.intro hv.1 ?_)
    intro i
    refine And.intro (hv.2 i) ?_
    have hi : v i <= univ.sum v :=
      single_le_sum (fun t _ => hn _ (hv.2 t)) (mem_univ i)
    rw [one_mul, <- hv.1]
    exact hi.trans (le_add_of_nonneg_left zero_le_one)
  have hsum := sparse_family (fun j : Fin (k + 1) => S j.val) (fun j => hS j.val)
  cases sparse_gap hsum M with | intro n h =>
  refine Exists.intro n (And.intro h.1 ?_)
  intro j hj v hv heq
  exact h.2 (Exists.intro (Fin.mk j (Nat.lt_succ_of_le hj)) (Exists.intro v (And.intro heq hv)))

theorem count_lemmas : CountLemmas where
  finite := sparse_finite
  mono := sparse_mono
  union := sparse_union
  family := sparse_family
  image := sparse_image
  linear := sparse_linear
  no_basis := sparse_no_basis

end Obstructions
