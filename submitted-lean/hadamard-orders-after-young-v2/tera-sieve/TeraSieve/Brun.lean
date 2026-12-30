import TeraSieve.Region

/-! A finite sieve on the region of arXiv:2610.03707v2, Lemma 6.2. -/

open Finset Young.FM Real
noncomputable section
namespace Teravainen.Sieve

variable {k : Nat}

abbrev Conditions (k : Nat) := (p : Nat) -> Finset (Res k p)

def density (A : Conditions k) (p : Nat) : Real :=
  (A p).card / (p : Real) ^ (k+1)

lemma crt (A : Conditions k) (B : Finset Nat) (hB : forall p, p IN B -> p.Prime) :
    exists U : Finset (Res k (dB B)), U.card = B.prod (fun p => (A p).card) /\
      forall y : Cube k, red (dB B) y IN U <-> forall p, p IN B -> red p y IN A p := by
  let e := ZMod.prodEquivPi (fun i : B => (i : Nat)) (coprime_B B hB)
  let f : Equiv (Res k (dB B)) ((i : B) -> Res k i) :=
    (Equiv.arrowCongr (Equiv.refl _) e.toEquiv).trans (Equiv.piComm _)
  let W := Fintype.piFinset (fun i : B => A i)
  refine Exists.intro (W.map f.symm.toEmbedding) (And.intro ?_ ?_)
  next =>
    rw [card_map, Fintype.card_piFinset]
    exact prod_coe_sort B (fun p => (A p).card)
  next =>
    intro y
    have eq (i : B) : f (red (dB B) y) i = red i y := by
      funext j
      change e (red (dB B) y j) i = _
      unfold e dB
      rw [ZMod.prodEquivPi_apply]
      cases j using Fin.cases <;> simp only [red, Fin.cons_zero, Fin.cons_succ, map_intCast]
    rw [mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
    simp only [eq]
    exact Iff.intro (fun h p hp => h (Subtype.mk p hp)) (fun h i => h i i.2)

lemma cnt_est (x : Int) (N : Nat) (A : Conditions k) (B : Finset Nat)
    (hB : forall p, p IN B -> p.Prime) :
    |(Bonf.cnt (region k x N) (fun p y => red p y IN A p) B : Real) -
      (region k x N).card * B.prod (density A)| <=
        (dB B : Real)^(k+2) * edge k N := by
  let _ : NeZero (dB B) := NeZero.mk (dB_pos B hB).ne'
  cases crt A B hB with | intro U h =>
  have eq : Bonf.cnt (region k x N) (fun p y => red p y IN A p) B =
      ((region k x N).filter fun y => red (dB B) y IN U).card := by
    unfold Bonf.cnt
    exact congrArg card (filter_congr fun y _ => (h.2 y).symm)
  rw [eq, show B.prod (density A) = U.card / (dB B : Real)^(k+1) by
    unfold density
    rw [h.1, dB_eq, Nat.cast_prod, Nat.cast_prod, prod_div_distrib, prod_pow]]
  exact region_est x N U

def tail (s : Real) (K : Nat) : Real :=
  s ^ (K+1) / (K+1).factorial * exp s

def remainder (k N K : Nat) (R : Real) : Real :=
  ((K : Real) + 2) * R ^ ((k + 3)*(K + 1)) * edge k N

lemma pr_le {z R : Real} (hz : 1 <= z) (hzR : z <= R) :
    ((Pr z).card : Real) <= R := by
  have hs : (Pr z).card <= (Icc 1 (Nat.floor z)).card := by
    apply card_le_card
    intro p hp
    have h := mem_filter.mp hp
    exact mem_Icc.mpr (And.intro h.2.one_lt.le (Nat.lt_succ_iff.mp (mem_range.mp h.1)))
  rw [Nat.card_Icc] at hs
  simp only [Nat.add_sub_cancel] at hs
  exact (Nat.cast_le.mpr hs).trans ((Nat.floor_le (by linarith)).trans hzR)

lemma sum_remainder {z R : Real} (hz : 1 <= z) (hzR : z <= R) (k N K : Nat) :
    ((range (K+2)).sum fun j => (powersetCard j (Pr z)).sum fun B =>
      (dB B : Real)^(k+2) * edge k N) <= remainder k N K R := by
  have hR := hz.trans hzR
  have hE := edge_nonneg k N
  have bound (j : Nat) (hj : j IN range (K+2)) :
      ((powersetCard j (Pr z)).sum fun B => (dB B : Real)^(k+2) * edge k N) <=
        R ^ ((k+3)*(K+1)) * edge k N := by
    have hj' : j <= K+1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hcard : ((powersetCard j (Pr z)).card : Real) <= R^j := by
      rw [card_powersetCard]
      refine (Nat.cast_le.mpr (Nat.choose_le_pow _ _)).trans ?_
      rw [Nat.cast_pow]
      have := pr_le hz hzR
      gcongr
    have hprod (B : Finset Nat) (hB : B IN powersetCard j (Pr z)) : (dB B : Real) <= R^j := by
      rw [dB_eq, Nat.cast_prod, <- (mem_powersetCard.mp hB).2, <- prod_const]
      gcongr with p hp
      have hm := mem_filter.mp ((mem_powersetCard.mp hB).1 hp)
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hm.1))).trans
        ((Nat.floor_le (by linarith)).trans hzR)
    calc
      _ <= (powersetCard j (Pr z)).sum (fun _ => (R^j)^(k+2) * edge k N) := by
        apply sum_le_sum
        intro B hB
        have := hprod B hB
        gcongr
      _ <= R^j * ((R^j)^(k+2) * edge k N) := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right hcard
        positivity
      _ = R ^ ((k+3)*j) * edge k N := by
        rw [<- mul_assoc, <- pow_mul, <- pow_add, show j + j*(k+2) = (k+3)*j by ring]
      _ <= _ := by gcongr
  refine (sum_le_sum bound).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, remainder, mul_assoc]
  push_cast
  exact le_rfl

def survivors (x : Int) (N : Nat) (z : Real) (A : Conditions k) : Finset (Cube k) :=
  (region k x N).filter fun y => forall p, p IN Pr z -> Not (red p y IN A p)

theorem brun (x : Int) (N : Nat) {z R : Real} (hz : 1 <= z) (hzR : z <= R)
    (A : Conditions k) (K : Nat) :
    |((survivors x N z A).card : Real) -
      (region k x N).card * (Pr z).prod (fun p => 1 - density A p)| <=
      2 * (region k x N).card * tail ((Pr z).sum (density A)) K + remainder k N K R := by
  refine (Bonf.sieve_main (region k x N) (Pr z) (fun p y => red p y IN A p) K
    (region k x N).card (Nat.cast_nonneg _) (density A) (fun _ _ => by unfold density; positivity)
    (fun B => (dB B : Real)^(k+2) * edge k N) ?_).trans
      (add_le_add le_rfl (sum_remainder hz hzR k N K))
  intro j _ B hB
  exact cnt_est x N A B (fun _ hp => (mem_filter.mp ((mem_powersetCard.mp hB).1 hp)).2)

end Teravainen.Sieve
