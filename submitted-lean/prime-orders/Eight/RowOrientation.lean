import Eight.RowParity
import Eight.RowSupply

/- Young 2612.10047, Section 7.1. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

variable {X : Type} [Fintype X] {n r q L v : Nat}

noncomputable def test (F : Counts X) (P : (X -> Prop) -> Prop) : Int :=
  (univ.filter P).sum F

noncomputable def ind (p : Prop) : Int := if p then 1 else 0

private theorem test_atom (f : X -> Prop) (P : (X -> Prop) -> Prop) :
    test (atom f) P = ind (P f) - ind (P fun i => Not (f i)) := by
  unfold test atom
  simp [ind, sum_sub_distrib]

private theorem test_defect {I : Type} [Fintype I] (f : I -> X -> Prop)
    (P : (X -> Prop) -> Prop) :
    test (defect f) P = univ.sum fun i => ind (P (f i)) - ind (P fun x => Not (f i x)) := by
  rw [defect_atoms]
  simp only [test, Finset.sum_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => test_atom (f i) P

private theorem test_extra (h : Vec (Fin (2*v))) (P : (Label q L v -> Prop) -> Prop) :
    test (extra h) P = univ.sum fun S =>
      h S * (ind (P (special S)) - ind (P fun x => Not (special S x))) := by
  simp only [test, extra, scale_eq, Finset.sum_apply, Pi.smul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [<- test_atom, test, mul_sum]
  simp only [zsmul_eq_mul, Int.cast_id]

omit [Fintype X] in
private theorem half_count {f : Fin r -> X -> Prop} (x : X)
    (h : 2*(univ.filter fun i => f i x).card = r) :
    2 * (univ.sum fun i => ind (f i x)) = r := by
  simp only [ind, <- sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast h

variable [DecidableEq X] {F : Counts X}

theorem Fair.two (h : Fair n r F) (x z : X) :
    test F (fun p => p z /\ p x) = 0 := by
  cases h with | intro f hf =>
  rw [<- hf.2.1, test_defect]
  have one (a b : Prop) : ind (a /\ b) - ind (Not a /\ Not b) = ind a + ind b - 1 := by
    by_cases ha : a <;> by_cases hb : b <;> simp [ha,hb,ind]
  simp only [one, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hx := half_count x (hf.2.2 x)
  have hz := half_count z (hf.2.2 z)
  omega

theorem Fair.three (h : Fair n r F) (hn : 0 < n) (hr : Dvd.dvd 4 r)
    {x y z : X} (zx : Ne z x) (zy : Ne z y) (xy : Ne x y) :
    Even (test F (fun p => p z /\ p x /\ p y)) := by
  cases h with | intro f hf =>
  rw [<- hf.2.1, test_defect]
  have one (a b c : Prop) :
      ind (a /\ b /\ c) - ind (Not a /\ Not b /\ Not c) =
        2 * ind (a /\ b /\ c) - ind (a /\ b) - ind (a /\ c) - ind (b /\ c)
          + ind a + ind b + ind c - 1 := by
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> norm_num [ha,hb,hc,ind]
  simp only [one, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, <- mul_sum]
  have hx := half_count x (hf.2.2 x)
  have hy := half_count y (hf.2.2 y)
  have hz := half_count z (hf.2.2 z)
  have pair (a b : X) (ne : Ne a b) : Even (univ.sum fun i => ind (f i a /\ f i b)) :=
    by
      have e := even_hits hn hf.1 ne
      convert e using 2
      unfold ind
      split_ifs <;> rfl
  have tx := pair z x zx
  have ty := pair z y zy
  have txy := pair x y xy
  rw [Int.even_iff] at tx ty txy
  rw [Int.even_iff]
  omega

theorem special_degrees (h : Vec (Fin (2*v))) (hn : 0 < n) (hr : Dvd.dvd 4 r)
    (hq : 0 < q) (hL : 0 < L) (fair : Fair n r (extra h : Counts (Label q L v))) :
    ZeroDeg h /\ EvenPairs h := by
  let z : Label q L v := .inl (false,Fin.mk 0 hq,Fin.mk 0 hL)
  constructor
  . intro x
    have ht := fair.two (.inr x) z
    rw [test_extra] at ht
    simpa [z, special, deg, ind, mul_ite] using ht
  . intro x y ne
    have ht := fair.three hn hr (x := .inr x) (y := .inr y) (z := z)
      (by simp [z]) (by simp [z]) (by simpa using ne)
    rw [test_extra] at ht
    simpa [z, special, codeg, ind, mul_ite] using ht

end Young.Eight.Rows
