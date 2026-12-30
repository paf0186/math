import Pairing.Components

namespace Young.Witness

private theorem product_read {C L : Type} [Fintype C] [DecidableEq C] [Fintype L]
    (v : C -> L -> Real) (test : C -> Finset L)
    (unit : forall i l, Membership.mem (unitary Real) (v i l))
    (dual : forall i j, (test i).prod (v j) = if i = j then -1 else 1) :
    Fintype.card C <= Fintype.card L := by
  classical
  let P (f : C -> Bool) (l : L) := Finset.univ.prod (fun j => if f j then v j l else 1)
  have read (f : C -> Bool) (i : C) : (test i).prod (P f) = if f i then -1 else 1 := by
    unfold P
    rw [Finset.prod_comm]
    have value (j : C) : (test i).prod (fun l => if f j then v j l else 1) =
        if i = j then (if f j then -1 else 1) else 1 := by
      cases h : f j <;> simp [dual]
    simp_rw [value]
    simp
  have pm (f : C -> Bool) (l : L) : Or (P f l = 1) (P f l = -1) := by
    apply Unitary.mem_iff_eq_one_or_eq_neg_one.mp
    apply Submonoid.prod_mem
    intro j _
    split
    case isTrue => exact unit j l
    case isFalse => exact (unitary Real).one_mem
  let enc (f : C -> Bool) (l : L) := decide (P f l = 1)
  have inj : Function.Injective enc := by
    intro f g h
    have he : P f = P g := by
      funext l
      have hl := congrFun h l
      unfold enc at hl
      rcases pm f l with hf | hf <;> rcases pm g l with hg | hg <;> simp_all only <;>
        norm_num at *
    funext i
    have hi := (read f i).symm.trans ((congrArg (test i).prod he).trans (read g i))
    cases hf : f i <;> cases hg : g i <;> simp [hf, hg] at hi <;> norm_num at *
  have hc := Fintype.card_le_of_injective enc inj
  simpa only [Fintype.card_fun, Fintype.card_bool, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    using hc

theorem odd_product {J : Type} (s : Finset J) (f : J -> Real)
    (unit : forall i, Membership.mem (unitary Real) (f i))
    {k : Nat} (size : s.card = 2 * (2 * k + 1)) (zero : s.sum f = 0) :
    s.prod f = -1 := by
  classical
  have sum (i : J) : f i = 1 - 2 * (if f i = -1 then (1 : Real) else 0) := by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (unit i) with h | h <;> norm_num [h]
  have prod (i : J) : f i = if f i = -1 then (-1 : Real) else 1 := by
    rcases Unitary.mem_iff_eq_one_or_eq_neg_one.mp (unit i) with h | h <;> norm_num [h]
  have count : (s.filter (fun j => f j = -1)).card = 2 * k + 1 := by
    have eq := (Finset.sum_congr (show s = s from rfl) (fun i _ => sum i)).symm.trans zero
    rw [Finset.sum_sub_distrib, Finset.sum_const, <- Finset.mul_sum, Finset.sum_boole,
      nsmul_eq_mul, size] at eq
    push_cast at eq
    apply Nat.cast_injective (R := Real)
    push_cast
    linarith
  refine (Finset.prod_congr rfl (fun i _ => prod i)).trans ?_
  rw [<- Finset.prod_filter, Finset.prod_const, count, pow_add, pow_mul]
  norm_num

/-- The test for i omits z. Reserve z to record the base component. -/
theorem card_le_of_products {C L : Type} [Finite C] [Fintype L] [DecidableEq L]
    (z : L) (v : C -> L -> Real) (test : C -> Finset L)
    (unit : forall i l, Membership.mem (unitary Real) (v i l))
    (omitZ : forall i, Not (Membership.mem (test i) z))
    (dual : forall i j, Not (i = j) -> (test i).prod (v i) * (test i).prod (v j) = -1) :
    Nat.card C <= Fintype.card L := by
  classical
  let _ := Fintype.ofFinite C
  rw [Nat.card_eq_fintype_card]
  cases isEmpty_or_nonempty C with
  | inl empty => simp
  | inr nonempty =>
    let r : C := Classical.choice nonempty
    let code (j : C) (l : L) :=
      if l = z then (if j = r then (-1 : Real) else 1) else v j l * v r l
    let mask (i : C) := if i = r then ({z} : Finset L) else test i
    apply product_read code mask
    case unit =>
      intro i l
      unfold code
      split
      case isTrue => split <;> constructor <;> simp
      case isFalse => exact Submonoid.mul_mem _ (unit i l) (unit r l)
    case dual =>
      intro i j
      by_cases hi : i = r
      case pos => simp [mask, hi, code, eq_comm]
      case neg =>
        have eq : (mask i).prod (code j) = (test i).prod (v j) * (test i).prod (v r) := by
          rw [show mask i = test i from ite_eq_right hi, <- Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun l hl => ?_)
          have ne : Not (l = z) := fun h => omitZ i (by rwa [<- h])
          simp [code, ne]
        rw [eq]
        have ref := dual i r hi
        by_cases hj : i = j
        case pos => subst j; simpa using ref
        case neg =>
          rw [ite_eq_right hj]
          have sq : (test i).prod (v i) * (test i).prod (v i) = 1 := by
            rw [<- Finset.prod_mul_distrib]
            exact Finset.prod_eq_one (fun l _ => by simpa using (unit i l).1)
          calc
            _ = ((test i).prod (v i) * (test i).prod (v j)) *
                ((test i).prod (v i) * (test i).prod (v r)) := by
                  rw [mul_mul_mul_comm, sq, one_mul]
            _ = 1 := by rw [dual i j hj, ref]; norm_num

end Young.Witness
