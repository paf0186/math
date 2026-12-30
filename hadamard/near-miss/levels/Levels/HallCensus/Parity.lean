module

public import Levels.HallCensus.Pointed
import Mathlib.Tactic

/-! The code enumeration covers any four rows with the indicated
product cut, including any ordering of the four input labels. -/
@[expose] public section
namespace NearMiss.Levels.HallCensus.Marked
open Finset _root_.Levels.DistanceExamples

def top (v : Nat) := univ.filter (fun i : I => atRow v i)
def part (A : M) (R : Finset I) (k : I) :=
  univ.filter fun j => R.prod (fun i => A i j) = R.prod (fun i => A i k)

theorem wt (x : Nat) :
    weight x 20 = (univ.filter fun i : I => x.testBit i.val).card := by
  have aux (n : Nat) : weight x n =
      (range n).sum (fun i => if x.testBit i then 1 else 0) := by
    induction n with
    | zero => simp [weight]
    | succ n ih => rw [weight,ih,sum_range_succ]
  rw [aux,<- Fin.sum_univ_eq_sum_range]
  simp

theorem sorted {R : Finset I} (h : R.card = 4) :
    Exists fun a : I => Exists fun b : I => Exists fun c : I => Exists fun d : I =>
      And (a < b) (And (b < c) (And (c < d) (R = {a,b,c,d}))) := by
  let f := R.orderEmbOfFin h
  refine Exists.intro (f 0) (Exists.intro (f 1) (Exists.intro (f 2)
    (Exists.intro (f 3) (And.intro (f.strictMono (by decide))
      (And.intro (f.strictMono (by decide)) (And.intro (f.strictMono (by decide)) ?_))))))
  have m (i : Fin 4) : Membership.mem R (f i) := R.orderEmbOfFin_mem h i
  apply Eq.symm
  apply eq_of_subset_of_card_le
  . simp [insert_subset_iff,m]
  simp [h,f.injective.eq_iff,card_insert_of_notMem]

private theorem bit_add (i j x : Nat) (h : x < 2^j) :
    Iff ((x + 2^j).testBit i = true) (Or (x.testBit i = true) (i = j)) := by
  rw [Nat.add_comm]
  rcases lt_trichotomy i j with e|e|e
  . simp [Nat.testBit_two_pow_add_gt e,e.ne]
  . subst i
    simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h]
  have b : 2^j * 2 <= (2:Nat)^i := by
    rw [<- pow_succ]
    exact Nat.pow_le_pow_right (by decide) e
  simp [Nat.testBit_lt_two_pow (show 2^j + x < 2^i by omega),
    Nat.testBit_lt_two_pow (show x < 2^i by omega),e.ne']

theorem appears {R : Finset I} {k : I} {h : Array Nat} (hr : R.card = 4)
    (hp : (part (unpack h) R k).card = 4) :
    Exists fun v => And (Membership.mem (marks h) v) (And (top v = R) (pivot v = k.val)) := by
  cases sorted hr with | intro a h1 =>
  cases h1 with | intro b h2 =>
  cases h2 with | intro c h3 =>
  cases h3 with | intro d h4 =>
    have ab := h4.1
    have bc := h4.2.1
    have cd := h4.2.2.1
    have eq := h4.2.2.2
    subst R
    let x := (h[a.val]?.getD 0) ^^^ (h[b.val]?.getD 0) ^^^
      (h[c.val]?.getD 0) ^^^ (h[d.val]?.getD 0)
    let R : Finset I := {a,b,c,d}
    have par (j : I) : R.prod (fun i => (unpack h : M) i j) =
        if x.testBit j.val then -1 else 1 := by
      have m : Not (Membership.mem ({b,c,d} : Finset I) a) := by simp [ab.ne,(ab.trans bc).ne,((ab.trans bc).trans cd).ne]
      have l : Not (Membership.mem ({c,d} : Finset I) b) := by simp [bc.ne,(bc.trans cd).ne]
      rw [show R = insert a (insert b (insert c {d})) from rfl,prod_insert m,prod_insert l,
        prod_insert (by simp [cd.ne]),prod_singleton]
      have aux : forall a b c d : Bool,
          (if a then (-1:Int) else 1) * ((if b then -1 else 1) *
            ((if c then -1 else 1) * (if d then -1 else 1))) =
          (if a ^^ b ^^ c ^^ d then -1 else 1) := by decide
      simp only [x,Nat.testBit_xor,unpack,Matrix.of_apply]
      exact aux _ _ _ _
    have same : part (unpack h) R k = univ.filter (fun j : I => x.testBit j.val = x.testBit k.val) := by
      ext j
      simp only [part,mem_filter,par]
      cases x.testBit j.val <;> cases x.testBit k.val <;> simp
    change (part (unpack h) R k).card = 4 at hp
    rw [same] at hp
    have w : And (Or (weight x 20 = 4) (weight x 20 = 16))
        (x.testBit k.val = decide (weight x 20 = 4)) := by
      rw [wt]
      cases e : x.testBit k.val
      . have z := card_filter_add_card_filter_not (s := (univ : Finset I))
          (fun j => x.testBit j.val = true)
        simp [e] at hp
        simp only [Bool.not_eq_true,card_univ,Fintype.card_fin] at z
        rw [hp] at z
        simp [show (univ.filter fun i : I => x.testBit i.val).card = 16 by omega]
      simp [e] at hp
      simp [hp]
    have t1 : a.val < b.val := ab
    have t2 : b.val < c.val := bc
    have t3 : c.val < d.val := cd
    let mask : Nat := 2^a.val + 2^b.val + 2^c.val + 2^d.val
    refine Exists.intro (mask + (k.val <<< 20)) (And.intro ?_ (And.intro ?_ ?_))
    . unfold marks
      refine List.mem_flatMap.mpr (Exists.intro d.val (And.intro (List.mem_range.mpr d.isLt) ?_))
      refine List.mem_flatMap.mpr (Exists.intro c.val (And.intro (List.mem_range.mpr cd) ?_))
      refine List.mem_flatMap.mpr (Exists.intro b.val (And.intro (List.mem_range.mpr bc) ?_))
      refine List.mem_flatMap.mpr (Exists.intro a.val (And.intro (List.mem_range.mpr ab) ?_))
      unfold choices
      rw [ite_eq_left w.1]
      exact List.mem_map.mpr (Exists.intro k.val (And.intro (List.mem_filter.mpr
        (And.intro (List.mem_range.mpr k.isLt) (beq_iff_eq.mpr w.2))) rfl))
    . ext i
      unfold top
      rw [mem_filter]
      simp only [mem_univ,true_and,atRow,mem_insert,mem_singleton]
      have aux : forall a b c d i : I, a < b -> b < c -> c < d ->
          Iff ((2^a.val + 2^b.val + 2^c.val + 2^d.val : Nat).testBit i.val = true)
            (Or (i = a) (Or (i = b) (Or (i = c) (i = d)))) := by
        intro a b c d i hab hbc hcd
        have bound {x y : I} (e : x < y) : (2:Nat)^x.val * 2 <= 2^y.val := by
          rw [<- pow_succ]
          exact Nat.pow_le_pow_right (by decide) e
        have pos : 0 < (2:Nat)^a.val := by positivity
        have h1 := bound hab
        have h2 := bound hbc
        have h3 := bound hcd
        rw [bit_add _ d.val _ (by omega),bit_add _ c.val _ (by omega),
          bit_add _ b.val _ (by omega),Nat.testBit_two_pow]
        simp only [decide_eq_true_eq,Fin.ext_iff]
        tauto
      have bound : mask < 2^20 := by
        have bnd {x : I} {j : Nat} (e : x.val <= j) : (2:Nat)^x.val <= 2^j :=
          Nat.pow_le_pow_right (by decide) e
        have h1 := bnd (x := a) (j := 16) (by omega)
        have h2 := bnd (x := b) (j := 17) (by omega)
        have h3 := bnd (x := c) (j := 18) (by omega)
        have h4 := bnd (x := d) (j := 19) (by omega)
        unfold mask
        omega
      have e : (mask + (k.val <<< 20)) % 2^20 = mask := by
        rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt bound]
      have z := Nat.testBit_mod_two_pow (mask + (k.val <<< 20)) 20 i.val
      rw [e,decide_eq_true i.isLt,Bool.true_and] at z
      rw [<- z]
      exact aux a b c d i ab bc cd
    unfold pivot mask
    have h1 : 2^a.val <= (2:Nat)^16 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2^b.val <= (2:Nat)^17 := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2^c.val <= (2:Nat)^18 := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2^d.val <= (2:Nat)^19 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by decide),
      Nat.div_eq_of_lt (by omega),zero_add]

end NearMiss.Levels.HallCensus.Marked
