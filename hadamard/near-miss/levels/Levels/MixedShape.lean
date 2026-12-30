module

public import NearMiss.Threshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The possible supports at the mixed boundary. -/
@[expose] public section

namespace Levels.Mixed

open NearMiss NearMiss.Cutoff Finset

variable {n : Nat} {X : Mat n}

def edge {Index : Type*} (a b i j : Index) : Prop :=
  (Or (And (i = a) (j = b)) (And (i = b) (j = a)))

instance {Index : Type*} [DecidableEq Index] (a b i j : Index) : Decidable (edge a b i j) :=
  inferInstanceAs (Decidable (Or (And _ _) (And _ _)))

theorem edge_comm {Index : Type*} (a b i j : Index) : (Iff (edge a b i j) (edge a b j i)) := by
  unfold edge
  tauto

theorem sum_edge {Index : Type*} [Fintype Index] [DecidableEq Index] {a b : Index} (hab : (Ne a b))
    (i : Index) (c : Int) :
    (univ.sum (fun j => if edge a b i j then c else 0)) = if (Or (i = a) (i = b)) then c else 0 := by
  by_cases ha : i = a
  . subst i
    simp [edge, hab]
  by_cases hb : i = b
  . subst i
    simp [edge, hab.symm]
  simp [edge, ha, hb]

structure PairShape (X : Mat n) (s : Finset (Fin n)) (a b : Fin n) : Prop where
  card : s.card = 2
  ne : (Ne a b)
  same : (Iff (Membership.mem s a) (Membership.mem s b))
  abs_defect : (forall i j, |defect X i j| = base s i j + if edge a b i j then 4 else 0)

theorem card_compl_pair {s : Finset (Fin n)} (hs : s.card = 2) :
    (((compl s).card : Nat) : Int) = (n : Int) - 2 := by
  have h := card_add_card_compl s
  rw [Fintype.card_fin, hs] at h
  omega

private theorem base_row (s : Finset (Fin n)) (i : Fin n) (c : Int) :
    (univ.sum (fun j => if base s i j = 2 then c else 0)) =
      if (Membership.mem s i) then ((compl s).card : Int) * c else (s.card : Int) * c := by
  by_cases hi : (Membership.mem s i)
  . rw [ite_eq_left hi]
    simp only [base, hi, true_iff]
    have eq (j : Fin n) : (if (if (Membership.mem s j) then (0 : Int) else 2) = 2 then c else 0) =
        if (Membership.mem (compl s) j) then c else 0 := by by_cases hj : (Membership.mem s j) <;> simp [hj]
    simp_rw [eq]
    rw [sum_ite_mem_eq, sum_const, nsmul_eq_mul]
  . rw [ite_eq_right hi]
    have eq (j : Fin n) : (if base s i j = 2 then c else 0) =
        if (Membership.mem s j) then c else 0 := by by_cases hj : (Membership.mem s j) <;> simp [base, hi, hj]
    simp_rw [eq]
    rw [sum_ite_mem_eq, sum_const, nsmul_eq_mul]

private theorem base_energy (s : Finset (Fin n)) :
    (univ.sum (fun i => (univ.sum (fun j => base s i j ^ 2)))) = 8 * (s.card : Int) * ((n : Int) - s.card) := by
  have row (i : Fin n) : (univ.sum (fun j => base s i j ^ 2)) =
      if (Membership.mem s i) then ((compl s).card : Int) * 4 else (s.card : Int) * 4 := by
    rw [<- base_row]
    apply sum_congr rfl
    intro j _
    unfold base
    split <;> norm_num
  simp_rw [row]
  rw [<- sum_add_sum_compl s]
  rw [sum_congr rfl (fun i hi => ite_eq_left hi),
      sum_congr rfl (fun i hi => ite_eq_right (mem_compl.mp hi))]
  simp only [sum_const, nsmul_eq_mul]
  have hc := card_add_card_compl s
  rw [Fintype.card_fin] at hc
  rw [show ((compl s).card : Int) = (n : Int) - s.card by omega]
  ring

private def excess (X : Mat n) (s : Finset (Fin n)) (i j : Fin n) : Int :=
  defect X i j ^ 2 - base s i j ^ 2

private theorem excess_symm (s : Finset (Fin n)) (i j : Fin n) :
    excess X s i j = excess X s j i := by
  simp only [excess, defect_comm X i j]
  unfold base
  simp only [iff_comm (a := (Membership.mem s i))]

private theorem excess_cases {s : Finset (Fin n)} (hs : Partition X s) (i j : Fin n) :
    (Or (excess X s i j = 0) (16 <= excess X s i j)) := by
  have hm := hs.dots i j
  have ha := abs_nonneg (defect X i j)
  have hd : (Dvd.dvd 4 (|defect X i j| - base s i j)) := by
    rcases abs_choice (defect X i j) with h | h <;> rw [h]
    . exact hm
    . have hbase : (Or (base s i j = 0) (base s i j = 2)) := by unfold base; split <;> simp
      rcases hbase with e | e <;> (rw [e] at hm; rw [e]) <;> omega
  rw [excess, <- sq_abs (defect X i j)]
  have hb : (Or (base s i j = 0) (base s i j = 2)) := by unfold base; split <;> simp
  by_cases he : |defect X i j| = base s i j
  . exact Or.inl (by rw [he, sub_self])
  right
  have hge : base s i j + 4 <= |defect X i j| := by rcases hb with e | e <;> omega
  have hn : 0 <= base s i j := by omega
  nlinarith [mul_nonneg (show 0 <= |defect X i j| - base s i j - 4 by omega)
    (show 0 <= |defect X i j| + base s i j + 4 by omega)]

private theorem excess_dvd {s : Finset (Fin n)} (hs : Partition X s) (i j : Fin n) :
    (Dvd.dvd 16 (excess X s i j)) := by
  have witness := hs.dots i j
  cases witness
  rename_i k hk
  refine Exists.intro (k * (k + base s i j / 2)) ?_
  have hb : (Or (base s i j = 0) (base s i j = 2)) := by unfold base; split <;> simp
  rcases hb with h | h <;> rw [h] at hk <;> rw [excess, h] <;>
    have he : defect X i j = base s i j + 4 * k := by omega
  all_goals rw [he, h]; norm_num; ring

private theorem excess_total (hx : IsSign X) (s : Finset (Fin n)) :
    (univ.sum (fun i => (univ.sum (fun j => excess X s i j)))) = E X - 8 * (s.card : Int) * ((n : Int) - s.card) := by
  simp only [excess, sum_sub_distrib, E_defect hx, base_energy]

private theorem symmetric_dvd {f : Fin n -> Fin n -> Int}
    (hs : (forall i j, f i j = f j i)) (hz : (forall i, f i i = 0)) (hd : (forall i j, (Dvd.dvd 16 (f i j)))) :
    (Dvd.dvd 32 (univ.sum (fun i => (univ.sum (fun j => f i j))))) := by
  let upper (i j : Fin n) := if i < j then f i j else 0
  have hsplit (i j : Fin n) : f i j = upper i j + upper j i := by
    rcases lt_trichotomy i j with h | h | h
    . simp [upper, h, not_lt_of_gt h]
    . subst j
      simp [upper, hz]
    . simp [upper, h, not_lt_of_gt h, hs i j]
  have he : (univ.sum (fun i => (univ.sum (fun j => f i j)))) = (univ.sum (fun i => (univ.sum (fun j => upper i j)))) + (univ.sum (fun i => (univ.sum (fun j => upper i j)))) := by
    conv_lhs => simp only [hsplit]
    simp only [sum_add_distrib]
    congr 1
    exact sum_comm
  rw [he]
  have hu : (Dvd.dvd 16 (univ.sum (fun i => (univ.sum (fun j => upper i j))))) := by
    apply dvd_sum
    intro i _
    apply dvd_sum
    intro j _
    unfold upper
    split
    . exact hd i j
    . simp
  omega

theorem boundary_card (hx : IsSign X) (h4 : (Dvd.dvd 4 n)) (hn : 12 <= n)
    (he : E X = 16 * (n : Int)) {s : Finset (Fin n)} (hs : Partition X s) :
    (Or (s.card = 0) (s.card = 2)) := by
  have mod := symmetric_dvd (excess_symm (X := X) s)
    (fun i => by simp [excess, defect_self hx, base]) (excess_dvd hs)
  rw [excess_total hx, he] at mod
  have le : (8 * (s.card : Int) * ((n : Int) - s.card)) <= 16 * (n : Int) := by
    have h := sum_nonneg (s := (univ : Finset (Fin n))) fun i _ =>
      sum_nonneg (s := (univ : Finset (Fin n))) fun j _ =>
        show 0 <= excess X s i j by rcases excess_cases hs i j with e | e <;> omega
    rw [excess_total hx, he] at h
    omega
  have hsmall := hs.small
  have cardle : s.card <= 3 := by
    by_contra! h
    have h1 : 0 <= (s.card : Int) - 4 := by omega
    have h2 : 0 <= (n : Int) - s.card - 4 := by omega
    nlinarith [mul_nonneg h1 h2]
  have h8 : (Dvd.dvd (4 : Int) (n : Int)) := by exact_mod_cast h4
  have witness := h8
  cases witness
  rename_i k hk
  rcases (show (Or (s.card = 0) (Or (s.card = 1) (Or (s.card = 2) (s.card = 3)))) by omega)
    with h | h | h | h
  . exact Or.inl h
  . rw [h] at mod
    push_cast at mod
    omega
  . exact Or.inr h
  . rw [h] at mod
    push_cast at mod
    omega

theorem boundary_shape (hx : IsSign X) (he : E X = 16 * (n : Int))
    {s : Finset (Fin n)} (hs : Partition X s) (hc : s.card = 2) :
    (Exists fun a => Exists fun b => PairShape X s a b) := by
  have ht : (univ.sum (fun i => (univ.sum (fun j => excess X s i j)))) = 32 := by
    rw [excess_total hx, he, hc]
    push_cast
    ring
  have witness : (Exists fun a => Exists fun b => (Ne (excess X s a b) 0)) := by
    by_contra! h
    simp [h] at ht
  cases witness
  rename_i a witness
  cases witness
  rename_i b hab
  have hn : (Ne a b) := by
    intro e
    subst b
    simp [excess, defect_self hx, base] at hab
  have hbound : (forall i j, 0 <= excess X s i j) := by
    intro i j
    rcases excess_cases hs i j with e | e <;> omega
  let f (i j : Fin n) := excess X s i j - if edge a b i j then 16 else 0
  have hnon : (forall i j, 0 <= f i j) := by
    intro i j
    unfold f
    split
    . rename_i h
      rcases h with h | h
      . rw [h.1,h.2]
        rcases excess_cases hs a b with e | e <;> omega
      . rw [h.1,h.2,excess_symm s b a]
        rcases excess_cases hs a b with e | e <;> omega
    . simpa using hbound i j
  have hzero : (univ.sum (fun i => (univ.sum (fun j => f i j)))) = 0 := by
    have hind (i : Fin n) : (if (Or (i = a) (i = b)) then (16 : Int) else 0) =
        (if (Membership.mem ({a,b} : Finset (Fin n)) i) then 16 else 0) := by simp
    simp only [f, sum_sub_distrib, ht, sum_edge hn]
    simp_rw [hind]
    rw [sum_ite_mem_eq, sum_pair hn]
    decide
  have hentry (i j : Fin n) : excess X s i j = if edge a b i j then 16 else 0 := by
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (fun j _ => hnon i j))).mp hzero i (mem_univ i)
    have he' := (sum_eq_zero_iff_of_nonneg (fun j _ => hnon i j)).mp hz j (mem_univ j)
    exact sub_eq_zero.mp he'
  have hsame : (Iff (Membership.mem s a) (Membership.mem s b)) := by
    by_contra hn'
    have hh := hentry a b
    have hb := hs.dots a b
    simp [edge, excess, base, hn'] at hh hb
    have hn0 := abs_nonneg (defect X a b)
    have hge : (Or (6 <= |defect X a b|) (|defect X a b| = 2)) := by
      rcases abs_choice (defect X a b) with e | e <;> omega
    rcases hge with h | h
    . nlinarith [sq_abs (defect X a b)]
    . nlinarith [sq_abs (defect X a b)]
  refine Exists.intro a (Exists.intro b (PairShape.mk hc hn hsame ?_))
  intro i j
  have hh := hentry i j
  unfold excess at hh
  have hp := abs_nonneg (defect X i j)
  by_cases h : edge a b i j
  . have hb : base s i j = 0 := by
      rcases h with h | h <;> rw [h.1,h.2]
      . simp [base, hsame]
      . simp [base, hsame.symm]
    rw [ite_eq_left h, hb] at hh
    rw [ite_eq_left h, hb]
    have hz : (|defect X i j| - 4) * (|defect X i j| + 4) = 0 := by
      nlinarith [sq_abs (defect X i j)]
    rcases mul_eq_zero.mp hz with e | e <;> omega
  rw [ite_eq_right h, add_zero]
  have hb : 0 <= base s i j := by unfold base; split <;> decide
  simp only [ite_eq_right h] at hh
  have hz : (|defect X i j| - base s i j) * (|defect X i j| + base s i j) = 0 := by
    nlinarith [sq_abs (defect X i j)]
  rcases mul_eq_zero.mp hz with e | e <;> omega

variable {s : Finset (Fin n)} {a b : Fin n}

theorem PairShape.cross (h : PairShape X s a b) {i j : Fin n}
    (hc : (Not (Iff (Membership.mem s i) (Membership.mem s j)))) : |defect X i j| = 2 := by
  have hn : (Not (edge a b i j)) := by
    intro he
    rcases he with he | he <;> rw [he.1, he.2] at hc
    . exact hc h.same
    . exact hc h.same.symm
  simp [h.abs_defect, base, hc, hn]

theorem PairShape.within (h : PairShape X s a b) {i j : Fin n}
    (hc : (Iff (Membership.mem s i) (Membership.mem s j))) : |defect X i j| = if edge a b i j then 4 else 0 := by
  simp [h.abs_defect, base, hc]

private theorem PairShape.sum_pow (h : PairShape X s a b) (i : Fin n) (p : Nat)
    (hp : (Ne p 0)) :
    (univ.sum (fun j => |defect X i j| ^ p)) =
      (if (Membership.mem s i) then ((compl s).card : Int) * (2 : Int)^p else (s.card : Int) * (2 : Int)^p) +
      if (Or (i = a) (i = b)) then (4 : Int)^p else 0 := by
  have point (j : Fin n) : |defect X i j| ^ p =
      (if base s i j = 2 then (2 : Int)^p else 0) +
        if edge a b i j then (4 : Int)^p else 0 := by
    by_cases hc : (Iff (Membership.mem s i) (Membership.mem s j))
    . rw [h.within hc]
      by_cases he : edge a b i j <;> simp [base, hc, he, zero_pow hp]
    . have hn : (Not (edge a b i j)) := by
        intro he
        rcases he with he | he <;> rw [he.1, he.2] at hc
        . exact hc h.same
        . exact hc h.same.symm
      simp [h.cross hc, base, hc, hn]
  simp_rw [point]
  rw [sum_add_distrib, base_row, sum_edge h.ne]

theorem PairShape.row_energy (h : PairShape X s a b) {i : Fin n} (hi : (Membership.mem s i)) :
    (univ.sum (fun j => defect X i j ^ 2)) = 4 * ((n : Int) - 2) +
      if (Or (i = a) (i = b)) then 16 else 0 := by
  simpa [sq_abs, hi, card_compl_pair h.card, mul_comm] using h.sum_pow i 2 (by decide)

theorem PairShape.row_abs_off (h : PairShape X s a b) {i : Fin n} (hi : (Not (Membership.mem s i))) :
    (univ.sum (fun j => |defect X i j|)) = 4 + if (Or (i = a) (i = b)) then 4 else 0 := by
  simpa [hi, h.card] using h.sum_pow i 1 (by decide)

end Levels.Mixed
