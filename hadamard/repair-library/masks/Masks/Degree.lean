import Masks.PackScales
import Mathlib.Tactic.Linarith

/-! Cover the graph by nested rectangles selected by degree thresholds. -/
namespace Masks.Degree
open Finset
variable {n : Nat} (M : Mask n)

def swap (M : Mask n) : Mask n := M.image Prod.swap

@[simp] theorem mem_swap {p : Cell n} :
    Membership.mem (swap M) p <-> Membership.mem M p.swap := by
  constructor
  . intro h
    cases mem_image.mp h
    rename_i q hq
    rw [<- hq.2]
    exact hq.1
  . intro h
    exact mem_image.mpr (Exists.intro p.swap (And.intro h rfl))

@[simp] theorem swap_swap : swap (swap M) = M := by ext; simp

@[simp] theorem swap_card : (swap M).card = M.card :=
  card_image_of_injective _ Prod.swap_injective

def degree (i : Fin n) := (M.filter (fun p => p.1 = i)).card

def high (r : Nat) : Finset (Fin n) :=
  if n <= r then univ else univ.filter fun i => M.card < r * degree M i

theorem high_card (r : Nat) : (high M r).card <= r := by
  by_cases hn : n <= r
  . simp [high, hn]
  by_cases he : M.card = 0
  . simp [high, hn, card_eq_zero.mp he, degree]
  have h : (high M r).card * M.card <= r * M.card := by
    calc
      _ = (high M r).sum (fun _ => M.card) := by simp
      _ <= (high M r).sum (fun i => r * degree M i) := by
        apply sum_le_sum
        intro i hi
        unfold high at hi
        rw [ite_eq_right hn] at hi
        exact (mem_filter.mp hi).2.le
      _ <= _ := by
        rw [<- mul_sum]
        apply Nat.mul_le_mul_left
        unfold degree
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_filter_le _ _
  exact Nat.le_of_mul_le_mul_right h (by omega)

def box (r : Nat) : Mask n := M.filter fun p =>
  Membership.mem (high M r) p.1 /\ Membership.mem (high (swap M) r) p.2

def strip (r : Nat) : Mask n :=
  (box M (2*r)).filter fun p => Not (Membership.mem (high M r) p.1)

theorem box_subset (r : Nat) : box M r <= (high M r).product (high (swap M) r) :=
  fun _ h => mem_product.mpr (mem_filter.mp h).2

theorem box_card (r : Nat) : (box M r).card <= r^2 := by
  apply le_trans (card_le_card (box_subset M r))
  exact (card_product _ _).le.trans (by
    rw [sq]
    exact Nat.mul_le_mul (high_card M r) (high_card (swap M) r))

theorem strip_le (r : Nat) : strip M r <= M :=
  fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1

theorem strip_degree (r : Nat) (i : Fin n) :
    2 * r * degree (strip M r) i <= 2 * M.card := by
  by_cases hi : Membership.mem (high M r) i
  . have hz : degree (strip M r) i = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := mem_filter.mp hp
      exact (mem_filter.mp h.1).2 (by rw [h.2]; exact hi)
    simp [hz]
  have hc : r * degree M i <= M.card := by
    unfold high at hi
    split at hi
    . simp at hi
    . simpa using hi
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ hc
  exact Nat.mul_le_mul_left r (card_le_card (filter_subset_filter _ (strip_le M r)))

theorem step (r : Nat) :
    (box M (2*r)).card <= (box M r).card + ((strip M r).card + (strip (swap M) r).card) := by
  have h : box M (2*r) <= max (box M r) (max (strip M r) (swap (strip (swap M) r))) := by
    intro p hp
    have hm := mem_filter.mp hp
    apply mem_union.mpr
    by_cases hr : Membership.mem (high M r) p.1
    . by_cases hc : Membership.mem (high (swap M) r) p.2
      . exact Or.inl (mem_filter.mpr (And.intro hm.1 (And.intro hr hc)))
      . refine Or.inr (mem_union.mpr (Or.inr ((mem_swap _).mpr
          (mem_filter.mpr (And.intro ?_ hc)))))
        apply mem_filter.mpr
        simp only [mem_swap, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, swap_swap]
        exact And.intro hm.1 hm.2.symm
    . exact Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr (And.intro hp hr))))
  apply le_trans (card_le_card h)
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add_left
  rw [<- swap_card (strip (swap M) r)]
  exact card_union_le _ _

theorem cover (r J : Nat) (hJ : n <= bandRadius r J) :
    M.card <= r^2 + (range J).sum (fun j =>
      (strip M (bandRadius r j)).card + (strip (swap M) (bandRadius r j)).card) := by
  have he : box M (bandRadius r J) = M := by simp [box, high, hJ]
  conv_lhs => rw [<- he]
  clear he hJ
  induction J with
  | zero => simpa [bandRadius] using box_card M r
  | succ J ih =>
    rw [sum_range_succ, <- add_assoc]
    have he : bandRadius r (J+1) = 2 * bandRadius r J := by
      unfold bandRadius
      rw [pow_succ]; ring
    rw [he]
    exact (step M _).trans (Nat.add_le_add_right ih _)

end Masks.Degree
