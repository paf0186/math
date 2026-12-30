import Eight.RowOrientation

/- Young 2612.10047, Section 7. Adjoin the ordinary labels on the first side. -/
namespace Young.Eight.Rows
open Finset
open scoped Classical

variable {q L v n k x C : Nat} {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem antisym_add (a b : Vec X) : antisym (a+b) = antisym a + antisym b := by
  funext p
  simp only [antisym, Pi.add_apply]
  abel

omit [DecidableEq X] in
theorem antisym_sub (a b : Vec X) : antisym (a-b) = antisym a - antisym b := by
  funext p
  simp only [antisym, Pi.sub_apply]
  abel

theorem antisym_basis (p : X -> Prop) : antisym (basis (univ.filter p)) = atom p := by
  have eq (s t : X -> Prop) : univ.filter s = univ.filter t <-> s = t := by
    refine Iff.intro (fun e => ?_) (fun e => by cases e; rfl)
    funext i
    exact propext (by simpa using (Finset.ext_iff.mp e i))
  funext t
  unfold antisym basis atom
  have e : univ.filter p = (univ.filter fun i => Not (t i)) <->
      (fun i => Not (p i)) = t := by
    constructor
    . intro h
      funext i
      have ht := Finset.ext_iff.mp h i
      simp at ht
      simp [ht]
    . intro h
      ext i
      simp [<- h]
  rw [if_congr (eq p t) rfl rfl, if_congr e rfl rfl]

noncomputable def grow (q L : Nat) (S : Finset (Fin (2*v))) : Finset (Label q L v) :=
  univ.filter (special S)

theorem grow_card (S : Finset (Fin (2*v))) : (grow q L S).card = q*L + S.card := by
  have eq : (grow q L S).card =
      univ.sum fun i : Label q L v => if special S i then (1 : Nat) else 0 := by
    rw [<- sum_filter]
    simp [grow]
  rw [eq, Fintype.sum_sum_type]
  simp [Fintype.sum_prod_type, special]
  convert (sum_ite_mem univ S (fun _ => (1 : Nat))).trans (by rw [univ_inter, sum_const]) using 2
  split_ifs <;> rename_i h <;> simp [h]
  simp

theorem grow_insert (S : Finset (Fin (2*v))) (a : Fin (2*v)) :
    grow q L (insert a S) = insert (.inr a) (grow q L S) := by
  ext i
  rcases i with i | i <;> simp [grow,special]

theorem grow_fresh {S : Finset (Fin (2*v))} {l : List (Fin (2*v))} (h : Fresh S l) :
    Fresh (grow q L S) (l.map Sum.inr) := by
  refine And.intro (h.1.map Sum.inr_injective) ?_
  intro a ha
  cases List.mem_map.mp ha with | intro x hx =>
  rw [<- hx.2]
  simpa [grow, special] using h.2 x hx.1

theorem extra_rect (U : Finset (Fin (2*v))) (a r b y : Fin (2*v)) :
    (extra (rect U a r b y) : Counts (Label q L v)) =
    antisym (rect (grow q L U) (.inr a) (.inr r) (.inr b) (.inr y)) := by
  simp only [rect, extra_add, extra_sub, extra_basis, antisym_add, antisym_sub,
    <- grow_insert]
  simp only [grow, antisym_basis]

theorem extra_third (V : Finset (Fin (2*v))) (a r b y c z : Fin (2*v)) :
    (extra (third V a r b y c z) : Counts (Label q L v)) =
    antisym (third (grow q L V) (.inr a) (.inr r) (.inr b) (.inr y) (.inr c) (.inr z)) := by
  simp only [third, extra_sub, extra_rect, grow_insert, antisym_sub]

theorem card_label (h : q*L+v = n) : Fintype.card (Label q L v) = 2*n := by
  simp only [Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

def Last (q L v n k : Nat) (m : Nat) (h : Vec (Fin (2*v))) : Prop :=
  Exists fun t : Nat => t <= 16*m /\ Units n (8*n*B k) t (-extra h : Counts (Label q L v))

theorem last_budget : Budget (Last q L v n k) := by
  constructor
  . cases Fair.zero (n := n) (X := Label q L v) with | intro f hf =>
    exact Exists.intro 0 (And.intro le_rfl (by
      simp only [Units, mul_zero, extra_zero, neg_zero]
      exact Exists.intro f (And.intro hf.1 hf.2.1)))
  . intro i j a b ha hb
    cases ha with | intro s hs =>
    cases hb with | intro t ht =>
    refine Exists.intro (s+t) (And.intro (by have := hs.1; have := ht.1; omega) ?_)
    rw [extra_add, neg_add]
    exact Units.add hs.2 ht.2
  . intro i j a le ha
    cases ha with | intro t ht =>
    exact Exists.intro t (And.intro (ht.1.trans (Nat.mul_le_mul_left _ le)) ht.2)

theorem last_both {t : Nat} (ht : t <= 16) (h : Vec (Fin (2*v)))
    (p : Both (Units n (8*n*B k)) t (extra h : Counts (Label q L v))) :
    Both (Last q L v n k) 1 h := by
  refine And.intro (Exists.intro t (And.intro ht p.2)) (Exists.intro t (And.intro ht ?_))
  rw [<- zero_sub h, extra_sub, extra_zero, zero_sub, neg_neg]
  exact p.1

theorem last (doubles : Doubles C) (cycle : Cycle) (hk : 2 <= k) (pack : Packets x k)
    (odd : Odd n) (hn : 7 <= n) (nx : n <= x) (total : q*L+v = n) (hv : 3 <= v)
    (h : Vec (Fin (2*v))) (pure : Pure v h) (zero : ZeroDeg h) (ev : EvenPairs h) :
    Last q L v n k (C*v^3*mass h) h := by
  have gen := cycle hk pack odd hn nx (card_label total)
  refine doubles hv (by simp; omega) _ last_budget ?_ ?_ h pure zero ev
  . intro U a r b y card fresh
    apply last_both (t := 16) le_rfl
    rw [extra_add, extra_rect, <- antisym_add]
    apply gen.1
    . rw [grow_card]
      omega
    . exact grow_fresh fresh
  . intro V a r b y c z card fresh
    apply last_both (t := 13) (by decide)
    rw [extra_third]
    apply gen.2
    . rw [grow_card]
      omega
    . exact grow_fresh fresh

end Young.Eight.Rows
