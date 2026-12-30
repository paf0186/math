import PrimeOrders.Intervals

open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders

/-- Integer start of a right-closed interval with Young's primes. -/
def base (h n : Nat) : Nat := h*(n/h) - (4*h+1)

def cls (q n : Nat) : Nat := (2*n-1)%q

def reduced (q : Nat) := (range q).filter (fun a => Nat.Coprime a q)

theorem inReduced {q n : Nat} (dy : Dyadic q) (hn : 1 <= n) :
    Membership.mem (reduced q) (cls q n) := by
  refine dy.elim fun k eq => ?_
  subst q
  have odd : Odd (2*n-1) := by rw [Nat.odd_iff]; omega
  have cop := (Nat.coprime_two_right.mpr odd).pow_right k
  refine mem_filter.mpr (And.intro (mem_range.mpr (Nat.mod_lt _ (by positivity))) ?_)
  unfold cls Nat.Coprime
  rw [<- Nat.gcd_rec]
  exact cop.symm

theorem spill {X q a t h v : Nat} (last : t+v+h <= 4*X) :
    theta q a (t+v) h <= theta q a t h + v*Real.log (4*X : Nat) := by
  let P := fun p : Nat => And p.Prime (Nat.ModEq q p a)
  let f := fun p : Nat => Real.log p
  let A := (Ioc t (t+h)).filter P
  let B := Ioc (t+h) (t+h+v)
  have sub : LE.le ((Ioc (t+v) (t+v+h)).filter P) (max A B) := by
    intro p hp
    have m := mem_filter.mp hp
    have b := mem_Ioc.mp m.1
    by_cases pv : p <= t+h
    . exact mem_union_left _ (mem_filter.mpr (And.intro (mem_Ioc.mpr (by omega)) m.2))
    . exact mem_union_right _ (mem_Ioc.mpr (by omega))
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro p pa pb
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp pa).1).2) (mem_Ioc.mp pb).1
  have cost : B.sum f <= v*Real.log (4*X : Nat) := by
    have card : B.card = v := by simp [B, Nat.card_Ioc]
    rw [<- card, <- nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro p hp
    have m := mem_Ioc.mp hp
    exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega))
      (by exact_mod_cast (show p <= 4*X by omega))
  have bd : theta q a (t+v) h <= (max A B).sum f :=
    sum_le_sum_of_subset_of_nonneg sub (by
      intro p hp _
      change 0 <= Real.log (p : Real)
      apply Real.log_nonneg
      have pos : 1 <= p := by
        rcases mem_union.mp hp with m | m
        . have := (mem_Ioc.mp (mem_filter.mp m).1).1
          omega
        . have := (mem_Ioc.mp m).1
          omega
      exact_mod_cast pos)
  rw [sum_union dis] at bd
  exact bd.trans (add_le_add le_rfl cost)

def weak (X q h : Nat) : Finset Nat :=
  (Icc X (2*X)).filter fun n =>
    theta q (cls q n) (base h n) h < (h : Real) / Nat.totient q / 2

def address (q h : Nat) (p : Prod Nat Nat) : Prod Nat (Prod Nat Nat) :=
  (cls q p.1, p.1%h, base h p.1 + p.2)

theorem geometry {X h n v : Nat} (hp : 0 < h) (size : 100*h <= X)
    (hn : Membership.mem (Icc X (2*X)) n) (hv : v < h) :
    And (Membership.mem (starts X) (base h n + v))
      (And (base h n + v + h <= 4*X) (base h n + (4*h+1) = h*(n/h))) := by
  have b := mem_Icc.mp hn
  have rem := Nat.mod_lt n hp
  have eq := Nat.div_add_mod n h
  unfold starts base
  rw [mem_Icc]
  omega

theorem address_inj {X q h L : Nat} (hp : 0 < h) (size : 100*h <= X) (lh : L <= h) :
    Set.InjOn (address q h) (SProd.sprod (weak X q h) (range L) : Finset (Prod Nat Nat)) := by
  intro p pm r rm eq
  have m := mem_product.mp pm
  have u := mem_product.mp rm
  have pv := lt_of_lt_of_le (mem_range.mp m.2) lh
  have rv := lt_of_lt_of_le (mem_range.mp u.2) lh
  have e1 := (geometry hp size (mem_filter.mp m.1).1 pv).2.2
  have e2 := (geometry hp size (mem_filter.mp u.1).1 rv).2.2
  have y := congrArg (fun z => z.2.2) eq
  have z := congrArg (fun z => z.2.1) eq
  simp only [address] at y z
  have same : p.1/h = r.1/h := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    . have := Nat.mul_le_mul_left h lt
      rw [Nat.mul_succ] at this
      omega
    . have := Nat.mul_le_mul_left h gt
      rw [Nat.mul_succ] at this
      omega
  have nd := Nat.div_add_mod p.1 h
  have nd' := Nat.div_add_mod r.1 h
  rw [same] at e1 nd
  apply Prod.ext <;> omega


def core (X : Nat) := Icc ((X+2)/3) (3*X-1)

def GridSI (X q h : Nat) (B : Real) : Prop :=
  forall a : Nat, a < q -> Nat.Coprime a q ->
    (core X).sum (fun n => (theta q a n h - (h : Real) / Nat.totient q)^2)
      <= B * X * h

theorem restrictStarts {X q h : Nat} {B : Real} (s : Sliding X q h B) :
    GridSI X q h B := by
  intro a aq co
  apply le_trans _ (s a aq co)
  apply sum_le_sum_of_subset_of_nonneg
  . intro n hn
    have := mem_Icc.mp hn
    exact mem_Icc.mpr (by omega)
  . intros
    exact sq_nonneg _

theorem weak_energy {X q h L : Nat} {B : Real} (dy : Dyadic q)
    (hp : 0 < h) (size : 100*h <= X) (lh : L <= h)
    (room : L*Real.log (4*X : Nat) <= (h : Real) / Nat.totient q / 4)
    (bp : 0 <= B) (s : GridSI X q h B) :
    ((weak X q h).card : Real) * L * ((h : Real) / Nat.totient q / 4)^2
      <= (q : Real) * (h * (B * X * h)) := by
  let mu := (h : Real) / Nat.totient q
  let S := SProd.sprod (weak X q h) (range L)
  let T := SProd.sprod (reduced q) (SProd.sprod (range h) (core X))
  let cost := fun z : Prod Nat (Prod Nat Nat) => (theta q z.1 z.2.2 h - mu)^2
  have step : S.sum (fun _ => (mu/4)^2) <= T.sum cost := by
    apply sum_le_sum_of_injOn (address q h) (address_inj hp size lh)
    . intro z hz
      refine (mem_image.mp hz).elim fun p pm => ?_
      rw [<- pm.2]
      have m := mem_product.mp pm.1
      have b := mem_Icc.mp (mem_filter.mp m.1).1
      have pv := lt_of_lt_of_le (mem_range.mp m.2) lh
      refine mem_product.mpr (And.intro (inReduced dy (by omega))
        (mem_product.mpr (And.intro (mem_range.mpr (Nat.mod_lt p.1 hp)) ?_)))
      have eq := Nat.div_add_mod p.1 h
      have rem := Nat.mod_lt p.1 hp
      change Membership.mem (core X) (base h p.1 + p.2)
      unfold core base
      rw [mem_Icc]
      omega
    . intro p pm
      have m := mem_product.mp pm
      have b := mem_filter.mp m.1
      have pv := mem_range.mp m.2
      have last := (geometry hp size b.1 (pv.trans_le lh)).2.1
      have lg : 0 <= Real.log (4*X : Nat) :=
        Real.log_nonneg (by exact_mod_cast (show 1 <= 4*X by omega))
      have shift := (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr pv.le) lg).trans room
      have small := (spill (a := cls q p.1) (q := q) last).trans
        (add_le_add b.2.le shift)
      change (mu/4)^2 <= (theta q (cls q p.1) (base h p.1 + p.2) h - mu)^2
      have lo : 0 <= mu/4 := by unfold mu; positivity
      rw [sq_le_sq]
      apply le_trans (le_of_eq (abs_of_nonneg lo))
      apply le_trans _ (neg_le_abs _)
      unfold mu
      linarith only [small]
    . intros
      exact sq_nonneg _
  have tot : T.sum cost <= (q : Real) * (h * (B * X * h)) := by
    calc
      _ <= (reduced q).sum (fun _ => (h : Real)*(B*X*h)) := by
        unfold T
        rw [sum_product]
        apply sum_le_sum
        intro a ha
        have am := mem_filter.mp ha
        rw [sum_product]
        calc
          _ <= (range h).sum (fun _ => B*X*h) := by
            apply sum_le_sum
            intro i _
            exact s a (mem_range.mp am.1) am.2
          _ = _ := by simp
      _ <= _ := by
        rw [sum_const, nsmul_eq_mul]
        have card : (reduced q).card <= q :=
          (card_le_card (filter_subset _ _)).trans (card_range q).le
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)
  simp only [S, sum_const, card_product, card_range, nsmul_eq_mul, Nat.cast_mul] at step
  exact step.trans tot

theorem weak_count {X q h L : Nat} {B e : Real} (dy : Dyadic q)
    (hp : 0 < h) (size : 100*h <= X) (lp : 0 < L) (lh : L <= h)
    (room : L*Real.log (4*X : Nat) <= (h : Real) / Nat.totient q / 4)
    (bp : 0 <= B) (saving : 16 * (q : Real) * (Nat.totient q : Real)^2 * B <= e*L)
    (s : GridSI X q h B) : ((weak X q h).card : Real) <= e*X := by
  have qp : 0 < q := dy.elim fun k eq => by rw [eq]; positivity
  have tp := Nat.totient_pos.mpr qp
  apply le_of_mul_le_mul_right _ (by positivity :
    (0 : Real) < L * ((h : Real) / Nat.totient q / 4)^2)
  rw [<- mul_assoc]
  apply (weak_energy dy hp size lh room bp s).trans
  calc
    _ = (16 * (q : Real) * (Nat.totient q : Real)^2 * B) *
        (X * ((h : Real) / Nat.totient q / 4)^2) := by field_simp; ring
    _ <= (e*L) * (X * ((h : Real) / Nat.totient q / 4)^2) :=
      mul_le_mul_of_nonneg_right saving (by positivity)
    _ = _ := by ring

end Young.PrimeOrders
