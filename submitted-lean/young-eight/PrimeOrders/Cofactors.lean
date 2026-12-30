import PrimeOrders.Scales
import PrimeOrders.Prime

/- Young 2612.10047, Sections 8 and 9. The variable X in this file is
   the cofactor scale N in the note. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace Young.PrimeOrders

def extras (s : Stage) : Finset Nat :=
  (Ioc (Nat.floor s.Y) (Nat.floor (2*s.Y))).filter Nat.Prime

def rho (s : Stage) : Real := (extras s).sum (fun e => 1 / (e : Real))

def window (s : Stage) (n : Nat) : Finset Nat :=
  let t := base s.h n
  (Ioc t (t+s.h)).filter (fun p => And p.Prime (Nat.ModEq s.q p (cls s.q n)))

def pass (s : Stage) (n : Nat) : Prop :=
  Exists fun p => And (Membership.mem (window s n) p)
    (Exists fun e => And (Membership.mem (extras s) e) (Dvd.dvd e (2*n-1-p)))

def first (s : Stage) (n : Nat) : Real :=
  (s.q.totient : Real) / s.h * theta s.q (cls s.q n) (base s.h n) s.h

def test (s : Stage) (n : Nat) : Real :=
  (s.q.totient : Real) / (s.h * rho s) *
    (window s n).sum (fun p => Real.log p *
      (((extras s).filter fun e => Dvd.dvd e (2*n-1-p)).card : Real))

/-- The width implication of Young 2612.10047, Theorem 2.1 and Section 8.
    The auxiliary Hadamard matrix in the transfer already follows from
    Eight.Packets and the after-Young port. -/
def YoungInput (a : Nat -> Stage) : Prop :=
  And (Admissible a) (Filter.Eventually (fun X : Nat =>
    forall n : Nat, X <= n -> n <= 2*X -> Odd n -> pass (a X) n -> Width X n) atTop)

/-- The part of Young 2612.10047, Lemma 9.1 used here. -/
def Replacement (a : Nat -> Stage) : Prop :=
  forall e : Real, 0 < e -> Filter.Eventually (fun X : Nat =>
    (Icc X (2*X)).sum (fun n => (test (a X) n - first (a X) n)^2) <= e*X) atTop

theorem zero_of_fail {s : Stage} {n : Nat} (fail : Not (pass s n)) :
    test s n = 0 := by
  unfold test
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro p hp
  have emp : ((extras s).filter fun e => Dvd.dvd e (2*n-1-p)) = ({} : Finset Nat) := by
    apply eq_empty_of_forall_notMem
    intro e he
    exact fail (Exists.intro p (And.intro hp (Exists.intro e (mem_filter.mp he))))
  rw [emp, card_empty, Nat.cast_zero, mul_zero]

theorem rare_of_grid {a : Nat -> Stage} (young : YoungInput a)
    (rep : Replacement a) (s : OnGrid a) : Rare := by
  intro e ep
  filter_upwards [fewWeak s young.1 (e/2) (by positivity), young.1 0, young.2,
    rep (e/8) (by positivity)] with X hw hx width err
  let g := a X
  let W := weak X g.q g.h
  let T := SDiff.sdiff (exceptional X) W
  have qp : 0 < g.q := hx.1.dy.elim fun k eq => by change 0 < (a X).q; rw [eq]; positivity
  have tp := Nat.totient_pos.mpr qp
  have hp : 0 < g.h := hx.1.hp
  have lower : (T.card : Real) * (1/4) <= e/8*X := by
    calc
      _ = T.sum (fun _ => (1/4 : Real)) := by simp
      _ <= T.sum (fun n => (test g n - first g n)^2) := by
        apply sum_le_sum
        intro n hn
        have h := mem_sdiff.mp hn
        have m := mem_filter.mp h.1
        have b := mem_Icc.mp m.1
        have no : Not (pass g n) := fun yes => m.2.2 (width n b.1 b.2 m.2.1 yes)
        have strong : (g.h : Real) / Nat.totient g.q / 2 <=
            theta g.q (cls g.q n) (base g.h n) g.h :=
          le_of_not_gt fun lt => h.2 (mem_filter.mpr (And.intro m.1 lt))
        have big : 1/2 <= first g n := by
          unfold first
          apply le_trans _ (mul_le_mul_of_nonneg_left strong
            (by positivity : 0 <= (g.q.totient : Real) / g.h))
          exact le_of_eq (by field_simp)
        rw [zero_of_fail no, zero_sub, neg_sq]
        nlinarith
      _ <= (Icc X (2*X)).sum (fun n => (test g n - first g n)^2) :=
        sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _))
          (fun _ _ _ => sq_nonneg _)
      _ <= _ := err
  have size : ((exceptional X).card : Real) <= T.card + (W.card : Real) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := exceptional X) (t := W))
  change (W.card : Real) <= _ at hw
  linarith only [size, lower, hw]

theorem few_of_grid {a : Nat -> Stage} (young : YoungInput a)
    (rep : Replacement a) (s : OnGrid a) : FewMisses :=
  count (rare_of_grid young rep s)

theorem few_of_si {a : Nat -> Stage} (young : YoungInput a)
    (rep : Replacement a) (s : SI) : FewMisses :=
  few_of_grid young rep (onGrid s young.1)

def Conclusions : Prop :=
  FewMisses /\ Almost (fun _ => True) 64 /\
    Almost (fun p => Dvd.dvd 4 (p-1)) 16 /\ Almost (fun p => Dvd.dvd 8 (p-1)) 4

theorem conclusions (few : FewMisses) : Conclusions :=
  And.intro few (And.intro (order64 few) (And.intro (order16 few) (order4 few)))

theorem from_grid {a : Nat -> Stage} (young : YoungInput a)
    (rep : Replacement a) (s : OnGrid a) : Conclusions :=
  conclusions (few_of_grid young rep s)

theorem from_si {a : Nat -> Stage} (young : YoungInput a)
    (rep : Replacement a) (s : SI) : Conclusions :=
  conclusions (few_of_si young rep s)

end Young.PrimeOrders
