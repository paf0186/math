import PrimeOrders.Primes.GridTransfer
import PrimeOrders.Primes.SumBlocks

/- Compare the test on a block with avoidance of its prime divisors.
   The cost of even a single failed cofactor is charged in full. -/
open Filter Finset Real
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem unique_scale {m X Y : Nat} (dx : Dyadic X) (dy : Dyadic Y)
    (x : X <= m) (x' : m < 2*X) (y : Y <= m) (y' : m < 2*Y) : X = Y := by
  refine dx.elim fun i hi => dy.elim fun j hj => ?_
  subst X
  subst Y
  have step (a b : Nat) (h : a < b) : 2*2^a <= 2^b := by
    rw [<- pow_succ']
    exact Nat.pow_le_pow_right (by decide) h
  rcases lt_trichotomy i j with e | e | e
  . exact False.elim ((step i j e).not_gt (y.trans_lt x'))
  . rw [e]
  . exact False.elim ((step j i e).not_gt (x.trans_lt y'))

def blockSet (F : Nat -> Prop) (X j : Nat) :=
  (sample X j).filter fun m => F (2^j*m+1)

theorem mem_block {F : Nat -> Prop} {X j m : Nat} :
    Membership.mem (blockSet F X j) m <-> Membership.mem (sample X j) m /\ F (2^j*m+1) :=
  mem_filter

theorem avoided_misses {X b j : Nat} {d : Mode} {T : Nat -> Finset Nat}
    (dx : Dyadic X) (U : Finset Nat) (sub : forall p, Membership.mem (T X) p ->
      Membership.mem U p) :
    ((avoids (sample X j) U).card : Real) <=
      blockCount (fun p => Not (succeeds b d T p)) X j := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro m hm
  have av := mem_filter.mp hm
  have sm := mem_filter.mp av.1
  have loc := mem_Ico.mp sm.1
  apply (mem_block (F := fun p => Not (succeeds b d T p)) (X := X) (j := j) (m := m)).mpr
  refine And.intro av.1 fun yes => ?_
  refine yes.elim fun i hi => hi.elim fun n hn => hn.elim fun Y h => ?_
  have eq := Nat.add_right_cancel h.2.2.1
  have ord := eq_exponent sm.2.1 h.2.1 eq
  subst i
  have mn := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos j) eq
  subst n
  have l := h.2.2.2.2.2
  have xy := unique_scale dx h.2.2.2.1 loc.1 loc.2 l.1 l.2.1
  subst Y
  exact l.2.2.elim fun p hp => av.2 p (sub p hp.1) hp.2.1

def badFor (X p r : Nat) :=
  (failed (X/r/2) (2*(X/r)) (standard X r)).image (fun n => p*n)

theorem charge_pair {X p r m : Nat} {d : Mode} (dx : Dyadic X)
    (hr : InScale d X p r) (lo : X <= m) (hi : m < 2*X)
    (dv : Dvd.dvd p m) (no : Not (pass (standard X r) (m/p))) :
    Membership.mem (badFor X p r) m := by
  have rp := grid_pos hr.1
  have blocks := Nat.mul_div_cancel' (grid_dvd dx hr.1)
  let n := m/p
  have fact : p*n = m := Nat.mul_div_cancel' dv
  have low : X/r <= 2*n := by
    apply Nat.le_of_mul_le_mul_left _ rp
    calc
      _ = X := blocks
      _ <= p*n := by rwa [fact]
      _ <= 2*r*n := Nat.mul_le_mul_right _ hr.2.2
      _ = r*(2*n) := by ring
  have high : n <= 2*(X/r) := by
    apply Nat.le_of_mul_le_mul_left _ rp
    calc
      r*n <= p*n := Nat.mul_le_mul_right _ hr.2.1.le
      _ <= 2*X := by rw [fact]; omega
      _ = r*(2*(X/r)) := by rw [mul_left_comm, blocks]
  exact mem_image.mpr (Exists.intro n (And.intro (mem_filter.mpr
    (And.intro (mem_Icc.mpr (And.intro (by omega) high)) no)) fact))

theorem block_charge {d : Mode} (cost : BadCofactors d) :
    Filter.Eventually (fun X : Nat => Dyadic X -> forall (b j : Nat) (T : Nat -> Finset Nat),
      b <= X -> 1 <= j -> (forall p, Membership.mem (T X) p ->
        Exists fun r => InScale d X p r) ->
      blockCount (fun p => Not (succeeds b d T p)) X j <=
        ((avoids (sample X j) (T X)).card : Real) + 64000*X/log X^3) atTop := by
  filter_upwards [cost, log_large 1, eventually_gt_atTop 0]
    with X failsX big xp dx b j T bx hj cover
  have lp : 0 < log X := by linarith
  choose! R hR using cover
  let A := avoids (sample X j) (T X)
  let E := fun p => badFor X p (R p)
  let F := fun p => Not (succeeds b d T p)
  let W := blockSet F X j
  have card : W.card <= A.card + (T X).sum (fun p => (E p).card) := by
    apply le_trans _ (Nat.add_le_add_left card_biUnion_le _)
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro m hm
    have mw := mem_block.mp hm
    have sm := mem_filter.mp mw.1
    have loc := mem_Ico.mp sm.1
    apply mem_union.mpr
    by_cases has : Exists fun p => Membership.mem (T X) p /\ Dvd.dvd p m
    . right
      refine has.elim fun p h => mem_biUnion.mpr (Exists.intro p (And.intro h.1 ?_))
      apply charge_pair dx (hR p h.1) loc.1 loc.2 h.2
      intro yes
      apply mw.2
      exact Exists.intro j (Exists.intro m (Exists.intro X
        (And.intro hj (And.intro sm.2.1 (And.intro rfl (And.intro dx (And.intro bx
          (And.intro loc.1 (And.intro loc.2 (Exists.intro p (And.intro h.1 (And.intro h.2
            (Exists.intro (R p) (And.intro (hR p h.1) yes))))))))))))))
    . left
      exact mem_filter.mpr (And.intro mw.1 fun p hp dv => has (Exists.intro p (And.intro hp dv)))
  have weights : (T X).sum (fun p => Inv.inv (p : Real)) <= 1+log X := by
    apply le_trans _ (harmonic_le_one_add_log X)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [Rat.cast_inv, Rat.cast_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    . intro p hp
      have z := hR p hp
      exact mem_Icc.mpr (And.intro ((grid_pos z.1).trans z.2.1) (z.2.2.trans (grid_le xp z.1)))
    . intros; positivity
  have bound (p : Nat) (hp : Membership.mem (T X) p) :
      ((E p).card : Real) <= (32000*X/log X^4)*Inv.inv (p : Real) := by
    have z := hR p hp
    have rp := grid_pos z.1
    have pp : 0 < p := rp.trans z.2.1
    apply (Nat.cast_le.mpr card_image_le).trans
    apply (failsX dx _ z.1).trans
    change 16000*((X / R p : Nat) : Real)/log X^4 <= _
    rw [Nat.cast_div (grid_dvd dx z.1) (by positivity)]
    have le : (p : Real) <= 2*R p := by exact_mod_cast z.2.2
    field_simp
    linarith
  change (W.card : Real) <= (A.card : Real) + _
  apply le_trans (Nat.cast_le.mpr card)
  rw [Nat.cast_add, Nat.cast_sum]
  apply add_le_add_right
  apply (sum_le_sum bound).trans
  rw [<- mul_sum]
  calc
    _ <= (32000*X/log X^4)*(2*log X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by field_simp; ring

end Young.PrimeOrders.Primes
