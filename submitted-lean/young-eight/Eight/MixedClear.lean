import Eight.MixedEdge

/- Young 2612.10047, Section 6.5. -/
namespace Young.Eight.Rows.Mixed
open Finset OddPart
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X] {k N : Nat}

theorem evaluate (c : X -> Int) (zero : univ.sum c = 0) (o x : X) :
    (univ.sum fun a => c a * diff a o x) = c x := by
  simp only [diff, mul_sub, sum_sub_distrib, <- sum_mul, zero, zero_mul, sub_zero]
  simp [mul_ite]

theorem evaluate_two (c : X -> X -> Int) (row : forall i, univ.sum (c i) = 0)
    (col : forall j, (univ.sum fun i => c i j) = 0) (o x j : X) :
    (univ.sum fun a => univ.sum fun b => c a b * (diff a o x * diff b o j)) = c x j := by
  have inner (a : X) :
      (univ.sum fun b => c a b * (diff a o x * diff b o j)) = c a j * diff a o x := by
    conv_lhs => arg 2; ext b; rw [mul_comm (diff a o x), <- mul_assoc]
    rw [<- sum_mul, evaluate (c a) (row a)]
  simp_rw [inner]
  exact evaluate (fun i => c i j) (col j) o x

structure Cleared (k N : Nat) (f : Table X) : Prop where
  pure : forall j, Pure k (f j)
  small : size f <= N + k*N*4
  deg0 : forall j, ZeroDeg (f j)
  points : ZeroDeg (univ.sum f)
  pairs : EvenPairs (univ.sum f)
  base : mass (univ.sum f) <= N

theorem remove (o : X) {f : Arrays X} (h : Good k N f) (s : Bool)
    (E : X -> X -> Table X) (e : forall a b, RowEntry k o a b (E a b))
    (count : (univ.sum fun a => univ.sum fun b => (deg (f s b) a).natAbs) <= k*N) :
    Cleared k N (f s - univ.sum fun a => univ.sum fun b => deg (f s b) a .* E a b) := by
  let c (a b : X) := deg (f s b) a
  let g := univ.sum fun a => univ.sum fun b => c a b .* E a b
  change Cleared k N (f s - g)
  have row (a : X) : univ.sum (c a) = 0 := by
    simpa only [deg_sum] using h.points s a
  have col (b : X) : (univ.sum fun a => c a b) = 0 := by
    change univ.sum (deg (f s b)) = 0
    rw [deg_total _ (h.pure s b), h.total, mul_zero]
  have total : univ.sum (f s - g) = univ.sum (f s) := by
    change (univ.sum fun j => f s j - g j) = _
    rw [sum_sub_distrib, sub_eq_self]
    simp only [g, Finset.sum_apply, Pi.smul_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    apply sum_eq_zero
    intro b _
    rw [<- smul_sum, (e a b).total, smul_zero]
  constructor
  . intro j
    apply pure_sub (h.pure s j)
    simp only [g, Finset.sum_apply, Pi.smul_apply]
    exact pure_sum _ _ fun a => pure_sum _ _ fun b => pure_mul _ ((e a b).pure j)
  . apply (size_sub _ _).trans
    apply Nat.add_le_add (h.bound s)
    apply (size_sum _ _).trans
    apply le_trans _ (Nat.mul_le_mul_right 4 count)
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    apply (size_sum _ _).trans
    rw [sum_mul]
    apply sum_le_sum
    intro b _
    rw [size_mul]
    exact Nat.mul_le_mul_left _ (e a b).small
  . intro j x
    rw [Pi.sub_apply, deg_sub]
    simp only [g, Finset.sum_apply, Pi.smul_apply, deg_sum, deg_mul]
    have change (a b : X) := (e a b).change x j
    simp_rw [change]
    exact sub_eq_zero.mpr (evaluate_two c row col o x j).symm
  . rw [total]
    exact h.points s
  . rw [total]
    exact h.pairs s
  . rw [total]
    exact (mass_sum _ _).trans (h.bound s)

theorem clear (hk : 3 <= k) (room : k + 3 <= Fintype.card X)
    {P : Nat -> Arrays X -> Prop} (p : Moves k P) {f : Arrays X} (h : Good k N f) (o : X) :
    Exists fun g : Arrays X => P (3*(k*N)) (-g) /\ forall s, Cleared k N (f s - g s) := by
  let E (a b : X) := (edges hk room p o a b).choose
  have e (a b : X) := (edges hk room p o a b).choose_spec
  let c (a b : X) := deg (f false b) a
  let g := univ.sum fun a => univ.sum fun b => c a b .* E a b
  refine Exists.intro g (And.intro ?_ ?_)
  . apply p.mono (Nat.mul_le_mul_left 3 (mixed_bound h))
    unfold g
    rw [mul_sum, <- sum_neg_distrib]
    apply Exchange.combine p.toBudget
    intro a _
    rw [mul_sum, <- sum_neg_distrib]
    apply Exchange.combine p.toBudget
    intro b _
    rw [<- neg_smul]
    simpa only [Int.natAbs_neg] using Exchange.many p.toBudget (e a b).1 (-c a b)
  . intro s
    simp only [g, Finset.sum_apply, Pi.smul_apply]
    cases s
    . exact remove o h false (fun a b => E a b false)
        (fun a b => (e a b).2.1) (mixed_bound h)
    . unfold c
      simp_rw [h.mixed]
      rw [sum_comm]
      apply remove o h true (fun a b => E b a true) (fun a b => (e b a).2.2)
      simp_rw [<- h.mixed]
      rw [sum_comm]
      exact mixed_bound h

end Young.Eight.Rows.Mixed
