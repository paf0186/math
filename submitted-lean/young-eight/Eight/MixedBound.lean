import Eight.RowSupply
import Eight.ExchangePath

/- Young 2612.10047, Section 6.5. -/
namespace Young.Eight.Rows.Mixed
open Finset OddPart
open scoped Classical

variable {X I : Type} [Fintype X] {k N : Nat}

theorem natAbs_sum_le (s : Finset I) (f : I -> Int) :
    (s.sum f).natAbs <= s.sum fun i => (f i).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem mass_sum (s : Finset I) (f : I -> Vec X) :
    mass (s.sum f) <= s.sum fun i => mass (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (mass_add _ _).trans (Nat.add_le_add_left ih _)

theorem mass_sub (f g : Vec X) : mass (f-g) <= mass f + mass g := by
  simpa [sub_eq_add_neg, mass] using mass_add f (-g)

theorem mass_mul (a : Int) (f : Vec X) : mass (a .* f) = a.natAbs * mass f := by
  simp [mass, mul_sum, Int.natAbs_mul]

theorem size_sum (s : Finset I) (f : I -> Table X) :
    size (s.sum f) <= s.sum fun i => size (f i) := by
  simp only [size, Finset.sum_apply]
  rw [sum_comm (s := s) (t := univ)]
  exact sum_le_sum fun _ _ => mass_sum _ _

theorem size_sub (f g : Table X) : size (f-g) <= size f + size g := by
  unfold size
  rw [<- sum_add_distrib]
  exact sum_le_sum fun _ _ => mass_sub _ _

theorem size_mul (a : Int) (f : Table X) : size (a .* f) = a.natAbs * size f := by
  simp only [size, Pi.smul_apply, mass_mul, mul_sum]

omit [Fintype X] in
theorem pure_sum (s : Finset I) (f : I -> Vec X) (h : forall i, Pure k (f i)) :
    Pure k (s.sum f) := by
  intro U ne
  by_contra bad
  apply ne
  rw [Finset.sum_apply]
  exact sum_eq_zero fun i _ => Classical.byContradiction fun ni => bad (h i U ni)

omit [Fintype X] in
theorem pure_sub {f g : Vec X} (hf : Pure k f) (hg : Pure k g) : Pure k (f-g) := by
  intro U ne
  by_cases h : f U = 0
  . exact hg U (by simpa [h] using ne)
  exact hf U h

omit [Fintype X] in
theorem pure_mul {f : Vec X} (a : Int) (hf : Pure k f) : Pure k (a .* f) := by
  intro U ne
  apply hf U
  intro h
  exact ne (by simp [h])

variable [DecidableEq X]

theorem deg_sub (f g : Vec X) (x : X) : deg (f-g) x = deg f x - deg g x := by
  unfold deg
  rw [<- sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  split <;> simp

theorem deg_mul (a : Int) (f : Vec X) (x : X) : deg (a .* f) x = a * deg f x := by
  simp [deg, mul_sum, mul_ite]

theorem deg_sum (s : Finset I) (f : I -> Vec X) (x : X) :
    deg (s.sum f) x = s.sum fun i => deg (f i) x := by
  simp only [deg, Finset.sum_apply, ite_sum_zero]
  rw [sum_comm]

theorem deg_total (f : Vec X) (h : Pure k f) :
    univ.sum (deg f) = (k : Int) * univ.sum f := by
  unfold deg
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro S _
  rw [sum_ite_mem univ S (fun _ => f S), univ_inter, sum_const, nsmul_eq_mul]
  by_cases e : f S = 0
  . simp [e]
  . rw [h S e]

theorem deg_bound (f : Vec X) (h : Pure k f) :
    (univ.sum fun x => (deg f x).natAbs) <= k * mass f := by
  unfold deg
  apply le_trans (sum_le_sum fun x _ => natAbs_sum_le univ
    (fun S => if Membership.mem S x then f S else 0))
  rw [sum_comm, mass, mul_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro S _
  simp only [apply_ite Int.natAbs, Int.natAbs_zero]
  rw [sum_ite_mem univ S (fun _ => (f S).natAbs), univ_inter, sum_const, smul_eq_mul]
  by_cases e : f S = 0
  . simp [e]
  . rw [h S e]

theorem mixed_bound {f : Arrays X} (h : Good k N f) :
    (univ.sum fun a => univ.sum fun b => (deg (f false b) a).natAbs) <= k*N := by
  rw [sum_comm]
  apply le_trans _ (Nat.mul_le_mul_left k (h.bound false))
  rw [size, mul_sum]
  exact sum_le_sum fun b _ => deg_bound _ (h.pure false b)

end Young.Eight.Rows.Mixed
