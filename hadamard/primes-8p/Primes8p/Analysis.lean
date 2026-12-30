import PrimeOrders.Primes.FullSIGrid

open Filter Finset
open scoped Classical
noncomputable section
namespace Young.Primes8p
open PrimeOrders PrimeOrders.Primes

/-- Proposition (SI). The quantifier includes moduli with odd factors. -/
def AllSI : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun N : Real =>
    forall q a : Nat, 1 <= q -> (q : Real) <= N -> Nat.Coprime a q ->
    forall h : Real, 1 <= h -> h <= N ->
    meanSq N q a h <= C*N*h*Real.log N^6) atTop

/-- Uniform discrete version on the complete unit cells of the integral. -/
def PrefixSI : Prop :=
  Exists fun C : Real => 0 < C /\ Filter.Eventually (fun N : Nat =>
    forall q : Nat, 1 <= q -> q <= N ->
    forall s : Nat, 1 <= s -> s <= N ->
      GridSI N q s (C * Real.log N^6)) atTop

theorem prefixes (si : AllSI) : PrefixSI := by
  refine si.elim fun C h => Exists.intro C (And.intro h.1 ?_)
  have atNat := (tendsto_natCast_atTop_atTop (R := Real)).eventually h.2
  filter_upwards [atNat, eventually_ge_atTop 12] with N est big q pos qn s sp sn
  apply grid_of_integral N q s _ big sp
  intro a _ cop
  apply (est q a pos (by exact_mod_cast qn) cop s (by exact_mod_cast sp)
    (by exact_mod_cast sn)).trans
  exact le_of_eq (by ring)

private theorem weighted {I : Type} (T : Finset I) (w f : I -> Real) :
    (T.sum fun i => w i * f i)^2 <=
    (T.sum fun i => |w i|) * T.sum (fun i => |w i| * (f i)^2) := by
  let U := T.sum fun i => |w i|
  let V := T.sum fun i => |w i| * (f i)^2
  let S := T.sum fun i => w i * f i
  have bound (a b : Real) : 2*a*b*S <= a^2*U + b^2*V := by
    unfold S U V
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, <- Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases le_total 0 (w i) with h|h
    . rw [abs_of_nonneg h]
      nlinarith only [mul_nonneg h (sq_nonneg (a-b*f i))]
    . rw [abs_of_nonpos h]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (a+b*f i))]
  change S^2 <= U*V
  have pos : 0 <= U := sum_nonneg fun _ _ => abs_nonneg _
  rcases pos.eq_or_lt with h|h
  . have all := (Finset.sum_eq_zero_iff_of_nonneg (s := T)
      (f := fun i => |w i|) (fun _ _ => abs_nonneg _)).mp h.symm
    have z : S = 0 := sum_eq_zero fun i hi => by rw [abs_eq_zero.mp (all i hi), zero_mul]
    rw [<- h, z]
    norm_num
  . apply le_of_mul_le_mul_left _ h
    nlinarith only [bound S U]

/-- The prefix error for gaps 1 through s at cofactor n. -/
def err (q a s n : Nat) : Real :=
  theta q a (n-s-1) s - (s : Real)/q.totient

/-- A signed linear combination of prefix errors, with the total variation
    of the smoothing weight left explicit. -/
theorem smooth {N q a h : Nat} {B : Real}
    (bn : 0 <= B) (big : 12 <= N) (room : 12*h <= N)
    (aq : a < q) (cop : Nat.Coprime a q)
    (bound : forall s : Nat, 1 <= s -> s <= h -> GridSI N q s B)
    (w : Nat -> Real) :
    (Icc ((N+1)/2) (2*N)).sum (fun n =>
      ((Icc 1 h).sum fun s => w s * err q a s n)^2) <=
      ((Icc 1 h).sum fun s => |w s|)^2 * (B*N*h) := by
  let T := Icc 1 h
  let U := Icc ((N+1)/2) (2*N)
  have per (s : Nat) (hs : Membership.mem T s) :
      U.sum (fun n => err q a s n ^ 2) <= B*N*h := by
    have lo := (mem_Icc.mp hs).1
    have hi := (mem_Icc.mp hs).2
    let f (n : Nat) := (theta q a n s - (s : Real)/q.totient)^2
    have inj : Set.InjOn (fun n : Nat => n-s-1) (U : Set Nat) := by
      intro i hi' j hj' eq
      have x := mem_Icc.mp (show Membership.mem U i from hi')
      have y := mem_Icc.mp (show Membership.mem U j from hj')
      dsimp at eq
      omega
    have sub : LE.le (U.image (fun n => n-s-1)) (core N) := by
      intro i hmem
      refine (mem_image.mp hmem).elim fun n hn => ?_
      have x := mem_Icc.mp hn.1
      rw [<- hn.2]
      exact mem_Icc.mpr (by omega)
    calc
      _ = (U.image (fun n => n-s-1)).sum f := (sum_image inj).symm
      _ <= (core N).sum f := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
      _ <= B*N*s := bound s lo hi a aq cop
      _ <= _ := by gcongr
  let V := T.sum fun s => |w s|
  have vp : 0 <= V := sum_nonneg fun _ _ => abs_nonneg _
  calc
    _ <= U.sum (fun n => V * T.sum (fun s => |w s| * err q a s n ^ 2)) :=
      sum_le_sum fun n _ => weighted T w (fun s => err q a s n)
    _ = V * T.sum (fun s => |w s| * U.sum (fun n => err q a s n ^ 2)) := by
      rw [<- mul_sum, sum_comm]
      simp_rw [Finset.mul_sum]
    _ <= V * T.sum (fun s => |w s| * (B*N*h)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (per s hs) (abs_nonneg _)) vp
    _ = _ := by rw [<- Finset.sum_mul]; change V * (V * _) = V^2 * _; ring

end Young.Primes8p
