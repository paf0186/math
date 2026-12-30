import Eight.PairModel

/- Young 2612.10047, Lemma 5.1. Subtract a quadratic function of the
incidence vector. Its sum against f uses only the pair degrees. -/
namespace Young.Eight.Rows
open OddPart Finset
open scoped Classical
namespace Exchange
open Roots

variable {X : Type} [DecidableEq X] [Fintype X] {P : Nat -> Vec X -> Prop}
  {k : Nat} (T : X -> X -> Vec X)

def quad (s : Finset X) := s.sum fun a => s.sum (T a)

def proj (f : Vec X) := univ.sum fun s => f s .* quad T s

omit [DecidableEq X] in
theorem proj_add (f g : Vec X) : proj T (f+g) = proj T f + proj T g := by
  simp only [proj, Pi.add_apply, add_smul, sum_add_distrib]

omit [DecidableEq X] in
theorem proj_neg (f : Vec X) : proj T (-f) = -proj T f := by
  simp only [proj, Pi.neg_apply, neg_smul, sum_neg_distrib]

omit [DecidableEq X] in
theorem proj_sub (f g : Vec X) : proj T (f-g) = proj T f - proj T g := by
  rw [sub_eq_add_neg, proj_add, proj_neg, sub_eq_add_neg]

theorem proj_basis (s : Finset X) : proj T (basis s) = quad T s := by
  simp [proj, basis, ite_smul]

theorem proj_rect {U : Finset X} {a x b y : X} (u : Fresh U [a,x,b,y]) :
    proj T (rect U a x b y) = pair T a b - pair T x b - pair T a y + pair T x y := by
  simp [Fresh, or_imp, forall_and] at u
  simp only [rect, proj_add, proj_sub, proj_basis, quad, pair,
    sum_insert (show Not (Membership.mem (insert b U) a) by simp [u]),
    sum_insert (show Not (Membership.mem (insert y U) a) by simp [u]),
    sum_insert (show Not (Membership.mem (insert b U) x) by simp [u]),
    sum_insert (show Not (Membership.mem (insert y U) x) by simp [u]),
    sum_insert u.2.2.2.1, sum_insert u.2.2.2.2, sum_add_distrib]
  abel

theorem proj_codeg (f : Vec X) :
    proj T f = univ.sum fun a => univ.sum fun b => codeg f a b .* T a b := by
  simp only [codeg, sum_smul]
  conv_rhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm (s := (univ : Finset X)) (t := (univ : Finset (Finset X)))]
  apply sum_congr rfl
  intro s _
  simp [quad, smul_sum, ite_and, ite_smul, sum_ite_irrel, sum_ite_mem]

omit [DecidableEq X] in
theorem absSum {I : Type} (s : Finset I) (g : I -> Int) :
    (s.sum g).natAbs <= s.sum fun i => (g i).natAbs := by
  exact_mod_cast (show ((s.sum g).natAbs : Int) <=
    ((s.sum fun i => (g i).natAbs : Nat) : Int) by
      simpa only [Nat.cast_sum, Int.natCast_natAbs] using abs_sum_le_sum_abs g s)

theorem cost {f : Vec X} (h : Pure k f) :
    (univ.sum fun a => univ.sum fun b => (codeg f a b).natAbs) <= k^2*mass f := by
  let W (a b : X) (s : Finset X) : Int :=
    if Membership.mem s a /\ Membership.mem s b then f s else 0
  refine le_trans (b := univ.sum fun a => univ.sum fun b =>
    univ.sum fun s => (W a b s).natAbs)
    (sum_le_sum fun a _ => sum_le_sum fun b _ => absSum _ (W a b)) ?_
  have swap (a : X) : (univ.sum fun b => univ.sum fun s => (W a b s).natAbs) =
      univ.sum fun s => univ.sum fun b => (W a b s).natAbs := sum_comm
  simp_rw [swap]
  rw [sum_comm, mass, mul_sum]
  apply sum_le_sum
  intro s _
  by_cases z : f s = 0
  . simp [W, z]
  simp [W, ite_and, apply_ite Int.natAbs, sum_ite_irrel, sum_ite_mem, h s z, pow_two,
    mul_assoc]

theorem projected (p : Budget P) (double : forall a b, T a a = 0 /\ Both P 2 (T a b + T a b))
    {f : Vec X} (h : Pure k f) (ev : EvenPairs f) :
    P (k^2*mass f) (-(proj T f)) := by
  rw [proj_codeg, <- sum_neg_distrib]
  refine p.mono (cost h) (combine p _ _ _ ?_)
  intro a _
  rw [<- sum_neg_distrib]
  apply combine p
  intro b _
  by_cases eq : a = b
  . subst b
    rw [(double a a).1, smul_zero, neg_zero]
    exact p.mono (Nat.zero_le _) p.zero
  cases ev a b eq with | intro z hz =>
  have q := many p (double a b).2 (-z)
  rw [Int.natAbs_neg, neg_smul, smul_add] at q
  rw [hz, add_smul, show (z+z).natAbs = 2*z.natAbs by omega]
  exact q

theorem doubles : Doubles 34 := by
  intro X _ _ k hk room P p twice cube f h df ev
  let g : Moves2 P k := Moves2.mk p twice cube
  let e := (Fintype.equivFin X).symm
  let a : Fin (Fintype.card X) := Fin.mk 0 (by omega)
  let b : Fin (Fintype.card X) := Fin.mk 1 (by omega)
  let c : Fin (Fintype.card X) := Fin.mk 2 (by omega)
  let r := Roots.mk (e a) (e b) (e c) (e.injective.ne (by simp [a,b]))
    (e.injective.ne (by simp [a,c])) (e.injective.ne (by simp [b,c]))
  cases r.make g hk room with | intro T spec =>
  let Q (n : Nat) (v : Vec X) := P (11*k*n) (v + proj T v)
  have budget : Budget Q := by
    constructor
    . simp [Q, proj, p.zero]
    . intro i j v w vi wj
      unfold Q at *
      rw [mul_add, proj_add, add_add_add_comm]
      exact p.add vi wj
    . intro i j v ij vi
      exact p.mono (Nat.mul_le_mul_left _ ij) vi
  have small : Edges Q k := by
    intro U z x y w hu u
    have q := r.crossAny g spec.1 hk room hu u
    unfold Near at q
    rw [<- proj_rect T u, sub_neg_eq_add] at q
    unfold Both Q
    rw [mul_one, proj_neg, <- neg_add]
    exact q
  have main := rectangles hk room Q budget small f h df
  unfold Q at main
  have res := p.add main (projected T p spec.2 h ev)
  rw [add_neg_cancel_right] at res
  apply p.mono _ res
  have le : k^2*mass f <= k^3*mass f := by gcongr; omega
  calc
    _ <= 11*k*(3*k^2*mass f) + k^3*mass f := Nat.add_le_add_left le _
    _ = _ := by ring

end Exchange

theorem differencesAt : Rectangles 34 /\ Doubles 34 := by
  refine And.intro ?_ Exchange.doubles
  intro X _ _ k hk room P p gen f h df
  exact p.mono (by gcongr; decide) (Exchange.rectangles hk room P p gen f h df)

theorem differences : Differences := Exists.intro 34 differencesAt

end Young.Eight.Rows
