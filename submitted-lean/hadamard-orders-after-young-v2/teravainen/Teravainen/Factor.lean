import Teravainen.Metric

/-! Teravainen, arXiv:2610.03707v2, Definitions 3.3, 3.7 and 3.11
and the factorisation in (4.19) and (7.8). -/

noncomputable section
namespace Teravainen.Malcev

variable {G : Type} [Group G] {m k s : Nat} {B : Real} (M : Space G m k s B)

def RationalSubgroup (H : Subgroup G) : Prop :=
  exists (d : Nat) (v : Fin d -> V m), LinearIndependent Real v /\
    (forall i j, height B (v i j)) /\
    forall x, x IN H <-> M.E.symm x IN Submodule.span Real (Set.range v)

def RationalElement (x : G) : Prop :=
  exists r : Nat, 0 < r /\ (r : Real) <= B /\ x ^ r IN M.lattice

/-- T Definition 3.7, equation (3.2) in one variable. -/
structure Smooth (I : Finset Int) (u : Int -> G) : Prop where
  size : forall n, n IN I -> distance M (u n) 1 <= B
  increment : forall n, n IN I ->
    distance M (u n) (u (n-1)) * I.card <= B

/-- The displacement bound used on T p. 48 before (7.12). -/
theorem Smooth.displacement {M : Space G m k s B} {I : Finset Int}
    {u : Int -> G} {F : G -> Complex} (h : Smooth M I u) (hf : Observable M F)
    (hi : exists y z : Int, I = Finset.Ioc y z) (v : G) {n a : Int}
    (hn : n IN I) (ha : a IN I) :
    Norm.norm (F (u n * v) - F (u a * v)) * I.card <= B ^ 2 * |(n : Real) - a| := by
  have hb : 0 <= B := by linarith [M.complexity]
  suffices aux : forall l r : Int, l IN I -> r IN I -> l <= r ->
      dist (F (u l * v)) (F (u r * v)) * I.card <= B ^ 2 * ((r : Real) - l) by
    rw [<- dist_eq_norm]
    rcases le_total n a with hna | han
    next =>
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hna))]
      exact aux n a hn ha hna
    next =>
      rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast han))]
      exact aux a n ha hn han
  intro l r hl hr hlr
  let d := (r - l).toNat
  let f := fun j : Nat => F (u (l + j) * v)
  have hd : l + (d : Int) = r := by unfold d; omega
  have hdist := mul_le_mul_of_nonneg_right (dist_le_range_sum_dist f d)
    (Nat.cast_nonneg I.card : 0 <= (I.card : Real))
  have hf0 : f 0 = F (u l * v) := by simp [f]
  have hfd : f d = F (u r * v) := by simp [f, hd]
  rw [hf0, hfd, Finset.sum_mul] at hdist
  refine hdist.trans ?_
  calc
    _ <= (Finset.range d).sum (fun _ => B^2) := by
      refine Finset.sum_le_sum fun i hi' => ?_
      have hi'' := Finset.mem_range.mp hi'
      let b := l + (i+1 : Nat)
      have hmem : b IN I := by
        cases hi with | intro y hi =>
        cases hi with | intro z he =>
        rw [he, Finset.mem_Ioc] at hl hr
        rw [he, Finset.mem_Ioc]
        unfold b
        omega
      have he : l + (i : Int) = b-1 := by unfold b; omega
      rw [dist_comm, dist_eq_norm, show f i = F (u (b-1) * v) by unfold f; rw [he]]
      refine (mul_le_mul_of_nonneg_right (hf.displacement (u b) (u (b-1)) v)
        (Nat.cast_nonneg I.card)).trans ?_
      rw [mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_left (h.increment b hmem) hb
    _ = _ := by
      have hdr : (d : Real) = (r : Real) - l := by
        exact_mod_cast (show (d : Int) = r-l by omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hdr, mul_comm]

structure Split (I : Finset Int) (g : Int -> G) where
  H : Subgroup G
  rational : RationalSubgroup M H
  drop : H.lowerCentralSeries (s-1) = Bot.bot
  u : Int -> G
  h : Int -> G
  v : Int -> G
  u_poly : Polynomial M u
  h_poly : Polynomial M h
  v_poly : Polynomial M v
  image : forall n, h n IN H
  smooth : Smooth M I u
  denominators : forall n, RationalElement M (v n)
  formula : forall n, n IN I -> g n = u n * h n * v n
  period : Nat
  period_pos : 0 < period
  period_le : (period : Real) <= B
  periodic : forall n a : Int, Int.ModEq period n a ->
    exists d, d IN M.lattice /\ v n = v a * d

def Factored (k s : Nat) (I : Finset Int) (B : Real) (f : Int -> Complex) : Prop :=
  exists (G : Type) (_inst : Group G) (m : Nat) (M : Space G m k s B)
    (g : Int -> G) (F : G -> Complex), Polynomial M g /\ Observable M F /\
    Frequency M F /\ (forall n, f n = F (g n)) /\ Nonempty (Split M I g)

variable {M} {I : Finset Int} {g : Int -> G} (p : Split M I g) {F : G -> Complex}

def Split.atPoint (p : Split M I g) (F : G -> Complex) (a n : Int) : Complex :=
  F (p.u a * p.h n * p.v a)

theorem Split.approx (hf : Observable M F) (hi : exists y z : Int, I = Finset.Ioc y z)
    {n a : Int} (hn : n IN I) (ha : a IN I)
    (he : Int.ModEq p.period n a) :
    Norm.norm (F (g n) - p.atPoint F a n) * I.card <= B ^ 2 * |(n : Real) - a| := by
  cases p.periodic n a he with | intro d hd =>
  rw [p.formula n hn, hd.2, <- mul_assoc, hf.invariant _ _ hd.1, Split.atPoint,
    mul_assoc, mul_assoc (p.u a)]
  exact p.smooth.displacement hf hi _ hn ha

end Teravainen.Malcev
