import TeraSieve.Local
import WithBV.Review.Lemma1.Slots

/-! From mixed Cramer weights to the sieve and local factors in
arXiv:2610.03707v2, Lemma 6.2, equations (6.7) and (6.9). -/

open Finset Young.FM Review.Lemma1 Real
noncomputable section
namespace Teravainen.Sieve

variable {k : Nat} {w z R : Real} {t : Vertex k -> Real}

def active (t : Vertex k -> Real) (p : Nat) : Finset (Vertex k) :=
  univ.filter fun v => p IN Pr (t v)

def bad (t : Vertex k -> Real) : Conditions k := fun p => forbidden (active t p) p

def weight (t : Vertex k -> Real) : Real :=
  univ.prod fun v => (Pr (t v)).prod scale

def localProd (z : Real) (t : Vertex k -> Real) : Real :=
  (Pr z).prod fun p => beta (active t p) p

lemma pr_mono (h : w <= z) : Pr w <= Pr z := by
  intro p hp
  have a := mem_filter.mp hp
  exact mem_filter.mpr (And.intro (mem_range.mpr ((mem_range.mp a.1).trans_le
    (Nat.succ_le_succ (Nat.floor_le_floor h)))) a.2)

lemma model_eq (u : Real) {n : Int} (hn : 0 <= n) :
    model u n = if forall p, p IN Pr u -> Not ((n : ZMod p) = 0) then
      (Pr u).prod scale else 0 := by
  rw [model, cramer_eq, <- primes_eq, Int.toNat_of_nonneg hn, <- prod_ite_zero]
  refine prod_congr rfl fun p _ => ?_
  simp only [gp, ite_true, ZMod.intCast_zmod_eq_zero_iff_dvd, scale, ite_not]

lemma weight_nonneg (t : Vertex k -> Real) : 0 <= weight t :=
  prod_nonneg fun _ _ => prod_nonneg fun _ hp => Young.Review.factor_nonneg (mem_filter.mp hp).2

lemma weight_le (ht : forall v, 1 <= t v) (htR : forall v, t v <= R) :
    weight t <= R ^ size k := by
  have h (v : Vertex k) : (Pr (t v)).prod scale <= R := by
    have hf : 1 <= Nat.floor (t v) := Nat.le_floor (by exact_mod_cast ht v)
    exact (Young.Review.prod_inv_le _ hf).trans
      ((Nat.floor_le (by linarith [ht v])).trans (htR v))
  rw [weight, size, <- card_univ, <- prod_const]
  gcongr with v hv
  next => exact fun _ _ => prod_nonneg fun _ hp => Young.Review.factor_nonneg (mem_filter.mp hp).2
  next => exact h v

lemma weight_prod (ht : forall v, t v <= z) :
    weight t = (Pr z).prod fun p => scale p ^ (active t p).card := by
  have eq (v : Vertex k) : Pr (t v) = (Pr z).filter (fun p => p IN Pr (t v)) := by
    ext p
    rw [mem_filter]
    exact Iff.intro (fun hp => And.intro (pr_mono (ht v) hp) hp) And.right
  unfold weight
  rw [prod_congr rfl (fun v _ => congrArg (fun s : Finset Nat => s.prod scale) (eq v))]
  simp only [prod_filter]
  rw [prod_comm]
  refine prod_congr rfl fun p _ => ?_
  rw [<- prod_filter, prod_const]
  rfl

lemma prod_eq (ht : forall v, t v <= z) :
    localProd z t = weight t * (Pr z).prod (fun p => 1 - density (bad t) p) := by
  rw [weight_prod ht, <- prod_mul_distrib]
  rfl

lemma mix_eq {x : Int} (hx : 0 <= x) (N : Nat) (ht : forall v, t v <= z) :
    mix (Ioc x (x + N)) (fun v => model (t v)) =
      weight t * (survivors x N z (bad t)).card := by
  let S := Ioc x (x + (N : Int))
  let ok := fun y : Cube k => forall p, p IN Pr z -> Not (red p y IN bad t p)
  have iff (y : Cube k) :
      (forall v, v IN univ -> forall p, p IN Pr (t v) ->
        Not (((vtx y.1 y.2 v : Int) : ZMod p) = 0)) <-> ok y := by
    constructor
    next =>
      intro h p hp hbad
      cases (mem_forbidden (mem_filter.mp hp).2 _ _).mp hbad with | intro v hv =>
      exact h v (mem_univ _) p (mem_filter.mp hv.1).2 hv.2
    next =>
      intro h v _ p hp he
      exact h p (pr_mono (ht v) hp) ((mem_forbidden (mem_filter.mp hp).2 _ _).mpr
        (Exists.intro v (And.intro (mem_filter.mpr (And.intro (mem_univ _) hp)) he)))
  have hterm (y : Cube k) (hy : y IN cubes k S) :
      (univ.prod fun v => model (t v) (vtx y.1 y.2 v)) = if ok y then weight t else 0 := by
    have hn (v : Vertex k) : 0 <= vtx y.1 y.2 v :=
      hx.trans (mem_Ioc.mp (mem_cubes.mp hy v)).1.le
    simp_rw [model_eq _ (hn _)]
    rw [prod_ite_zero]
    split
    next h => rw [ite_eq_left ((iff y).mp h)]; rfl
    next h => rw [ite_eq_right (mt (iff y).mpr h)]
  rw [mix, sum_congr rfl hterm, <- sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

lemma sum_density (hz : 1 <= z) (t : Vertex k -> Real) :
    (Pr z).sum (density (bad t)) <= (size k : Real) * (1 + log z) := by
  have hs : Pr z <= Icc 1 (Nat.floor z) := by
    intro p hp
    have h := mem_filter.mp hp
    exact mem_Icc.mpr (And.intro h.2.one_lt.le (Nat.lt_succ_iff.mp (mem_range.mp h.1)))
  have inv : (Pr z).sum (fun p => 1 / (p : Real)) <= 1 + log z := by
    apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    have he : (Icc 1 (Nat.floor z)).sum (fun p => 1 / (p : Real)) = harmonic (Nat.floor z) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp [one_div]
    rw [he]
    apply (harmonic_le_one_add_log _).trans
    have h : (1 : Real) <= Nat.floor z := by exact_mod_cast Nat.le_floor (by exact_mod_cast hz)
    gcongr
    exact Nat.floor_le (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [<- mul_div_assoc, mul_one]
  exact density_le (mem_filter.mp hp).2 (active t p)

theorem model_est {x : Int} (hx : 0 <= x) (N K : Nat)
    (hz : 1 <= z) (hzR : z <= R) (ht : forall v, 1 <= t v) (htz : forall v, t v <= z) :
    |mix (Ioc x (x + N)) (fun v => model (t v)) - (region k x N).card * localProd z t| <=
      R ^ size k * (2 * (region k x N).card * tail ((size k : Real) * (1 + log R)) K +
        remainder k N K R) := by
  rw [mix_eq hx N htz, prod_eq htz, mul_left_comm ((region k x N).card : Real),
    <- mul_sub, abs_mul, abs_of_nonneg (weight_nonneg t)]
  have hR := hz.trans hzR
  refine mul_le_mul (weight_le ht (fun v => (htz v).trans hzR)) ?_ (abs_nonneg _) (by positivity)
  apply (brun x N hz hzR (bad t) K).trans
  refine add_le_add (mul_le_mul_of_nonneg_left (rhoK_mono ?_ ?_) (by positivity)) le_rfl
  next => exact sum_nonneg (fun _ _ => by unfold density; positivity)
  next =>
    apply (sum_density hz t).trans
    gcongr

end Teravainen.Sieve
