import TensorRepair.Ascii
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Matrix
open scoped BigOperators TensorRepair.Ascii

namespace TensorRepair.RationalLP

noncomputable section

variable {K S : Type*} [Fintype K] [Fintype S]

private abbrev castMatrix (A : Matrix K S Rat) : Matrix K S Real :=
  A.map (Rat.castHom Real)

/-- The nonnegative solutions of a finite system of rational equations. -/
def feasible (A : Matrix K S Rat) (b : K -> Rat) : Set (S -> Real) :=
  {w | (forall i, 0 <= w i) /\ castMatrix A *v w = fun k => (b k : Real)}

def objective (c : S -> Rat) (w : S -> Real) : Real :=
  dotProduct (fun i => (c i : Real)) w

omit [Fintype K] in
theorem compact_feasible (A : Matrix K S Rat) (b : K -> Rat) (k0 : K)
    (hA : forall i, A k0 i = 1) (hb : b k0 = 1) :
    IsCompact (feasible A b) := by
  have hset : feasible A b = Set.inter (Set.iInter fun i => {w : S -> Real | 0 <= w i})
      {w | castMatrix A *v w = fun k => (b k : Real)} := by
    ext w
    simp [feasible, Set.inter]
  have hclosed : IsClosed (feasible A b) := by
    rw [hset]
    apply IsClosed.inter
    next =>
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    next =>
      apply isClosed_eq _ continuous_const
      apply continuous_pi
      intro k
      simp only [mulVec, dotProduct]
      fun_prop
  apply isCompact_Icc.of_isClosed_subset hclosed
  intro w hw
  have hsum := congrFun hw.2 k0
  simp [mulVec, dotProduct, hA, hb] at hsum
  exact ctor[hw.1, fun i => (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans_eq hsum]

private theorem exists_step (w d : S -> Real) (hw : forall i, 0 <= w i)
    (hs : forall i, w i = 0 -> d i = 0) (hp : exists i, 0 < d i) :
    exists t : Real, 0 <= t /\ (forall i, 0 <= w i - t * d i) /\
      exists i, w i <> 0 /\ w i - t * d i = 0 := by
  classical
  have hne : (Finset.univ.filter fun i => 0 < d i).Nonempty := by
    have parts := hp
    cases parts
    rename_i i hi
    exact ctor[i, Finset.mem_filter.mpr ctor[Finset.mem_univ _, hi]]
  have parts := (Finset.univ.filter fun i => 0 < d i).exists_min_image
    (fun i => w i / d i) hne
  cases parts
  rename_i i parts
  cases parts
  rename_i hi hmin
  have hdi := (Finset.mem_filter.mp hi).2
  refine ctor[w i / d i, div_nonneg (hw _) hdi.le, fun j => ?_, i, fun h => hdi.ne' (hs i h), ?_]
  next =>
    by_cases hj : 0 < d j
    next =>
      have h := hmin j (Finset.mem_filter.mpr ctor[Finset.mem_univ _, hj])
      apply sub_nonneg.mpr
      calc
        _ <= w j / d j * d j := mul_le_mul_of_nonneg_right h hj.le
        _ = _ := by field_simp
    next =>
      exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg (hw _) hdi.le) (le_of_not_gt hj)).trans (hw _))
  next =>
    field_simp [hdi.ne']
    simp

omit [Fintype K] in
private theorem active_independent (A : Matrix K S Rat) (b : K -> Rat) (c : S -> Rat)
    (k0 : K) (hA : forall i, A k0 i = 1)
    (w : S -> Real) (hw : w mem feasible A b) (hmin : IsMinOn (objective c) (feasible A b) w)
    (hsmin : forall v, v mem feasible A b -> IsMinOn (objective c) (feasible A b) v ->
      (Finset.univ.filter fun i => w i <> 0).card <= (Finset.univ.filter fun i => v i <> 0).card) :
    LinearIndepOn Rat (fun i k => A k i) ((Finset.univ.filter fun i => w i <> 0 : Finset S) : Set S) := by
  classical
  by_contra h
  have parts := not_linearIndepOn_finset_iff.mp h
  cases parts
  rename_i g parts
  cases parts
  rename_i hg parts
  cases parts
  rename_i i parts
  cases parts
  rename_i hi hgi
  let d : S -> Real := fun j => if w j <> 0 then (g j : Real) else 0
  have hd : castMatrix A *v d = 0 := by
    ext k
    have h := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    have h' := congrArg (Rat.castHom Real) h
    simp only [map_sum, map_mul, map_zero] at h'
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, d, mul_ite, mul_zero]
    rw [<- Finset.sum_filter]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h'
  have hdz : forall j, w j = 0 -> d j = 0 := by
    intro j hj
    simp [d, hj]
  have hdi : d i <> 0 := by simpa [d, (Finset.mem_filter.mp hi).2] using hgi
  have horient (e : S -> Real) (he : castMatrix A *v e = 0)
      (hez : forall j, w j = 0 -> e j = 0) (hei : e i <> 0)
      (hcost : 0 <= objective c e) : False := by
    have hesum := congrFun he k0
    simp [mulVec, dotProduct, hA] at hesum
    have hp : exists j, 0 < e j := by
      by_contra! h
      have hs : sum j, -e j = 0 := by rw [Finset.sum_neg_distrib, hesum, neg_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j mem Finset.univ) => neg_nonneg.mpr (h j))).mp hs i (Finset.mem_univ i)
      exact hei (neg_eq_zero.mp hzero)
    have parts := exists_step w e hw.1 hez hp
    cases parts
    rename_i t parts
    cases parts
    rename_i htp parts
    cases parts
    rename_i ht parts
    cases parts
    rename_i j parts
    cases parts
    rename_i hj hj'
    let v := w - t #* e
    have hv : v mem feasible A b := by
      refine ctor[ht, ?_]
      simp [v, mulVec_sub, mulVec_smul, he, hw.2]
    have hle : objective c v <= objective c w := by
      simp only [objective, v, dotProduct_sub, dotProduct_smul]
      exact sub_le_self _ (mul_nonneg htp hcost)
    have hvmin : IsMinOn (objective c) (feasible A b) v :=
      fun u hu => hle.trans (hmin hu)
    have hss : (Finset.univ.filter fun i => v i <> 0) <
        (Finset.univ.filter fun i => w i <> 0) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ctor[?_, ?_]
      next =>
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hz
        exact hk (by simp [v, hz, hez k hz])
      next =>
        intro heq
        have hm : j mem Finset.univ.filter fun i => w i <> 0 := by simp [hj]
        rw [<- heq] at hm
        simp [v, hj'] at hm
    exact (not_lt_of_ge (hsmin v hv hvmin)) (Finset.card_lt_card hss)
  by_cases hcost : 0 <= objective c d
  next =>
    exact horient d hd hdz hdi hcost
  next =>
    apply horient (-d)
    next =>
      simp [mulVec_neg, hd]
    next =>
      intro j hj
      simp [hdz j hj]
    next =>
      simpa using hdi
    next =>
      simpa [objective, dotProduct_neg] using (le_of_not_ge hcost)

theorem exists_rational_minimizer (A : Matrix K S Rat) (b : K -> Rat) (c : S -> Rat)
    (k0 : K) (hA : forall i, A k0 i = 1) (hb : b k0 = 1) (hne : (feasible A b).Nonempty) :
    exists q : S -> Rat, (fun i => (q i : Real)) mem feasible A b /\
      IsMinOn (objective c) (feasible A b) (fun i => (q i : Real)) /\
      (fun i => (q i : Real)) mem (feasible A b).extremePoints Real := by
  classical
  let P (n : Nat) := exists w, w mem feasible A b /\ IsMinOn (objective c) (feasible A b) w /\
    (Finset.univ.filter fun i => w i <> 0).card = n
  have hex : exists n, P n := by
    have hc : Continuous (objective c) := by unfold objective dotProduct; fun_prop
    have parts := (compact_feasible A b k0 hA hb).exists_isMinOn hne hc.continuousOn
    cases parts
    rename_i w parts
    cases parts
    rename_i hw hm
    exact ctor[_, w, hw, hm, rfl]
  have parts := Nat.find_spec hex
  cases parts
  rename_i w parts
  cases parts
  rename_i hw parts
  cases parts
  rename_i hmin hcard
  have hli := active_independent A b c k0 hA w hw hmin
    (fun v hv vm => hcard.trans_le (Nat.find_min' hex ctor[v, hv, vm, rfl]))
  let s := Finset.univ.filter fun i => w i <> 0
  let T : Matrix K s Rat := A.submatrix id Subtype.val
  have hker : LinearMap.ker T.mulVecLin = Bot.bot := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    apply funext
    apply (Fintype.linearIndependent_iff.mp hli) u
    ext k
    have hh := congrFun hu k
    simpa [mulVec, dotProduct, T, mul_comm] using hh
  have parts := T.mulVecLin.exists_leftInverse_of_injective hker
  cases parts
  rename_i g hg
  let D := g.toMatrix'
  have hDT : D * T = 1 := by
    apply Matrix.mulVecLin_injective
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one]
    simpa [D, LinearMap.mulVecLin_toMatrix'] using hg
  have hDT' : castMatrix D * castMatrix T = 1 := by
    rw [<- Matrix.map_mul (f := Rat.castHom Real), hDT]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hrestrict (v : S -> Real) (hv : v mem feasible A b)
      (hz : forall j, w j = 0 -> v j = 0) :
      castMatrix T *v (fun j : s => v j) = fun k => (b k : Real) := by
    ext k
    let coeff (j : S) : Real := (A k j : Real) * v j
    change (sum j : s, coeff j.val) = (b k : Real)
    rw [Finset.univ_eq_attach, Finset.sum_attach s coeff]
    apply Eq.trans _ (congrFun hv.2 k)
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have hj' : w j = 0 := by simpa [s] using hj
    simp [coeff, hz j hj']
  have hTw := hrestrict w hw (fun _ h => h)
  have hq : (fun j : s => (((D *v b) j : Rat) : Real)) = fun j : s => w j := by
    funext j
    change (Rat.castHom Real) ((D *v b) j) = w j
    rw [RingHom.map_mulVec]
    change (castMatrix D *v (fun k => (b k : Real))) j = w j
    rw [<- hTw, mulVec_mulVec, hDT', one_mulVec]
  have heq : (fun j => ((if hj : j mem s then (D *v b) ctor[j, hj] else 0 : Rat) : Real)) = w := by
    funext j
    by_cases hj : j mem s
    next =>
      simpa [hj] using congrFun hq ctor[j, hj]
    next =>
      have hz : w j = 0 := by simpa [s] using hj
      simp [hj, hz]
  have hext : w mem (feasible A b).extremePoints Real := by
    refine ctor[hw, ?_]
    intro x hx y hy hseg
    have parts := hseg
    cases parts
    rename_i a parts
    cases parts
    rename_i a' parts
    cases parts
    rename_i ha parts
    cases parts
    rename_i ha' parts
    cases parts
    rename_i hab hsum
    have hxzero (j : S) (hj : w j = 0) : x j = 0 := by
      have h := congrFun hsum j
      change a * x j + a' * y j = w j at h
      rw [hj] at h
      by_contra hn
      have hp := mul_pos ha ((hx.1 j).lt_of_ne' hn)
      linarith [mul_nonneg (le_of_lt ha') (hy.1 j)]
    have ht := hrestrict x hx hxzero
    rw [<- hTw] at ht
    have hleft := congrArg (fun z => castMatrix D *v z) ht
    simp only [mulVec_mulVec, hDT', one_mulVec] at hleft
    funext j
    by_cases hj : j mem s
    next =>
      exact congrFun hleft ctor[j, hj]
    next =>
      have hj' : w j = 0 := by simpa [s] using hj
      rw [hxzero j hj', hj']
  refine ctor[fun j => if hj : j mem s then (D *v b) ctor[j, hj] else 0, ?_]
  rw [heq]
  exact ctor[hw, hmin, hext]

end

end TensorRepair.RationalLP
