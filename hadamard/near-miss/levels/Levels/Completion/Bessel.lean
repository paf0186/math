module

public import Levels.Completion.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A short odd vector bounds every partial extension. -/
@[expose] public section
namespace NearMiss.Levels.Completion
open Matrix Finset
variable {n q k : Nat}

theorem bessel (C : Fin k -> Vec q) (ha : 0 < a q)
    (gram : forall i j, dotProduct (C i) (C j) = if i=j then a q else 0)
    (w : Vec q) :
    (univ.sum fun i => dotProduct (C i) w * dotProduct (C i) w) <= a q * dotProduct w w := by
  let u : Vec q := univ.sum fun i => HSMul.hSMul (dotProduct (C i) w) (C i)
  have proj (i) : dotProduct (C i) u = dotProduct (C i) w * a q := by
    simp only [u,dotProduct_sum,dotProduct_smul,smul_eq_mul,gram,mul_ite,mul_zero]
    simp
  have hu : dotProduct u u = a q * dotProduct u w := by
    unfold u
    rw [sum_dotProduct,sum_dotProduct,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [smul_dotProduct,smul_eq_mul]
    rw [proj]
    ring
  let z := HSMul.hSMul (a q) w - u
  have h : 0 <= dotProduct z z := sum_nonneg fun i _ => mul_self_nonneg (z i)
  unfold z at h
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_dotProduct,dotProduct_smul,hu,dotProduct_comm w u] at h
  simp only [smul_eq_mul] at h
  have e : dotProduct u w <= a q * dotProduct w w := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [h]
  simpa only [u,sum_dotProduct,smul_dotProduct,smul_eq_mul] using e

/-- k pairwise orthogonal sign rows perpendicular to a common transversal. -/
def Extra (X : Mat n) (k : Nat) :=
  Exists fun g : Fin k -> Fin n -> Int => And (forall i, Signs (g i))
    (And (forall i j, Ne i j -> dotProduct (g i) (g j) = 0)
      (forall i j, Ne i j -> Ne (rowDot X i j) 0 ->
        Or (forall t, dotProduct (X i) (g t) = 0) (forall t, dotProduct (X j) (g t) = 0)))

theorem relabel_dot (c : Labels q n) (u v : Fin n -> Int) :
    dotProduct u v = dotProduct (fun i => u (c i)) (fun i => v (c i)) :=
  (c.sum_comp fun i => u i * v i).symm

namespace Pair
variable (p : Pair q)

def Adds (k : Nat) :=
  Exists fun f : Fin k -> Word q => And (forall i, p.Addition (f i))
    (forall i j, Ne i j -> dotProduct (f i) (f j) = 0)

theorem extra_iff (r c : Labels q n) :
    Iff (Extra (p.square r c) k) (Exists fun s => (p.pick s).Adds k) := by
  let X := p.square r c
  have row (s) (i) : (fun j => X (r (shuffle s (.inl i))) (c j)) = (p.pick s).keep i := by
    funext j
    rw [show X = label r c p.rows from rfl,label_apply,p.picked]
  constructor
  . intro h
    cases h
    rename_i g hg
    cases ((p.square_realizes r c).cover (fun i => forall t, dotProduct (X i) (g t) = 0)).mp hg.2.2
    rename_i s hs
    refine Exists.intro s (Exists.intro (fun i j => g i (c j)) (And.intro
      (fun i => And.intro (fun j => hg.1 _ _) ?_) ?_))
    . intro j
      rw [<- row,<- relabel_dot]
      exact hs j i
    intro i j ne
    rw [<- relabel_dot]
    exact hg.2.1 i j ne
  intro h
  cases h
  rename_i s hs
  cases hs
  rename_i f hf
  let g : Fin k -> Fin n -> Int := fun i j => f i (c.symm j)
  have e (i) : (fun j => g i (c j)) = f i := by funext j; simp [g]
  refine Exists.intro g (And.intro (fun i j => (hf.1 i).1 _) (And.intro ?_ ?_))
  . intro i j ne
    rw [relabel_dot c,e,e]
    exact hf.2 i j ne
  apply ((p.square_realizes r c).cover (fun i => forall t, dotProduct (X i) (g t) = 0)).mpr
  refine Exists.intro s ?_
  intro i t
  rw [relabel_dot c,row,e]
  exact (hf.1 t).2 i

theorem short_bound (eq : q % 2 = 0) (hk : p.Adds k) {w : Vec q}
    (hw : p.L w) (ho : forall i, w i % 2 = 1) :
    (k:Int) * a q <= dotProduct w w := by
  cases hk
  rename_i f hf
  have v (i) := (p.addition_iff eq).mp (hf.1 i)
  let C (i) := Classical.choose (v i)
  let D (i) := Classical.choose (Classical.choose_spec (v i))
  have e (i) : And (f i = join (C i) (D i)) (And (p.UnitLine (C i)) (p.Rel (C i) (D i))) :=
    Classical.choose_spec (Classical.choose_spec (v i))
  have gram (i j) : dotProduct (C i) (C j) = if i=j then a q else 0 := by
    split
    . subst j
      exact (e i).2.1.2
    rename_i ne
    apply (p.orth_iff (e i).2.2 (e j).2.2).mp
    rw [<- (e i).1,<- (e j).1]
    exact hf.2 i j ne
  have step (i) : a q * a q <= dotProduct (C i) w * dotProduct (C i) w := by
    have hz := odd_dot (c := C i) (by rw [(e i).2.1.2]; unfold a; omega) ho
    cases p.integral eq (e i).2.1.1 hw
    rename_i t ht
    have hn : Ne t 0 := by
      intro h
      rw [ht,h,mul_zero] at hz
      contradiction
    have hab := p.apos
    rcases (show Or (t <= -1) (1 <= t) by omega) with h|h
    . have hle : dotProduct (C i) w <= -a q := by nlinarith
      nlinarith
    have hle : a q <= dotProduct (C i) w := by nlinarith
    nlinarith
  have bound := le_trans (sum_le_sum (s := univ) fun i _ => step i) (bessel C p.apos gram w)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at bound
  apply le_of_mul_le_mul_left _ p.apos
  convert bound using 1
  ring

end Pair
end NearMiss.Levels.Completion
