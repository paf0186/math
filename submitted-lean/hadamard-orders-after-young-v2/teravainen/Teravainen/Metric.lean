import Teravainen.Malcev

/-! Right translation for the path metric of arXiv:2402.17994v3,
Definition 3.4, used in arXiv:2610.03707v2 just before (7.12). -/

open Finset
noncomputable section
namespace Teravainen.Malcev

variable {G : Type} [Group G] {m k s : Nat} {B : Real} (M : Space G m k s B)

private theorem costs_nonempty (x y : G) : (costs M x y).Nonempty := by
  let p : Nat -> G := fun n => if n = 0 then x else y
  exact Exists.intro _ (Exists.intro 1 (Exists.intro p
    (And.intro rfl (And.intro rfl rfl))))

private theorem costs_nonneg (x y : G) : 0 IN lowerBounds (costs M x y) := by
  intro a ha
  cases ha with | intro n ha =>
  cases ha with | intro p ha =>
  rw [ha.2.2]
  exact sum_nonneg fun _ _ => le_min (norm_nonneg _) (norm_nonneg _)

theorem distance_nonneg (x y : G) : 0 <= distance M x y :=
  le_csInf (costs_nonempty M x y) (costs_nonneg M x y)

theorem distance_right_le (x y z : G) : distance M (x*z) (y*z) <= distance M x y := by
  refine le_csInf (costs_nonempty M x y) ?_
  intro a ha
  cases ha with | intro n ha =>
  cases ha with | intro p ha =>
  refine csInf_le (Exists.intro 0 (costs_nonneg M (x*z) (y*z))) ?_
  refine Exists.intro n (Exists.intro (fun i => p i * z)
    (And.intro (congrArg (fun u => u*z) ha.1) (And.intro (congrArg (fun u => u*z) ha.2.1) ?_)))
  rw [ha.2.2]
  refine sum_congr rfl fun i _ => ?_
  simp [edge, mul_assoc]

theorem quotient_le (x y : G) : quotient M x y <= distance M x y := by
  unfold quotient
  refine csInf_le (Exists.intro 0 ?_) ?_
  next =>
    intro r h
    cases h with | intro a h =>
    cases h with | intro b h =>
    rw [h.2.2]
    exact distance_nonneg M _ _
  next =>
    exact Exists.intro 1 (Exists.intro 1 (And.intro M.lattice.one_mem
      (And.intro M.lattice.one_mem (by simp))))

theorem Observable.displacement {M : Space G m k s B} {F : G -> Complex}
    (hf : Observable M F) (x y z : G) :
    Norm.norm (F (x*z) - F (y*z)) <= B * distance M x y := by
  cases hf.lip with | intro U h =>
  cases h with | intro L h =>
  refine (h.2.2.2.2 _ _).trans ?_
  have le := (quotient_le M (x*z) (y*z)).trans (distance_right_le M x y z)
  exact (mul_le_mul_of_nonneg_left le h.2.1).trans
    (mul_le_mul_of_nonneg_right (by linarith [h.1, h.2.2.1]) (distance_nonneg M x y))

end Teravainen.Malcev
