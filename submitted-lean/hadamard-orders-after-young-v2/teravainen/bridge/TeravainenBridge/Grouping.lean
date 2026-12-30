import TeravainenBridge.Variation

/-! The three cases in arXiv:2204.03754v4, proof of Lemma 4.3. -/

open Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

variable {X R : Real} {m : Nat} (b : Blocks X m) {I : Finset Int} {g : Weight}

structure Blocks.Moments (I : Finset Int) (R : Real) : Prop where
  second : forall S : Finset (Fin m), moment 2 (asArith (S.prod b.f)) R
  fourth : forall S : Finset (Fin m), moment 4 (asArith (S.prod b.f)) (R^2)
  short : I.sum (fun n => Norm.norm (asArith (univ.prod b.f) n.toNat) ^ 2) <= I.card * R

theorem Blocks.component (h : Blocks.Large X R b.Y) (hr : 8 * Real.log X <= R)
    (hc : agrees I g (asArith (univ.prod b.f)))
    (hy : X / 2^20 <= b.Y /\ b.Y <= 3*X) (hm : b.Moments I R) :
    Component X I R g := by
  have hs := b.sum h.hy
  have hu {S : Finset (Fin m)} {r : Real} (hl : 0 <= r) (hu : r <= 1)
      (hh : S.sum b.alpha <= r) :
      supported (asArith (S.prod b.f)) 1 (R * X^r) :=
    fun n hn hv => And.intro (by exact_mod_cast (show 1 <= n from hn)) (b.upper h hl hu hh hn hv)
  by_cases hi : exists i, 3/8 <= b.alpha i
  next =>
    cases hi with | intro i hi =>
    let S := univ.erase i
    have ht : S.sum b.alpha + b.alpha i = 1 :=
      (sum_erase_add univ _ (mem_univ i)).trans hs
    refine Or.inl (Exists.intro (asArith (S.prod b.f)) (Exists.intro (asArith (b.f i))
      (And.intro ?_ (And.intro (hu (by norm_num) (by norm_num) (by linarith))
        (And.intro (hm.second S) (Exists.intro 1 (And.intro le_rfl
          (And.intro (by simpa using h.hr) (b.variation_bound h hr (by linarith))))))))))
    rw [<- convolve, show S.prod b.f * b.f i = _ from prod_erase_mul univ b.f (mem_univ i)]
    exact hc
  push Not at hi
  apply Or.inr
  by_cases hj : exists i j, Ne i j /\ 9/16 <= b.alpha i + b.alpha j
  next =>
    cases hj with | intro i hj =>
    cases hj with | intro j hj =>
    let A := univ.erase j
    let S := A.erase i
    have hin : i IN A := mem_erase.mpr (And.intro hj.1 (mem_univ i))
    have ht : S.sum b.alpha + b.alpha i + b.alpha j = 1 := by
      rw [show S.sum b.alpha + b.alpha i = _ from sum_erase_add _ _ hin,
        show A.sum b.alpha + b.alpha j = _ from sum_erase_add univ _ (mem_univ j), hs]
    refine Or.inl (Exists.intro (asArith (S.prod b.f)) (Exists.intro (asArith (b.f i))
      (Exists.intro (asArith (b.f j)) (And.intro ?_ (And.intro
        (hu (by norm_num) (by norm_num) (by linarith [hj.2])) (And.intro (hm.second S)
        (Exists.intro 1 (And.intro le_rfl (And.intro (by simpa using h.hr)
          (And.intro (b.variation_bound h hr (by linarith [hi j, hj.2]))
            (b.variation_bound h hr (by linarith [hi i, hj.2]))))))))))))
    rw [<- convolve, <- convolve, show S.prod b.f * b.f i = _ from prod_erase_mul _ b.f hin,
      show A.prod b.f * b.f j = _ from prod_erase_mul univ b.f (mem_univ j)]
    exact hc
  push Not at hj
  cases two hs hi hj with | intro S hS =>
  refine Or.inr (And.intro ?_ (And.intro (b.balanced hc h.hy hy hi) ?_))
  next =>
    refine Exists.intro (asArith (S.prod b.f)) (Exists.intro (asArith ((univ \ S).prod b.f))
      (And.intro ?_ (And.intro ?_ (And.intro (hm.second S) (hm.fourth _)))))
    next =>
      rw [<- convolve, mul_comm, prod_sdiff (subset_univ S)]
      exact hc
    next =>
      intro n hn hv
      exact And.intro (b.lower h hS.1 hn hv) (b.upper h (by norm_num) (by norm_num) hS.2 hn hv)
  next =>
    exact le_trans (sum_le_sum (fun i hi => le_of_eq (by rw [hc i hi]))) hm.short

end Teravainen.Identity
