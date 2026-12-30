import TeravainenBridge.Packets

/-! From single dyadic products to the arithmetic expansion in
Teravainen, arXiv:2610.03707v2, Lemma 6.6, p. 37. -/

open Filter Finset Real TeraPrimes
noncomputable section
namespace Teravainen.Identity

/-- Classification and moments for one dyadic product in (6.27).
Matomaki, Shao, Tao and Teravainen, arXiv:2204.03754v4, proof of
Lemma 4.3(i) to (iii), Lemma 2.20(i),(ii) and Lemma 2.17. -/
def Classification (e : Real) : Prop :=
  exists C : Nat, large X, forall R, log X ^ C <= R ->
    forall I, Window e X I -> forall p : Indices X, Component X I R (weight X p)

theorem expansion_of_boxes {X R : Real} {I : Finset Int}
    (hx : 3 <= X) (hl : 10240 <= log X) (hi : Inside X I) (hr : log X ^ 41 <= R)
    (h : forall p : Indices X, Component X I R (weight X p)) : Expansion X I R := by
  let e := (Fintype.equivFin (Indices X)).symm
  have hm := count_and_mass hx hl
  refine Exists.intro (Fintype.card (Indices X)) (And.intro (hm.1.trans hr)
    (Exists.intro (fun i => coefficient (e i)) (Exists.intro (fun i => weight X (e i))
      (And.intro ?_ (And.intro ?_ (fun i => h _))))))
  next =>
    refine le_trans ?_ (hm.2.trans hr)
    exact le_of_eq (Fintype.sum_equiv e _ _ (fun _ => rfl))
  next =>
    intro n hn
    have hx' := hi n hn
    have hn0 : 0 <= n := by exact_mod_cast (show 0 <= (n : Real) by linarith [hx'.1])
    exact (identity hx hn0 hx'.2).trans (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem heathBrown {e : Real} (h : Classification e) : HeathBrown e := by
  cases h with | intro C h =>
  refine Exists.intro (max C 41) ?_
  filter_upwards [h, eventually_ge_atTop 3, log_large 10240] with X hc hx hl
  intro R hr I hi
  have h1 : 1 <= log X := by linarith
  exact expansion_of_boxes hx hl hi.inside (le_trans (by gcongr; omega) hr)
    (hc R (le_trans (by gcongr; omega) hr) I hi)

theorem classify {e : Real} (h : ProductMoments e) : Classification e := by
  cases h with | intro C h =>
  refine Exists.intro (max C 2) ?_
  filter_upwards [h, log_large 1000, log_large (Real.exp 30), eventually_gt_atTop 1]
    with X hm hx hl hx'
  intro R hr I hi p
  have h1 : 1 <= log X := by linarith
  have h2 : log X ^ 2 <= R := le_trans (by gcongr; omega) hr
  have hR : log X <= R := by nlinarith
  have hr' : 1 <= R := h1.trans hR
  have hr'' : 30 <= log R := by
    rw [<- Real.log_exp 30]
    exact Real.log_le_log (Real.exp_pos _) (hl.trans hR)
  by_cases hz : forall n, n IN I -> weight X p n = 0
  next => exact zero_component hr' hz
  push Not at hz
  cases hz with | intro n hn =>
  have hn' : Ne (boxTerm (root X) ArithmeticFunction.log p.2) 0 := by
    intro h0
    exact hn.2 (by simp [weight, h0])
  cases packet hx' p hn' with | intro m hb =>
  cases hb with | intro b hb =>
  have hc : agrees I (weight X p) (asArith (univ.prod b.f)) := by
    intro n _
    rw [hb]
    rfl
  have hy := b.size hi.inside hc hn.1 hn.2 (by linarith)
  exact b.component (b.large_of_bounds hx' hx hr' hr'' hy) (by nlinarith) hc hy
    (hm R (le_trans (by gcongr; omega) hr) I hi m b hy.1 hy.2)

end Teravainen.Identity
