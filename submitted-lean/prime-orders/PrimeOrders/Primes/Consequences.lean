import PrimeOrders.Primes.Success

/- Upper bounds for failures, and passage from absolute counts to
   fractions in a sample with prescribed valuation. -/
open Filter Finset
open scoped Classical
noncomputable section
namespace Young.PrimeOrders.Primes

theorem count_mono {F K : Nat -> Prop} {x : Real}
    (sub : forall p : Nat, p.Prime -> Odd p -> F p -> K p) :
    countAll F x <= countAll K x := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro p hp
  have mem := mem_filter.mp hp
  have odd := mem_filter.mp mem.1
  exact mem_filter.mpr (And.intro mem.1 (sub p (mem_filter.mp odd.1).2 odd.2 mem.2))

theorem at_mono {F K : Nat -> Prop} {x : Real} {j : Nat}
    (sub : forall p : Nat, p.Prime -> Odd p -> F p -> K p) :
    countAt F x j <= countAt K x j :=
  count_mono fun p pr odd h => And.intro h.1 (sub p pr odd h.2)

theorem count_at_le (F : Nat -> Prop) (x : Real) (j : Nat) :
    countAt F x j <= countAll F x := count_mono fun _ _ _ h => h.2

theorem global_mono {F K : Nat -> Prop} {f : Real -> Real}
    (sub : forall p : Nat, p.Prime -> Odd p -> F p -> K p)
    (up : GlobalUpper K f) : GlobalUpper F f := by
  refine up.elim fun C h => Exists.intro C (And.intro h.1 ?_)
  filter_upwards [h.2] with x b
  exact And.intro ((count_mono sub).trans b.1) fun j hj cap =>
    (at_mono sub).trans (b.2 j hj cap)

theorem matching {F : Nat -> Prop} {d : Mode} (sum : SumBlocks)
    (up : BlockUpper F (rate d))
    (low : forall j : Nat, 1 <= j -> BlockLower F (rate d) j) : Matches F d := by
  have fixed := fun j (hj : 1 <= j) => (sum F d).2 j hj (low j hj)
  refine And.intro ((sum F d).1 up) (And.intro ?_ fixed)
  refine (fixed 1 le_rfl).elim fun c h => Exists.intro c (And.intro h.1 ?_)
  filter_upwards [h.2] with x b
  exact b.trans (count_at_le _ _ _)

theorem actual_failures {d : Mode} (mat : MatrixWidth) (bound : Misses d) :
    GlobalUpper fails (rate d) := by
  refine (bound.and (failures_subset mat d)).exists.elim fun b h => ?_
  exact global_mono h.2 h.1.1

theorem uniform_of_sample (bound : Misses .extended) (lower : SampleLower) :
    Uniform := by
  refine lower.elim fun c hc => hc.elim fun c0 h => ?_
  have cp := h.1
  have c0p := h.2.1
  filter_upwards [bound] with b hb
  refine hb.1.elim fun C u => ?_
  have Cp := u.1
  refine Exists.intro (C/c) (Exists.intro c0
    (And.intro (by positivity) (And.intro c0p ?_)))
  filter_upwards [u.2, h.2.2, Real.tendsto_log_atTop.eventually (eventually_ge_atTop c0),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1), eventually_gt_atTop 0]
    with x up low big one xp j j1 cap
  have lp : 0 < Real.log x := by linarith
  have l2 := Real.log_nonneg one
  have p : 0 <= rate .extended x := Real.rpow_nonneg (by positivity) _
  have pos := low j j1 cap
  have range : (2 : Real)^j <= Real.sqrt x := by
    apply cap.trans
    field_simp
    exact big
  refine And.intro (lt_of_lt_of_le (by positivity) pos) ((up.2 j j1 range).trans ?_)
  calc
    _ = (C/c) * rate .extended x * (c*(x/2^j)/Real.log x) := by field_simp
    _ <= _ := mul_le_mul_of_nonneg_left pos (by positivity)

theorem few_from_original_rate (bound : GlobalUpper (fun p => Not (Predecessor p))
    (rate .original)) : FewMisses := by
  refine bound.elim fun C h => ?_
  have cp := h.1
  intro e ep
  have inf := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := Real))
  have small := (tendsto_rpow_atTop (by norm_num : (0 : Real) < 1/40)).comp inf
  filter_upwards [small.eventually (eventually_ge_atTop (2*C/e)),
    (tendsto_natCast_atTop_atTop (R := Real)).eventually h.2,
    (tendsto_natCast_atTop_atTop (R := Real)).eventually
      (PrimesReview.log_pow_le_rpow 1 (2/e) (by norm_num : (0 : Real) < 1)),
    log_large 1, eventually_ge_atTop 1] with x br up poly big one
  have xp : (0 : Real) < x := by exact_mod_cast (show 0 < x by omega)
  have lp : 0 < Real.log x := by linarith
  change 2*C/e <= Real.log x ^ (1/40 : Real) at br
  change 2/e * Real.log x^1 <= (x : Real)^(1 : Real) at poly
  rw [pow_one, Real.rpow_one] at poly
  have rate_le : C*rate .original x <= e/2 := by
    change C * Real.log x ^ (-1/40 : Real) <= _
    rw [neg_div, Real.rpow_neg lp.le, <- div_eq_mul_inv]
    field_simp
    field_simp at br
    linarith
  have tiny : 1 <= (e/2)*((x : Real)/Real.log x) := by
    field_simp
    field_simp at poly
    linarith
  let F := fun p => Not (Predecessor p)
  let S := @Finset.filter Nat F (Classical.decPred F) (oddPrimes x)
  have inc : Set.Subset (missesPred x : Set Nat) (insert 2 S : Finset Nat) := by
    intro p hp
    by_cases two : p = 2
    . exact mem_insert.mpr (Or.inl two)
    have pm := mem_filter.mp hp
    have odd := (mem_filter.mp pm.1).2.odd_of_ne_two two
    apply mem_insert.mpr
    right
    let dec : DecidablePred F := Classical.decPred F
    apply mem_filter.mpr
    refine And.intro ?_ pm.2
    rw [oddPrimes, Nat.floor_natCast]
    exact mem_filter.mpr (And.intro pm.1 odd)
  have card : (missesPred x).card <= S.card + 1 :=
    (card_le_card (show forall p : Nat, Membership.mem (missesPred x) p ->
      Membership.mem (insert 2 S) p from fun _ hp => inc hp)).trans (card_insert_le _ _)
  have siz : ((missesPred x).card : Real) <= (S.card : Real)+1 := by exact_mod_cast card
  have cnt : (S.card : Real) <= C*x/Real.log x * rate .original x := up.1
  calc
    _ <= (S.card : Real) + 1 := siz
    _ <= C*x/Real.log x * rate .original x + (e/2)*(x/Real.log x) := add_le_add cnt tiny
    _ = (C*rate .original x + e/2)*(x/Real.log x) := by ring
    _ <= _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem conclusions_of_misses (mat : MatrixWidth) (bound : Misses .original) : Conclusions := by
  refine (eventually_atTop.mp (fits mat)).elim fun b ready => ?_
  refine (bound.and (eventually_ge_atTop b)).exists.elim fun t h => ?_
  have good := fun X (tx : t <= X) => ready X (h.2.trans tx)
  apply conclusions
  apply few_from_original_rate
  refine global_mono ?_ h.1.1
  intro p _ _ no yes
  exact no (pred_of_test good (fun x r _ => eligible_fill good .original x r) yes)

end Young.PrimeOrders.Primes
