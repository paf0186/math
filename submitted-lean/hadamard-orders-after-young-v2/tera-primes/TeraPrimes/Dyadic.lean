import TeraPrimes.Components

/-! Dyadic restriction of the first Type II variable on T p. 46. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def Dyadic (I : Finset Int) (X R : Real) (f : Weight) : Prop :=
  exists a b, agrees I f (convolution a b) /\
    supported a (X ^ (3/8 : Real) / R) (R * X ^ (5/8 : Real)) /\
    moment 2 a R /\ moment 4 b (R ^ 2) /\
    exists A : Nat, 0 < A /\ forall d, 0 < d -> Ne (a d) 0 -> A < d /\ d <= 2*A

def bin (a : Arith) (j d : Nat) := if Nat.log 2 (d-1) = j then a d else 0

def bins (X : Real) := range (Nat.log 2 (Nat.floor X) + 1)

theorem bin_cost {a : Real} (ha : 0 < a) : large X, 2 * ((bins X).card : Real) <= scale X a := by
  filter_upwards [eventually_ge_atTop 1, log_large 10, log_pow_scale ha 2] with X hx hl hs
  have hf : 1 <= Nat.floor X := Nat.le_floor (by simpa)
  let j := Nat.log 2 (Nat.floor X)
  have hb : (2 : Real) ^ j <= X := by
    refine le_trans ?_ (Nat.floor_le (by linarith : 0 <= X))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : Ne (Nat.floor X) 0)
  have h := log_le_log (by positivity) hb
  rw [log_pow] at h
  have h2 : (0 : Real) <= j := by positivity
  unfold bins
  rw [card_range, Nat.cast_add, Nat.cast_one]
  change 2 * ((j : Real)+1) <= _
  nlinarith [log_two_gt_d9]

theorem bin_range {a : Real} (ha : Small a) :
    large X, 1 < X ^ (3/8 : Real) / scale X a /\ scale X a * X ^ (5/8 : Real) <= X := by
  filter_upwards [eventually_gt_atTop 1, scale_rpow (by linarith [ha.2] : a < 1)
    (by norm_num : (0 : Real) < 1/4)] with X hx hs
  have xp : 0 < X := by linarith
  have hr := scale_pos X a
  have hl := hs.trans_lt (rpow_lt_rpow_of_exponent_lt hx
    (show (1 : Real)/4 < 3/8 by norm_num))
  refine And.intro (by field_simp; exact hl) ?_
  calc
    _ <= X ^ (3/8 : Real) * X ^ (5/8 : Real) := by gcongr
    _ = X := by rw [<- rpow_add xp]; norm_num

theorem in_bin {a : Arith} {L U X : Real} {d : Nat} (h : supported a L U)
    (hu : U <= X) (hd : 0 < d) (hn : Ne (a d) 0) : Nat.log 2 (d-1) IN bins X := by
  have h1 : d <= Nat.floor X := Nat.le_floor ((h d hd hn).2.trans hu)
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (by omega)))

theorem bin_sum {a b : Arith} {L U X : Real} (h : supported a L U) (hu : U <= X) (n : Nat) :
    convolution a b n = (bins X).sum (fun j => convolution (bin a j) b n) := by
  unfold convolution
  rw [sum_comm (s := bins X)]
  refine sum_congr rfl fun d hd => ?_
  rw [<- sum_mul]
  by_cases he : a d = 0
  next => simp [bin, he]
  have hm := in_bin h hu (Nat.pos_of_mem_divisors hd) he
  simp [bin, hm]

theorem bin_type {a b : Arith} {X R : Real} {I : Finset Int}
    (hs : supported a (X ^ (3/8 : Real) / R) (R * X ^ (5/8 : Real)))
    (hl : 1 < X ^ (3/8 : Real) / R) (hm : moment 2 a R) (hn : moment 4 b (R^2)) (j : Nat) :
    Dyadic I X R (fun n => convolution (bin a j) b n.toNat) := by
  have hg (d : Nat) (h : Ne (bin a j d) 0) : Nat.log 2 (d-1) = j /\ Ne (a d) 0 := by
    unfold bin at h
    split at h
    next he => exact And.intro he h
    next => exact False.elim (h rfl)
  refine Exists.intro (bin a j) (Exists.intro b (And.intro (fun _ _ => rfl)
    (And.intro (fun d hd h => hs d hd (hg d h).2) (And.intro ?_ (And.intro hn ?_)))))
  next =>
    intro Y
    refine le_trans (sum_le_sum ?_) (hm Y)
    intro i _
    unfold bin
    split
    next => exact le_rfl
    next => simp
  next =>
    refine Exists.intro (2^j) (And.intro (by positivity) ?_)
    intro d hd he
    have hs' := hl.trans_le (hs d hd (hg d he).2).1
    have h1 : 1 < d := by exact_mod_cast hs'
    rw [<- (hg d he).1, mul_comm 2, <- pow_succ]
    have h2 := Nat.pow_log_le_self 2 (show Ne (d-1) 0 by omega)
    have h3 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d-1)
    omega

theorem dyadic_split {a : Real} (ha : Small a) :
    large X, forall I P r f F, Progression I P r -> TypeII I X (scale X a) f ->
      Big I P f F (scale X a ^ 3) ->
      exists g, Dyadic I X (scale X a) g /\ Big I P g F (scale X a ^ 4) := by
  filter_upwards [bin_cost ha.1, bin_range ha] with X hcost hr
  intro I P r f F hp ht hb
  cases ht with | intro u hu =>
  cases hu with | intro v hv =>
  let g := fun j (n : Int) => convolution (bin u j) v n.toNat
  have eq : corr P f F = (bins X).sum (fun j => corr P (g j) F) := by
    unfold corr
    rw [sum_comm (s := bins X)]
    refine sum_congr rfl fun n hn => ?_
    rw [hv.1 n (hp.subset _ hn), bin_sum hv.2.1 hr.2, sum_mul]
  let R := scale X a
  have rp : 0 < R := scale_pos _ _
  have hsub : P SUB I := fun {_} h => hp.subset _ h
  have hi : 0 < (I.card : Real) := by
    exact_mod_cast (card_pos.mpr hp.2.1).trans_le (card_le_card hsub)
  by_contra! bad
  have hlow (j : Nat) : Norm.norm (corr P (g j) F) <= (I.card : Real) / R^4 := by
    have h := bad (g j) (bin_type hv.2.1 hr.1 hv.2.2.1 hv.2.2.2 j)
    change Not ((I.card : Real) <= R^4 * Norm.norm (corr P (g j) F)) at h
    field_simp
    linarith
  have hhi : Norm.norm (corr P f F) <= R / 2 * ((I.card : Real) / R^4) := by
    rw [eq]
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => hlow j)).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have : ((bins X).card : Real) <= R / 2 := by unfold R; linarith
    gcongr
  have h := le_trans hb (mul_le_mul_of_nonneg_left hhi (pow_nonneg rp.le 3))
  change (I.card : Real) <= R^3 * (R / 2 * ((I.card : Real) / R^4)) at h
  field_simp at h
  linarith

end TeraPrimes
