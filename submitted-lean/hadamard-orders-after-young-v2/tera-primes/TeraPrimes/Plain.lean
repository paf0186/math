import TeraPrimes.Nil

/-! Step zero, T (7.28). The progression modulus is recovered from
the correlation and the pointwise bound. -/

open Finset Real Review.Lemma1 Teravainen Filter
noncomputable section
namespace TeraPrimes

def Plain (I : Finset Int) (X R : Real) : Prop :=
  exists P : Finset Int, exists r : Nat, Progression I P r /\
    Big I P (errorWeight X) (fun _ => 1) R

theorem Plain.mono {I : Finset Int} {X R B : Real} (h : Plain I X R) (hr : R <= B) :
    Plain I X B := by
  cases h with | intro P h =>
  cases h with | intro r h =>
  exact Exists.intro P (Exists.intro r (And.intro h.1 (h.2.mono hr)))

theorem at_zero {S : NilData} {k : Nat} {I : Finset Int} {X R : Real} (hr : 0 <= R)
    (hd : Detect S k 0 I X R) : Plain I X R := by
  cases hd with | intro P hd =>
  cases hd with | intro r hp =>
  cases hp.2 with | intro F hf =>
  cases hf.1.zero rfl with | intro c hc =>
  refine Exists.intro P (Exists.intro r (And.intro hp.1 ?_))
  have hn : Norm.norm c <= 1 := by rw [<- hc 0]; exact hf.1.unit 0
  have h : corr P (errorWeight X) F = corr P (errorWeight X) (fun _ => 1) * c := by
    simp [corr, hc, sum_mul]
  have b := hf.2
  unfold Big at b
  rw [h, _root_.norm_mul] at b
  exact b.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hn) hr)

theorem no_plain {e a : Real} (he : 0 < e) (ha : Small a) :
    large X, Major X -> forall I, Window e X I -> Not (Plain I X (scale X a)) := by
  filter_upwards [room_large, pointwise ha.1, ha.big 3, ha.below 3,
    eventually_ge_atTop 6] with X hroom hf hb hw hx
  intro hm I hi hp
  have hl := hi.long he (by linarith)
  have room := hroom _ hl
  let R := scale X a
  have rp : 0 < R := scale_pos _ _
  have hn := room.pos
  have hr : 2 * R ^ 2 <= cutoff X := by
    refine le_trans ?_ hw
    change 2 * R ^ 2 <= R ^ 3
    have h2 : 2 <= R := by unfold R; linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg R)]
  have ht : 2 * R ^ 2 <= (I.card : Real) := by
    refine hr.trans (le_trans ?_ room.sieve)
    have h1 : 1 <= cutoff X := by linarith [room.hw]
    calc
      _ = cutoff X ^ 1 := by simp
      _ <= _ := by gcongr; omega
  cases hp with | intro P hp =>
  cases hp with | intro r h =>
  have hm' := hm I hi.inside hl P r h.1 ((h.2.modulus_le h.1 rp (hf I hi.inside)
    (by intro n; simp) ht).trans hr)
  have hb' : (I.card : Real) <= R * |P.sum (delta (cutoff X))| := by
    simpa [Big, corr, errorWeight, complexify, <- Complex.ofReal_sum, R] using h.2
  have hle := hb'.trans (mul_le_mul_of_nonneg_left hm' rp.le)
  have wp := scale_pos X (1 / 10)
  change 0 < cutoff X at wp
  field_simp at hle
  have : 3 <= R := hb
  nlinarith

theorem base (S : NilData) (k : Nat) {e : Real} (he : 0 < e)
    (hm : large X, Major X) : Uniform S k 0 e := by
  have ha : Small (1/20) := And.intro (by norm_num) (by norm_num)
  refine Exists.intro _ (And.intro ha ?_)
  filter_upwards [no_plain he ha, hm] with X h m
  intro I hi j hj hd
  have : j = 0 := by omega
  subst j
  exact h m I hi (at_zero (scale_pos _ _).le hd)

end TeraPrimes
