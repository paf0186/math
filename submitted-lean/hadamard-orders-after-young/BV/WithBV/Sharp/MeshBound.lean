/- Source: young/mesh-2313, MeshBound.lean. -/
import WithBV.Sharp.MeshPackets
import WithBV.Sharp.FixedMoments
import WithBV.Sharp.ReviewEstimates

/-!
# The density estimate for a specified packet cost

Use the two-product argument up to the limit of Balanced.cap, with
the previously proved three-product argument above tower 31000.
-/

namespace MeshBound

open Young Young.Explicit ReviewMoments Young.Explicit3
open ReviewCutoff (D three_cutoff_weak pairCount_weak BMORTheorem12 specializeBMOR)
open ButsonTowers.ShortIntervalBound hiding tower
open ButsonTowers.ShortIntervalLengths

theorem cutoffWith_weak {k m : ℕ} (hm : 103 ≤ m) (hk : k + 94 ≤ m)
    (base : Golay.Packets Balanced.cap (k+1))
    (bmor : BMOR12) (helfgott : HelfgottWeak) (x : ℝ) (hx : tower m ≤ x) :
    x / 3264000000 < D x := by
  rcases le_total (tower 31000) x with h|h
  · exact three_cutoff_weak bmor helfgott x h
  have xp := lt_of_lt_of_le (by unfold tower; positivity : 0 < tower m) hx
  apply cutoff_pos_of_estimates x xp
  intro y lo hi
  obtain ⟨P,re,sz,pr⟩ := fixedMoments bmor (pairCount_weak bmor helfgott) momentHyp hm hk y
    ((div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2000)).trans lo)
  refine ⟨k,P,?_,re,sz,pr⟩
  intro n hn hn'
  have yp : 0 ≤ y := by linarith
  have le := (Nat.cast_le.mpr hn').trans (Nat.floor_le yp)
  have lim : n < 2^Balanced.cap := by
    exact_mod_cast le.trans_lt (Balanced.below_cap (hi.trans h)
      (by rw [Balanced.topIndex_eq]; decide))
  obtain ⟨v,_,eq,s,col⟩ := base n hn lim
  exact ⟨v,by omega,certificateWidth s col⟩

theorem uniformWith {k m : ℕ} (hm : m < Balanced.topIndex) (hk : 32 ≤ k)
    (base : Golay.Packets Balanced.cap k)
    (above : ∀ x : ℝ, tower m ≤ x → x / 3264000000 < D x)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^k ≤ D x := by
  by_cases hi : tower m ≤ x
  · apply le_trans _ (above x hi).le
    apply div_le_div_of_nonneg_left (by linarith) (by norm_num)
    exact (show (3264000000:ℝ) ≤ 2^32 by norm_num).trans
      (pow_le_pow_right₀ (by norm_num) hk)
  have bound := Balanced.below_cap (lt_of_not_ge hi).le hm
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_pow]
  apply count_multiples hx (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega))
  intro n hn le
  have l := (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^k)).trans le
  have lim : n < 2^Balanced.cap := by
    have e := (Nat.cast_le.mpr l).trans (Nat.floor_le (show 0 ≤ x by linarith))
    exact_mod_cast e.trans_lt bound
  obtain ⟨v,_,eq,s,col⟩ := base n hn lim
  exact largePower (certificateWidth s col) eq.ge

theorem cutoff_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 3416 ≤ x) : x / 3264000000 < D x :=
  cutoffWith_weak (k := 3322) (by decide) (by decide)
    (MeshPackets.packets (specializeBMOR bmor)) (specializeBMOR bmor) helfgott x hx

theorem uniform_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^3323 ≤ D x :=
  uniformWith (m := 3416) (by rw [Balanced.topIndex_eq]; decide) (by decide)
    (MeshPackets.packets (specializeBMOR bmor)) (cutoff_of_published_weak bmor helfgott) x hx

theorem cutoffWith {k m : ℕ} (hm : 103 ≤ m) (hk : k + 94 ≤ m)
    (base : Golay.Packets Balanced.cap (k+1))
    (bmor : BMOR12) (helfgott : HelfgottMain) (x : ℝ) (hx : tower m ≤ x) :
    x / 3264000000 < D x :=
  cutoffWith_weak hm hk base bmor (helfgottWeak_of_main helfgott) x hx

theorem cutoff_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 3416 ≤ x) : x / 3264000000 < D x :=
  cutoff_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

theorem uniform_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : 1 ≤ x) : x / 2^3323 ≤ D x :=
  uniform_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

end MeshBound
