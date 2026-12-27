/- Source: young/mesh-2313, MeshProgressions.lean. -/
import WithBV.Sharp.MeshWindows
import WithBV.Sharp.MeshPairBound

open Finset Young Young.Explicit Young.Explicit3 ReviewMoments MeshWindows
open ReviewCutoff (BMORTheorem12 specializeBMOR pairCount_weak D)
open ButsonTowers.ShortIntervalBound hiding tower
open ButsonTowers.ShortIntervalLengths

namespace MeshProgressions

theorem splitBound {H y : ℝ} {k K : ℕ}
    (h30 : 10^30 ≤ H) (hkH : (2:ℝ)^(k+1) * 10^27 ≤ H)
    (hLe : Real.log y = Real.exp H) (hK : K + 4 ≤ 2*(k+1)) :
    2 * (2:ℝ)^K ≤ Real.sqrt (Real.log y) ∧ (10:ℝ)^30 ≤ Real.sqrt (Real.log y) := by
  have sq : H^2 / 8 ≤ Real.sqrt (Real.log y) := by
    have es : Real.sqrt (Real.log y) = Real.exp (H/2) := by
      rw [hLe, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    rw [es]
    have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ H/2 by linarith)
    nlinarith
  have hh : (2:ℝ)^(k+1) ≤ H := by
    have := pow_pos (show (0:ℝ) < 2 by norm_num) (k+1)
    linarith
  have up : (2:ℝ)^(K+4) ≤ H^2 := by
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hK).trans
    rw [mul_comm 2 (k+1),pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh 2
  rw [pow_add] at up
  exact ⟨by linarith,by nlinarith [sq_nonneg (H-8)]⟩

theorem bitsOfPredecessor {p t : ℕ} {y : ℝ} (ht : t ≤ 100000)
    (p0 : p.Prime) (pm : 2^t ∣ p-1) (py : p ≤ ⌊y⌋₊)
    (lt : y < 2^Balanced.cap) (hp : (10:ℝ)^30 ≤ Real.log p) :
    ∃ s ∈ Icc 100000 Balanced.cap, ∃ z ∈ Ico (2^(s-1)) (2^s), p = Two.predecessorAt t z := by
  obtain ⟨z,eq⟩ := pm
  have bound : (2:ℕ)^(t+100000) < p := by
    have hlog : Real.log ((2:ℝ)^(t+100000)) < Real.log p := by
      rw [Real.log_pow]
      have h : ((t+100000:ℕ):ℝ) ≤ 200000 := by exact_mod_cast (show t+100000 ≤ 200000 by omega)
      have h2 := Real.log_two_lt_d9
      nlinarith
    by_contra! le
    exact (not_le_of_gt hlog) (Real.log_le_log (by exact_mod_cast p0.pos) (by exact_mod_cast le))
  rw [pow_add] at bound
  have zlo : 2^100000 ≤ z := Nat.le_of_mul_le_mul_left (by omega : 2^t * 2^100000 ≤ 2^t * z) (by positivity)
  have zp : 0 < z := lt_of_lt_of_le (by positivity) zlo
  have yp : 0 ≤ y := by
    by_contra! neg
    rw [Nat.floor_of_nonpos neg.le] at py
    exact (not_le.mpr p0.pos) py
  have plim : p < 2^Balanced.cap := by exact_mod_cast ((Nat.cast_le.mpr py).trans (Nat.floor_le yp)).trans_lt lt
  have zlim : z < 2^Balanced.cap := by
    have := Nat.le_mul_of_pos_left z (by positivity : 0 < 2^t)
    omega
  have lo := (Nat.le_log2 zp.ne').mpr zlo
  have hi := (Nat.log2_lt zp.ne').mpr zlim
  refine ⟨z.log2+1,mem_Icc.mpr ⟨by omega,hi⟩,z,mem_Ico.mpr
    ⟨(Nat.le_log2 zp.ne').mp (by omega),(Nat.log2_lt zp.ne').mp (by omega)⟩,?_⟩
  unfold Two.predecessorAt
  have := p0.pos
  omega

theorem windows_weak (bmor : BMOR12) (helfgott : HelfgottWeak)
    {k K m : ℕ} (hm : 103 ≤ m) (hk : k+94 ≤ m) (hK : K+4 ≤ 2*(k+1))
    (ht : k+2 ≤ 100000) {y : ℝ} (lo : tower m / 2000 ≤ y) (hi : y < 2^Balanced.cap) :
    Two.PrimeWindowsAt (k+2) K (10^26) y := by
  obtain ⟨H,h30,hkH,hLe,y0,P,re,sz,pr⟩ := fixedSupply bmor hm hk y lo
  obtain ⟨wide,big⟩ := splitBound h30 hkH hLe hK
  refine ⟨P,Icc 100000 Balanced.cap,fun _ h => mem_Icc.mp h,?_,sz,?_⟩
  · linarith only [losses (k+2) Balanced.cap,re]
  intro p hp
  obtain ⟨prime,odd,le,dvd,lp1,lp2⟩ := pr p hp
  obtain ⟨l, hl1, hl2, hkl, c1, c2, c3, c4, c4b, c5⟩ :=
    wideSizes y K p H h30 hLe y0 wide prime.pos lp1 lp2
  exact ⟨prime,odd,primeData_of bmor (pairCount_weak bmor helfgott) momentHyp y K p l _ _
    rfl rfl hl1 hl2 hkl c1 c2 c3 c4 c4b c5 prime.pos,
    bitsOfPredecessor ht prime dvd le hi (by linarith only [big,lp1])⟩

theorem cutoff_of_published_weak (bmor : BMORTheorem12) (helfgott : HelfgottWeak)
    (x : ℝ) (hx : tower 2313 ≤ x) : x / 3264000000 < D x := by
  rcases le_total (tower 2864) x with h|h
  · exact MeshPairBound.cutoff_of_published_weak bmor helfgott x h
  have xp := lt_of_lt_of_le (by unfold tower; positivity : 0 < tower 2313) hx
  apply cutoff_pos x xp
  intro y lo hi
  have bound := Balanced.below_cap (hi.trans h) (by rw [Balanced.topIndex_eq]; decide)
  have b := specializeBMOR bmor
  have few := MeshResidues.few b
  have short := Balanced.shortAt (by decide : 377 ≤ 1103) (MeshResidues.reps (by decide) few)
  have input := windows_weak b helfgott (k := 2219) (K := 2770) (m := 2313)
    (by decide) (by decide) (by decide) (by decide)
    ((div_le_div_of_nonneg_right hx (by norm_num : (0:ℝ) ≤ 2000)).trans lo) bound
  have widths : WidthsThrough ⌊y⌋₊ 2770 := by
    intro n hn hn'
    have le := (Nat.cast_le.mpr hn').trans (Nat.floor_le (show 0 ≤ y by linarith))
    have lim : n < 2^Balanced.cap := by exact_mod_cast le.trans_lt bound
    obtain ⟨v,_,eq,s,col⟩ := MeshResidues.packets b n hn lim
    exact ⟨v,by omega,certificateWidth s col⟩
  obtain ⟨S,A,W,hS,rest⟩ := Two.retained_at (D := 10^13) few short input (by norm_num) widths
  exact ⟨S,A,W,by norm_num at hS ⊢; exact hS,rest⟩

theorem windows (bmor : BMOR12) (helfgott : HelfgottMain)
    {k K m : ℕ} (hm : 103 ≤ m) (hk : k+94 ≤ m) (hK : K+4 ≤ 2*(k+1))
    (ht : k+2 ≤ 100000) {y : ℝ} (lo : tower m / 2000 ≤ y) (hi : y < 2^Balanced.cap) :
    Two.PrimeWindowsAt (k+2) K (10^26) y :=
  windows_weak bmor (helfgottWeak_of_main helfgott) hm hk hK ht lo hi

theorem cutoff_of_published (bmor : BMORTheorem12) (helfgott : HelfgottMain)
    (x : ℝ) (hx : tower 2313 ≤ x) : x / 3264000000 < D x :=
  cutoff_of_published_weak bmor (helfgottWeak_of_main helfgott) x hx

end MeshProgressions
