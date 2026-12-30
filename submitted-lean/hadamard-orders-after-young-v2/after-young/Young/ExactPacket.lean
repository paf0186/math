import Young.Limits
import Young.BasePacket

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
open ButsonTowers.ShortIntervalDigits

namespace Young.Explicit

variable {P : ℕ → ℕ → Prop}

theorem chain_packet_tight (rules : Rules P) {d n w R : ℕ} (hw : 1 ≤ w)
    (weak : WeakThrough P w R) (chain : Chain d n) (cap : 2^d ≤ R) :
    P (w+2) (2^d*n) := by
  induction chain with
  | start => simpa using rules.widen (by omega : 1 ≤ w+2) rules.unit
  | @step d n z old factor _ ih =>
    have ds : 2^d ≤ R := by rw [pow_succ] at cap; omega
    have zpacket : P (w+2) z := by
      rcases factor with h | ⟨j,Q,lower,upper,odd,small,hz⟩
      · rw [h]; exact rules.widen (by omega) rules.unit
      · rw [hz]
        have positive : 0 < Q := by obtain ⟨k,hk⟩ := odd; omega
        have ej : 2*2^d-j ≤ j := by omega
        have er : 2*2^d-j ≤ R := by rw [pow_succ] at cap; omega
        exact digit_exact rules hw weak positive
          (small.trans_le (Nat.pow_le_pow_right (by decide) ej))
          (small.trans_le (Nat.pow_le_pow_right (by decide) er))
    have newPacket := rules.product (ih ds) zpacket
    simpa [pow_succ,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using newPacket

theorem reduce_excess_tight (rules : Rules P) {w d h t : ℕ} (hw : 1 ≤ w)
    (odd : Odd h) (weak : WeakThrough P w t) (dt : 2^d ≤ t) (ht : h < 2^t)
    (room : 2^(2*2^d-2) < h) (bits : h < 2^(8*2^d)) : P (2*w+3) (2^d*h) := by
  obtain ⟨n,chain,_,matched,bound⟩ := matching_product odd d
  have center := chain_packet_tight rules hw weak chain dt
  have small := bound.trans_lt room
  obtain ⟨M,hM,formula⟩ := remove_block small (Nat.two_pow_pos d) matched
  have zeroCase := formula 0
  simp only [Nat.zero_add,pow_zero,one_mul] at zeroCase
  have p1 : 1 ≤ 2^(2^d-1) := Nat.one_le_two_pow
  have mulBound := Nat.mul_le_mul_right M p1
  simp only [one_mul] at mulBound
  have msmall : M < 2^(8*2^d) := by omega
  have mt : M < 2^t := by omega
  obtain ⟨e,he,p⟩ := weak M hM mt
  have log_lt := (Nat.log2_lt hM.ne').mpr msmall
  unfold excess at he
  have level : e ≤ d+2^d-1 := by omega
  have fin := rules.insert (raise_excess rules hw level p) center
  rw [formula d] at fin
  convert fin using 1
  omega

theorem logarithmic_excess_tight (r : Rules P) {w t h : ℕ} (hw : 1 ≤ w)
    (odd : Odd h) (bound : h < 2^t) (weak : WeakThrough P w t) :
    ∃ e ≤ t.log2, P (2*w+3) (2^e*h) := by
  have pos : 0<h := by obtain ⟨k,hk⟩ := odd; omega
  let s := h.log2+1
  have st : s ≤ t := (Nat.log2_lt pos.ne').mpr bound
  by_cases small : s<8
  · obtain ⟨e,he,z⟩ := weak h pos bound
    have ez : e=0 := by unfold excess at he; dsimp [s] at small; omega
    exact ⟨e,by omega,r.widen (by omega) z⟩
  let d := s.log2-2
  have loglo : 3 ≤ s.log2 := (Nat.le_log2 (by omega : s ≠ 0)).mpr (by omega)
  have power : 2^s.log2=4*2^d := by
    rw [show s.log2=2+d by dsimp [d]; omega, pow_add]
    rfl
  have pLo := (Nat.le_log2 (by omega : s≠0)).mp (le_refl s.log2)
  have pHi := (Nat.log2_lt (by omega : s≠0)).mp (Nat.lt_succ_self s.log2)
  rw [power] at pLo
  rw [pow_succ,power] at pHi
  have base : 2^h.log2 ≤ h := (Nat.le_log2 pos.ne').mp (le_refl _)
  have room : 2^(2*2^d-2) < h := by
    apply lt_of_lt_of_le _ base
    apply Nat.pow_lt_pow_right (by decide)
    dsimp [s] at pLo
    have := Nat.two_pow_pos d
    omega
  have k : 2^d ≤ t := by omega
  have bits : h < 2^(8*2^d) := (Nat.log2_lt pos.ne').mp (by dsimp [s] at pHi; omega)
  have le : d ≤ t.log2 := by
    apply (Nat.le_log2 (by omega : t ≠ 0)).mpr
    exact k
  exact ⟨d,le,reduce_excess_tight r hw odd weak k bound room bits⟩

theorem exact_step_tight (r : Rules P) {f w t B : ℕ} (hw : 1 ≤ w)
    (room : 1+t.log2 ≤ B) (weak : WeakThrough P w t) (old : ExactThrough P f B) :
    ExactThrough P (2*w+f+4) t := by
  intro n hn nr
  obtain ⟨v,q,odd,hnq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hp : 0<q := by obtain ⟨k,h⟩ := odd; omega
  have qn : q ≤ n := by
    rw [hnq]
    simpa using Nat.mul_le_mul_right q (Nat.one_le_two_pow (n := v))
  have get : P (2*w+f+4) q := by
    let K := 1+t.log2
    let b := q % 2^K
    have blt : b < 2^K := Nat.mod_lt _ (Nat.two_pow_pos _)
    have dvd : 2 ∣ 2^K := by simp [K,pow_add]
    have oddB : Odd b := Nat.odd_iff.mpr (by
      dsimp [b]
      rw [Nat.mod_mod_of_dvd _ dvd]
      exact Nat.odd_iff.mp odd)
    have bp : 0<b := by obtain ⟨k,h⟩ := oddB; omega
    have center := old b bp (blt.trans_le (Nat.pow_le_pow_right (by decide) room))
    by_cases done : q=b
    · exact done ▸ r.widen (by omega) center
    have quot : q/2^K ≠ 0 := by
      have eq := Nat.mod_add_div q (2^K)
      intro h
      simp [h] at eq
      exact done eq.symm
    obtain ⟨u,h,oh,decomp⟩ := Nat.exists_eq_two_pow_mul_odd quot
    have form : 2^(K+u)*h+b=q := by
      rw [pow_add,Nat.mul_assoc,← decomp, Nat.add_comm]
      exact Nat.mod_add_div ..
    have ht : h < 2^t := by
      have hh := Nat.mul_le_mul_right h (Nat.one_le_two_pow (n := K+u))
      simp only [one_mul] at hh
      omega
    obtain ⟨e,leE,side⟩ := logarithmic_excess_tight r hw oh ht weak
    have out := restore_exact r (by omega : 1≤2*w+3)
      (by dsimp [K]; omega : e<K+u) side center
    rw [form] at out
    convert out using 1
    omega
  rw [hnq]
  exact length_double r (by omega) get v

theorem exactPacket {B b w g : ℕ} (hw : 1 ≤ w) (hb : 3900 ≤ b)
    (le : B ≤ 2^(b/130))
    (weak : ∀ n : ℕ, 0 < n → n < 2^B → ∃ e ≤ (n.log2+1)/50, PacketAt w (2^e*n))
    (prev : ∀ n : ℕ, 0 < n → n < 2^b → PacketAt g n) :
    ∀ n : ℕ, 0 < n → n < 2^B → PacketAt (g+2*w+4) n := by
  let rules : Rules PacketAt :=
    ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩
  have wt : WeakThrough PacketAt w B := by
    intro n hn hlt
    obtain ⟨e,he,p⟩ := weak n hn hlt
    refine ⟨e,?_,p⟩
    unfold excess
    omega
  have room : 1+B.log2 ≤ b := by
    rcases Nat.eq_zero_or_pos B with h0|hB
    · rw [h0]; simp; omega
    have := (Nat.log2_lt hB.ne').mpr (le.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (b/130))))
    omega
  intro n hn hlt
  have := exact_step_tight rules (by omega) room wt prev n hn hlt
  rwa [show 2*w+g+4 = g+2*w+4 by omega] at this

end Young.Explicit
