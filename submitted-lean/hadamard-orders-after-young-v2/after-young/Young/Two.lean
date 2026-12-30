import Young.TwoInsert
import Young.TwoSum
import Young.TwoBounds

open Finset ButsonTowers.ShortIntervalBound
open scoped Classical
namespace Young.Explicit.Two

theorem short (res : Balanced.RepsAt 921) : Short :=
  Balanced.shortAt (w := 921) (by decide) res

theorem exactPackets (weak : Weak) (res : Balanced.RepsAt 921) : Exact :=
  Balanced.finishAt (u := 2759) (w := 925) (by decide) weak (short res)

theorem exceptional_count_at {w Rw : ℕ} (few : FewAt w) (reps : Balanced.ShortAt Rw) {s : ℕ}
    (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    (missedAt (w+Rw+11) s).card*s^11 ≤ 2^9*2^s := by
  let R := s/16
  have rp : 1 ≤ R := by unfold R; omega
  have rc : R ≤ Balanced.cap := by unfold R; omega
  have chooseP (r : ℕ) : ∃ P : ℕ, Odd r →
      P ≡ r [MOD 2^R] ∧ P < 2^(9*R) ∧ PacketAt Rw (2^3*P) := by
    by_cases odd : Odd r
    · obtain ⟨P,_,eq,lim,p⟩ := reps r R odd rp rc
      exact ⟨P,fun _ => ⟨eq,lim,p⟩⟩
    exact ⟨0,fun h => (odd h).elim⟩
  choose P hP using chooseP
  let V := Icc ((9*s+9)/10) (s-R-4)
  let D := ((Icc 1 32) ×ˢ range (2^R)) ×ˢ (V.sigma (badAt w))
  let decode (d : (ℕ × ℕ) × ((_ : ℕ) × ℕ)) :=
    16*(P d.1.2 + 2^R*d.2.2) + d.1.1
  have sub : missedAt (w+Rw+11) s ⊆ D.image decode := by
    intro z hz
    obtain ⟨int,no⟩ := mem_filter.mp hz
    obtain ⟨zl,zh⟩ := mem_Ico.mp int
    obtain ⟨q,y,oq,yl,yh,zy,ql,qh⟩ := split_odd lo zl zh
    let r := q % 2^R
    have mod : r ≡ q [MOD 2^R] := Nat.mod_modEq _ _
    have or' : Odd r := Nat.odd_iff.mpr
      (Eq.trans (mod.of_dvd (dvd_pow_self 2 (by omega))) (Nat.odd_iff.mp oq))
    obtain ⟨pm,small,packet⟩ := hP r or'
    have pq : P r < q := small.trans_le
      ((Nat.pow_le_pow_right (by decide) (show 9*R ≤ s-6 by unfold R; omega)).trans ql)
    obtain ⟨m,hm⟩ := (Nat.modEq_iff_dvd' pq.le).mp (pm.trans mod)
    have eq : q = P r + 2^R*m := by omega
    obtain ⟨mp,ml,mh⟩ := quotient_bits lo ql qh small eq
    have badm : m ∈ badAt w (m.log2+1) := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨(Nat.le_log2 mp.ne').mp (by omega),
        (Nat.log2_lt mp.ne').mp (by omega)⟩,?_⟩
      intro good
      rw [zy] at no
      exact no (insert_good_at lo eq yl yh (by omega) packet good)
    refine mem_image.mpr ⟨((y,r),⟨m.log2+1,m⟩),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨yl,yh⟩,mem_range.mpr (Nat.mod_lt _ (by positivity))⟩,
        mem_sigma.mpr ⟨mem_Icc.mpr ⟨ml,mh⟩,badm⟩⟩,?_⟩
    change 16*(P r + 2^R*m)+y = z
    rw [← eq,← zy]
  have le := (card_le_card sub).trans card_image_le
  unfold D at le
  rw [card_product,card_product,card_sigma,card_range,Nat.card_Icc] at le
  exact (Nat.mul_le_mul_right _ le).trans (bad_sum_at few lo hi)

theorem exceptional_count (few : Few) (reps : Short) {s : ℕ}
    (lo : 100000 ≤ s) (hi : s ≤ Balanced.cap) :
    (missed s).card*s^11 ≤ 2^9*2^s := by
  exact exceptional_count_at (w := 1839) (Rw := 925) few reps lo hi

end Young.Explicit.Two
