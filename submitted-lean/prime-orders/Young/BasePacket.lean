import Young.Windows

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths Finset
namespace Young.Explicit

theorem binaryPacket {n : ℕ} (hn : 0 < n) :
    0 < onesCount n ∧ PacketAt (2*onesCount n-1) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      have : onesCount 1 = 1 := by decide
      rw [this]
      exact ⟨by decide,packetAt_unit⟩
    obtain ⟨pos,pa⟩ := ih (n/2) (by omega) (by omega)
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with eq|eq
    · conv => lhs; rhs; rw [eq,onesCount_two_mul]
      refine ⟨pos,?_⟩
      rw [eq,onesCount_two_mul]
      simpa using packetAt_product (packetAt_widen (by omega : 1 ≤ 2*onesCount (n/2)-1) packetAt_unit) pa
    · rw [eq,onesCount_two_mul_add_one]
      exact ⟨by omega,packetAt_widen (by omega) (packetAt_insert pa packetAt_unit)⟩

theorem ones_le {s n : ℕ} (h : n < 2^s) : onesCount n ≤ s := by
  induction s generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    rw [this]; decide
  | succ s ih =>
    rw [pow_succ] at h
    have hl := ih (n := n/2) (by omega)
    rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with eq|eq
    · rw [eq,onesCount_two_mul]; omega
    · rw [eq,onesCount_two_mul_add_one]; omega

def budget (f : ℕ → ℕ) (d : ℕ) := 2*onesCount (f d) + 2*(onesCount d - 1)

theorem windowPacket (f : ℕ → ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (hn : 0 < ∑ d ∈ D, d * f d) :
    PacketAt (∑ d ∈ D, budget f d) (4*(∑ d ∈ D, d*f d)) := by
  induction D using Finset.induction_on with
  | empty => simp at hn
  | @insert d D nd ih =>
    rw [sum_insert nd] at hn ⊢
    rw [sum_insert nd]
    have prev := ih (fun i hi => hd i (mem_insert_of_mem hi))
    by_cases hz : f d = 0
    · rw [hz,mul_zero,zero_add] at hn ⊢
      exact packetAt_widen (by omega) (prev hn)
    obtain ⟨dp,da⟩ := binaryPacket (hd d (mem_insert_self _ _))
    obtain ⟨fp,fa⟩ := binaryPacket (Nat.pos_of_ne_zero hz)
    have term : PacketAt (budget f d-1) (2*d*f d) :=
      packetAt_product (packetAt_widen (by unfold budget; omega) da)
        (packetAt_widen (by unfold budget; omega) fa)
    rcases Nat.eq_zero_or_pos (∑ i ∈ D, i*f i) with h|h
    · rw [h,add_zero,show 4*(d*f d) = 2*1*(2*d*f d) by ring]
      exact packetAt_product (packetAt_widen (by unfold budget; omega) packetAt_unit)
        (packetAt_widen (by omega) term)
    · rw [show 4*(d*f d + ∑ i ∈ D, i*f i) = 2*(2*d*f d)+4*(∑ i ∈ D, i*f i) by ring]
      exact packetAt_widen (by unfold budget at *; omega) (packetAt_insert term (prev h))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem windowOverhead : ∑ d ∈ oddWindows, 2*(onesCount d - 1) = 160 := by decide +kernel

set_option exponentiation.threshold 4000 in
theorem basePacket {s n : ℕ} (hs : s ≤ 3900) (hn : 0 < n) (lim : n < 2^s) :
    ∃ e ≤ s/300, PacketAt 1491 (2^e*n) := by
  by_cases small : s < 600
  · have bound := ones_le lim
    refine ⟨0,Nat.zero_le _,?_⟩
    simpa using packetAt_widen (by omega : 2*onesCount n-1 ≤ 1491) (binaryPacket hn).2
  obtain ⟨f,eq,cnt⟩ := window_decomposition 650 n
    (lim.trans_le (Nat.pow_le_pow_right (by decide) hs))
  change ∑ d ∈ oddWindows, onesCount (f d) ≤ 650 at cnt
  have cost : ∑ d ∈ oddWindows, budget f d ≤ 1491 := by
    simp only [budget,sum_add_distrib,← mul_sum]
    have over := windowOverhead
    rw [← mul_sum] at over
    omega
  refine ⟨2,by omega,?_⟩
  rw [eq] at hn ⊢
  exact packetAt_widen cost (windowPacket f oddWindows (fun d h =>
    (mem_Ico.mp (mem_filter.mp h).1).1) hn)

end Young.Explicit
