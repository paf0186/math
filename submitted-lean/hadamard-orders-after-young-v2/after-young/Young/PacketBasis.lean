import Young.Basis
import Young.Smooth
import Mathlib.Combinatorics.Schnirelmann

open scoped Pointwise
open ButsonTowers.ShortIntervalBound
namespace Young

theorem packet_sum {A : Set ℕ} {r : ℕ} (pack : ∀ a ∈ A, 0 < a → PacketAt r a)
    {h n : ℕ} (mem : n ∈ h • A) : PacketAt (1+h*(r+1)) (2*n+1) := by
  induction h generalizing n with
  | zero =>
    rw [zero_smul, Set.mem_zero] at mem
    simpa [mem] using packetAt_unit
  | succ h ih =>
    rw [succ_nsmul] at mem
    obtain ⟨m,hm,a,ha,rfl⟩ := Set.mem_add.mp mem
    have prev := ih hm
    rw [Nat.succ_mul]
    by_cases az : a = 0
    · subst a
      rw [add_zero]
      exact packetAt_widen (by omega) prev
    have step := packetAt_insert (pack a ha (Nat.pos_of_ne_zero az)) prev
    convert step using 1 <;> omega

theorem odd_orders_of_basis {A : Set ℕ} {r h : ℕ}
    (pack : ∀ a ∈ A, 0 < a → PacketAt r a) (basis : h • A = Set.univ)
    (q : ℕ) (odd : Odd q) : H (2^(1+h*(r+1))*q) := by
  obtain ⟨n,rfl⟩ := odd
  have pkt := packet_sum pack (show n ∈ h • A by rw [basis]; trivial)
  obtain ⟨v,pos,hw,s,col⟩ := pkt
  rw [hw]
  exact largePower (certificateWidth s col) le_rfl

theorem odd_orders_of_dense_packets (A : Set ℕ) [DecidablePred (· ∈ A)]
    (h0 : 0 ∈ A) (h1 : 1 ∈ A) {r : ℕ} (pack : ∀ a ∈ A, 0 < a → PacketAt r a)
    (hd : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * n ≤ ((Finset.Icc 1 n).filter (· ∈ A)).card) :
    ∃ h : ℕ, ∀ q : ℕ, Odd q → H (2^(1+h*(r+1))*q) := by
  obtain ⟨h,basis⟩ := additiveBasis A h0 h1 hd
  exact ⟨h,odd_orders_of_basis pack basis⟩
end Young
