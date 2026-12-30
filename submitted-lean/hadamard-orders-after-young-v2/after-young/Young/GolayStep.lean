import Young.Greedy

open ButsonTowers.ShortIntervalBound
namespace Young.Explicit.Golay
open Greedy

def Lengths : Prop := ∀ a b : ℕ, PacketAt 1 (10^a*26^b)

noncomputable def radius (m : ℕ) : ℝ := (8 - (m%4:ℕ) : ℝ)/(8*2^(m/4))
noncomputable def ratio (i g : ℕ) : ℝ := g / (2:ℝ)^i

def Cover (B L : ℕ) : Prop :=
  ∃ c : ℕ → ℕ, c 0 ≤ B+L-1 ∧ c (4*L) = 0 ∧
    ∀ m < 4*L, c (m+1) ≤ c m ∧ ∀ y : ℝ, 0 ≤ y → y < radius m →
      y < radius (m+1) ∨ ∃ i a b j : ℕ, m < j ∧ j ≤ 4*L ∧ i+1+c j ≤ c m ∧
        let v := ratio i (10^a*26^b)
        v ≤ y ∧ y < v + (1+v)*radius j

theorem advance {P R i g : ℕ} (hi : 1 ≤ i) (pg : PacketAt 1 g)
    (good : Greedy.Good (R+i+1) P) :
    ∃ Q : ℕ, 2^i*Q = (2^i+g)*P ∧ Greedy.Good R Q := by
  have h : 2^i = 2*2^(i-1) := by rw [← pow_succ']; congr 1; omega
  have pkt : PacketAt 3 (2^i+g) := by
    rw [h]
    exact packetAt_insert (packetAt_two_pow (i-1)) pg
  rcases good with ⟨k,rfl,hk,_⟩ | ⟨z,rfl,pz⟩
  · let t := k-(R+i+1)
    refine ⟨2^(R+1)*(2^t*(2^i+g)),?_,Or.inr ⟨_,rfl,packetAt_pow_mul t pkt⟩⟩
    have e : 2^k = 2^i*2^(R+1)*2^t := by
      rw [← pow_add,← pow_add]; congr 1; unfold t; omega
    rw [e]; ring
  · refine ⟨2^(R+1)*(2*z*(2^i+g)),?_,Or.inr ⟨_,rfl,packetAt_product pz pkt⟩⟩
    rw [show R+i+1+1 = i+(R+1)+1 by omega,pow_succ,pow_add]
    ring

theorem finish_good {P R : ℕ} (g : Greedy.Good R P) :
    ∃ z, P = 2*z ∧ PacketAt 3 z := by
  rcases g with ⟨k,rfl,_,hk⟩ | ⟨z,rfl,pz⟩
  · refine ⟨2^(k-1),?_,packetAt_widen (by decide : 1 ≤ 3) (packetAt_two_pow _)⟩
    rw [← pow_succ']; congr 1; omega
  · exact ⟨2^R*z,by rw [pow_succ',mul_assoc],packetAt_pow_mul R pz⟩

theorem scale_move {d i g : ℕ} {y : ℝ} (gp : 1 ≤ g) (small : (2:ℝ)^d*y < 1)
    (le : ratio i g ≤ y) :
    d < i ∧ (2:ℝ)^d*ratio i g = ratio (i-d) g := by
  have lt := (mul_le_mul_of_nonneg_left le (by positivity : (0:ℝ) ≤ 2^d)).trans_lt small
  unfold ratio at *
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at lt
  have di : d < i := by
    by_contra! h
    exact (not_lt_of_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast gp)))) lt
  refine ⟨di,?_⟩
  rw [show (2:ℝ)^i = 2^d*2^(i-d) by rw [← pow_add,Nat.add_sub_of_le di.le]]
  field_simp

end Young.Explicit.Golay
