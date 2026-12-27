import Young.BalancedStep
import Young.BalancedLift

open ButsonTowers.ShortIntervalBound ButsonTowers.ShortIntervalLengths
namespace Young.Explicit.Balanced

/-- A factor list for one of the four products in Section 3. -/
def Factors (b R : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧ Odd l.prod ∧ l.prod ≤ 2^R ∧ 690*l.length ≤ R ∧ ∀ a ∈ l, 0 < a ∧ a < 2^b

def ResidueProducts (b : ℕ) : Prop :=
  ∀ q R : ℕ, Odd q → 3900 < R → R ≤ cap →
    ∃ L₁ L₂ L₃ L₄ : List ℕ, Factors b R L₁ ∧ Factors b R L₂ ∧ Factors b R L₃ ∧
      Factors b R L₄ ∧ L₁.prod*L₂.prod*(1+2*L₃.prod*L₄.prod) ≡ q [MOD 2^R]

theorem factors_packet {b R : ℕ} (stage : Stage 2069 b 6) {l : List ℕ}
    (h : Factors b R l) :
    ∃ e : ℕ, 1000*(e+1) ≤ 6*(R+l.length)+1000*l.length ∧ PacketAt 2069 (2^e*l.prod) := by
  obtain ⟨ne,_,le,_,ok⟩ := h
  obtain ⟨lp,e,he,pa⟩ := product stage l ne ok
  have lg : l.prod.log2 ≤ R := by
    have := (Nat.log2_lt lp.ne').mpr (le.trans_lt (Nat.pow_lt_pow_right (by decide)
      (Nat.lt_succ_self R)))
    omega
  have := Nat.mul_le_mul_left 6 lg
  exact ⟨e,by omega,pa⟩

theorem residues_of_products {b : ℕ} (stage : Stage 2069 b 6) (h : ResidueProducts b) :
    Residues := by
  intro q R oq rp rc
  by_cases sm : R ≤ 3900
  · exact base_rep oq rp sm (by decide) (by decide)
  obtain ⟨L₁,L₂,L₃,L₄,f₁,f₂,f₃,f₄,md⟩ := h q R oq (by omega) rc
  obtain ⟨e₁,h₁,p₁⟩ := factors_packet stage f₁
  obtain ⟨e₂,h₂,p₂⟩ := factors_packet stage f₂
  obtain ⟨e₃,h₃,p₃⟩ := factors_packet stage f₃
  obtain ⟨e₄,h₄,p₄⟩ := factors_packet stage f₄
  set A₁ := L₁.prod
  set A₂ := L₂.prod
  set A₃ := L₃.prod
  set A₄ := L₄.prod
  have p34 : PacketAt 2069 (2^(e₃+e₄+1)*(A₃*A₄)) := by
    convert packetAt_product p₃ p₄ using 1
    rw [pow_succ, pow_add]; ring
  have pc : PacketAt 2071 (2^(e₃+e₄+1)*(1+2*A₃*A₄)) := by
    convert packetAt_insert p34 (Greedy.packetAt_two_pow (e₃+e₄+1)) using 1
    ring
  have p12 : PacketAt 2071 (2^(e₁+e₂+1)*(A₁*A₂)) := by
    convert packetAt_product (packetAt_widen (by decide) p₁)
      (packetAt_widen (by decide : 2069 ≤ 2071) p₂) using 1
    rw [pow_succ, pow_add]; ring
  have pb : PacketAt 2071 (2^(e₁+e₂+e₃+e₄+3)*(A₁*A₂*(1+2*A₃*A₄))) := by
    convert packetAt_product p12 pc using 1
    rw [show e₁+e₂+e₃+e₄+3 = (e₁+e₂+1)+(e₃+e₄+1)+1 by omega, pow_succ, pow_add]; ring
  have exc : e₁+e₂+e₃+e₄+3 ≤ R/25 := by
    obtain ⟨-,-,-,l₁,-⟩ := f₁
    obtain ⟨-,-,-,l₂,-⟩ := f₂
    obtain ⟨-,-,-,l₃,-⟩ := f₃
    obtain ⟨-,-,-,l₄,-⟩ := f₄
    omega
  obtain ⟨-,o₁,b₁,-,-⟩ := f₁
  obtain ⟨-,o₂,b₂,-,-⟩ := f₂
  obtain ⟨-,o₃,b₃,-,-⟩ := f₃
  obtain ⟨-,o₄,b₄,-,-⟩ := f₄
  refine ⟨_,(o₁.mul o₂).mul ?_,md,?_,raise_excess
    ⟨packetAt_unit,packetAt_widen,packetAt_product,packetAt_insert⟩ (by decide) exc pb⟩
  · rw [add_comm, mul_assoc]
    exact (even_two_mul _).add_one
  · have s34 : A₃*A₄ ≤ 2^(2*R) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul b₃ b₄
    have s12 : A₁*A₂ ≤ 2^(2*R) := by
      rw [two_mul, pow_add]; exact Nat.mul_le_mul b₁ b₂
    have sc : 1+2*A₃*A₄ < 2^(3*R) := by
      have : 2^(2*R+2) ≤ 2^(3*R) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add] at this
      have : 0 < 2^(2*R) := by positivity
      rw [mul_assoc]
      omega
    calc A₁*A₂*(1+2*A₃*A₄) < 2^(2*R)*2^(3*R) :=
          Nat.mul_lt_mul_of_le_of_lt s12 sc (by positivity)
      _ = 2^(5*R) := by rw [← pow_add]; ring_nf

end Young.Explicit.Balanced
