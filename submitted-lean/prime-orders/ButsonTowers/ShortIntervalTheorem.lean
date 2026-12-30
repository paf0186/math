import ButsonTowers.ShortIntervalExact
import ButsonTowers.ShortIntervalSmooth
import ButsonTowers.ShortIntervalPacketOperations
import ButsonTowers.ShortIntervalPacketWiden

namespace ButsonTowers.ShortIntervalBound
open ShortIntervalLengths ShortIntervalPacket

/-- The two-sided packet predicate needed by recursive operations. -/
def PacketAt (w q : ℕ) : Prop :=
  ∃ (v : ℕ) (pos : NeZero q), w=v+1 ∧
    ∃ s : @Certificate q v pos, ∀ t, twoColours (s.taps t).transpose

theorem packetAt_order {w q : ℕ} (p : PacketAt w q) : HadamardExists (2^w*q) := by
  obtain ⟨v,pos,rfl,s,_⟩ := p
  let := pos
  exact s.order

theorem packetAt_unit : PacketAt 1 1 := by
  let V : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℚ :=
    fun i j => if i.2=1 ∧ j.2=1 then -1 else 1
  have col : twoColours V := by
    intro row colour
    refine ⟨0,?_,?_⟩
    · dsimp [V]; split <;> simp
    · intro b ne
      exact (ne (Subsingleton.elim ..)).elim
  have symm : V.transpose=V := by
    ext i j
    rw [Matrix.transpose_apply]; simp [V,and_comm]
  refine ⟨0,inferInstance,rfl,⟨fun _ => V,fun _ => col,?_,?_⟩,fun _ => symm ▸ col⟩
  · have gram : V.transpose*V=(2:ℚ) • 1 := by
      ext ⟨i,u⟩ ⟨j,v⟩
      rw [symm, Matrix.mul_apply]
      fin_cases i
      fin_cases j
      fin_cases u <;> fin_cases v <;>
        norm_num [V,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
          Fin.sum_univ_succ,Matrix.smul_apply,Matrix.one_apply]
    simp [gram]
  · intro t ht
    exact (ht (Subsingleton.elim ..)).elim

theorem packetAt_widen {w W q : ℕ} (le : w≤W) (p : PacketAt w q) : PacketAt W q := by
  obtain ⟨v,pos,rfl,s,cols⟩ := p
  let := pos
  obtain ⟨t,tc⟩ := widen_certificate s cols (by omega : v≤W-1)
  exact ⟨W-1,pos,by omega,t,tc⟩

/-- The two open interfaces are the smooth representation theorem and
closure of actual two-sided certificates under the specified packet operations. -/
theorem packet_widths_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    UniformPacketWidths PacketAt := by
  let c := κ+n₀+128
  let K := 2^(2*c)
  let ops : Rules PacketAt := ⟨packetAt_unit,packetAt_widen,product,insert⟩
  have cp : 128≤c := by dsimp [c]; omega
  have ck : κ≤c := by dsimp [c]; omega
  have c₀ : n₀≤c := by dsimp [c]; omega
  have bound : c*c ≤ K := by
    have h := (Nat.lt_two_pow_self (n := c)).le
    simpa [K,two_mul,pow_add] using Nat.mul_le_mul h h
  have cK : c≤K := by nlinarith
  apply packet_widths_of_weak_steps ops K (by omega)
  intro i w hw old
  let T := tower i
  have tlo : 2≤T := by dsimp [T]; have := level_le i; omega
  have KT : K ≤ K*T := by
    simpa using Nat.mul_le_mul_left K (by omega : 1≤T)
  have kT : κ*T≤K*T := Nat.mul_le_mul_right _ (by omega)
  have kc : κ*c≤K := (Nat.mul_le_mul_right c ck).trans bound
  have scale : 8*K*tower (i+1) = 2^(3+2*c+T) := by
    change 8*2^(2*c)*2^T = _
    simp only [pow_add]
    norm_num
  apply weak_step_from_smooth ops hw smooth old
  · change 48≤8*K*T
    rw [Nat.mul_assoc]
    omega
  · have nb := Nat.lt_two_pow_self (n := 8*K*T)
    change n₀ ≤ 2^(8*K*T)
    rw [Nat.mul_assoc] at nb ⊢
    omega
  · rw [scale,← pow_mul,show (2:ℕ)^32*(2^32*2^((3+2*c+T)*κ))=
        2^(64+(3+2*c+T)*κ) by rw [← pow_add,← pow_add]; congr 1; omega]
    apply Nat.pow_lt_pow_right (by decide)
    change 64+(3+2*c+T)*κ < 8*K*T-16
    rw [Nat.mul_assoc 8 K T]
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2 c κ,Nat.mul_comm c κ,Nat.mul_comm T κ]
    omega

theorem dyadic_orders_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    UniformDyadicOrders := by
  exact (packet_widths_from_smooth product insert smooth).orders packetAt_order

theorem short_interval_from_smooth
    (product : ∀ {w a b}, PacketAt w a → PacketAt w b → PacketAt w (2*a*b))
    (insert : ∀ {w u a b}, PacketAt w a → PacketAt u b → PacketAt (w+u+1) (2*a+b))
    {κ n₀ : ℕ}
    (smooth : ThreeSmooth κ n₀) :
    ∃ C : ℕ, ∀ x : ℝ, 0 ≤ x → ∃ n : ℕ, HadamardExists n ∧
      x < n ∧ (n:ℝ) ≤ x + 2^(C*3^logStar x) := by
  exact (dyadic_orders_from_smooth product insert smooth).shortInterval

end ButsonTowers.ShortIntervalBound
