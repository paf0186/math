module
public import OddPart.Assembly

/-! The division step of Young 2612.10047, Lemma 3.1(ii). -/
@[expose] public section
namespace OddPart

theorem digits {g t a w : Nat} (hg : 0 < g) (ht : 0 < t)
    (room : w + 4*g*t*t <= 4*g*t*(a+1)) :
    Exists fun c => Exists fun x => Exists fun y =>
      c < 4*g /\ x < t /\ x + y <= a /\ w = c + 4*g*x + 4*g*t*y := by
  let y := w / (4*g*t)
  let z := w % (4*g*t)
  have g4 : 0 < 4*g := Nat.mul_pos (by decide) hg
  have pos := Nat.mul_pos g4 ht
  have zy : z + 4*g*t*y = w := Nat.mod_add_div w _
  have xt : z / (4*g) < t := (Nat.div_lt_iff_lt_mul g4).mpr
    (by rw [mul_comm]; exact Nat.mod_lt _ pos)
  have bound : y+t <= a+1 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    omega
  refine Exists.intro (z % (4*g)) (Exists.intro (z / (4*g)) (Exists.intro y
    (And.intro (Nat.mod_lt _ g4) (And.intro xt (And.intro (by omega) ?_)))))
  rw [Nat.mod_add_div, zy]

theorem chooseWeight {a r u v : Nat} (g G : Nat) (eg : g = 16^r) (eG : G = 64*g)
    (sum : 2*g*G*(2*a+1) = u+v) (hu : 2*g*G^2 <= u)
    (split : forall x y, x + y <= a -> Nonempty (Split a r x y)) :
    HasPair (g*(2*a+1)*G) ((v-1)/2) := by
  have hg : 0 < g := by rw [eg]; exact Nat.pow_pos (by decide)
  have ht : 0 < 32*g := Nat.mul_pos (by decide) hg
  have room : (v-1)/2 + 4*g*(32*g)*(32*g) <= 4*g*(32*g)*(a+1) := by
    have eq : 2*(4*g*(32*g)*(a+1)) = 2*g*G*(2*a+1)+2*g*G := by rw [eG]; ring
    have e : 2*(4*g*(32*g)*(32*g)) = 2*g*G^2 := by rw [eG]; ring
    omega
  cases digits hg ht room with | intro c rest =>
  cases rest with | intro x rest =>
  cases rest with | intro y rest =>
  cases split x y rest.2.2.1 with | intro b =>
  have pow : 2^(4+4*r) = 16*g := by rw [eg, pow_add, pow_mul]; rfl
  have small : c < 2^(4+4*r) := by rw [pow]; have := rest.1; omega
  have eq : 4*2^(4+4*r) = G := by rw [pow, eG]; ring
  have h := b.weigh small
  rw [eq, <- eg] at h
  rw [rest.2.2.2, show 4*g*(32*g)*y = 2*g*G*y by rw [eG]; ring]
  exact h

end OddPart
